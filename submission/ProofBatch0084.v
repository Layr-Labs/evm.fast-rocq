From Candidate Require Import ProofBatch0000 ProofBatch0001 ProofBatch0003 ProofBatch0004 ProofBatch0006 ProofBatch0002 ProofBatch0022 ProofBatch0036 ProofBatch0007 ProofBatch0013 ProofBatch0010 ProofBatch0046 ProofBatch0040 ProofBatch0037 ProofBatch0011 ProofBatch0012 ProofBatch0039 ProofBatch0038 ProofBatch0021 ProofBatch0029 ProofBatch0023 ProofBatch0044 ProofBatch0053 ProofBatch0049 ProofBatch0035 ProofBatch0024 ProofBatch0047 ProofBatch0005 ProofBatch0056 ProofBatch0055 ProofBatch0054 ProofBatch0058 ProofBatch0026 ProofBatch0057 ProofBatch0062 ProofBatch0051 ProofBatch0063 ProofBatch0043 ProofBatch0028 ProofBatch0073 ProofBatch0009 ProofBatch0081 ProofBatch0025 ProofBatch0032 ProofBatch0066 ProofBatch0082 ProofBatch0080 ProofBatch0070 ProofBatch0079 ProofBatch0077 ProofBatch0078 ProofBatch0083 ProofBatch0014 ProofBatch0067 ProofBatch0045 ProofBatch0018 ProofBatch0008 ProofBatch0041 ProofBatch0059 ProofBatch0034 ProofBatch0064 ProofBatch0060 ProofBatch0065 ProofBatch0020 ProofBatch0072 ProofBatch0061 ProofBatch0052 ProofBatch0071 ProofBatch0042 ProofBatch0050 ProofBatch0033 ProofBatch0030 ProofBatch0031 ProofBatch0075 ProofBatch0076 ProofBatch0074.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module QbDD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR Qgn Qa9a QJ Qaa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaK Qa6 QjK QpO.

Import QhR QY Qc0 Qba Qgn QaG Qa9Z QJ Qaa Qa9b QLD.

 
Theorem YfSW {F} tail(s t:state 64 F)ev reg reservoir spill ret:
FLOOKUP(globals s) (strlit "ev")=Some(ValWord ev) ->
eval s(Ygk 64)=Some(ValWord reg) ->
eval s(Ygk 72)=Some(ValWord reservoir) ->eval s(Ygk 192)=Some(ValWord spill) ->
evaluate(YaLD tail,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)regular' reservoir' spill',
evaluate(tail,u)=(Some(panSem.Return ret),last) /\ memory last=memory t/\
globals last=globals t/\memaddrs last=memaddrs t/\be last=be t/\ code u=code t/\
memory u(ev+n2w 64)%w=panSem.Word regular' /\
memory u(ev+n2w 72)%w=panSem.Word reservoir' /\
memory u(ev+n2w 192)%w=panSem.Word spill' /\
w2n regular'<=w2n reg+N.min(w2n reservoir) (w2n spill) /\
w2n regular'+w2n reservoir'<=w2n reg+w2n reservoir/\
w2n regular'+w2n spill'<=w2n reg+w2n spill/\reached(YaLD tail)s tail u/\
(forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
Proof.
intros Ev R B S Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(x&last&Init&Body& ->).
change(eval s(Ygk 72)=Some x)in Init;rewrite B in Init;injection Init as<-.
set(entry:=set_var Y75(ValWord reservoir)s)in*.
assert(Rep:Ya entry Y75 reservoir)by
(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cond:eval entry(Cmp Lower(Ygk 192)YaLA)=
Some(ValWord(if w2n spill<? w2n reservoir then n2w 1 else n2w 0))).
{ assert(Sp:eval entry(Ygk 192)=Some(ValWord spill))by exact S.
cbn[eval];rewrite Sp;change(eval entry YaLA)with(FLOOKUP(locals entry)Y75);rewrite Rep.
cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
set(test:=If(Cmp Lower(Ygk 192)YaLA) (Assign Local Y75(Ygk 192))panLang.Skip).
assert(At:reached(YaLD tail)s(Seq test(YaLC tail))entry)by(eapply reached_child;[apply reached_root|apply dec_run with(val:=ValWord reservoir);[exact B|reflexivity]]).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body]in Body;rewrite Cond in Body.
match goal with|- ?conclusion=>assert(Post:forall(st:state 64 F)v,
FLOOKUP(globals st) (strlit "ev")=Some(ValWord ev) ->
Ya st Y75 v ->w2n v=N.min(w2n reservoir) (w2n spill) ->
eval st(Ygk 64)=Some(ValWord reg) ->eval st(Ygk 72)=Some(ValWord reservoir) ->
eval st(Ygk 192)=Some(ValWord spill) ->
evaluate(YaLC tail,st)=(Some(panSem.Return ret),last) ->evaluate(test,entry)=(None,st) ->memory st=memory s ->conclusion)end.
{ intros st v G K Min R' B' S' E Test Same.
destruct(YbNR _ _ _ _ _ _ _ _ _ G K R' B' S' E)as(u&Tail&C&D&Z&Cut&Keep).
exists u,last,(reg+v)%w,(reservoir-v)%w,(spill-v)%w.
split;[exact Tail|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[symmetry;exact(evaluate_code_invariant _ _ _ _ Tail)|];split;[exact C|];split;[exact D|];split;[exact Z|].
assert(Path:reached(YaLD tail)s tail u)by(eapply Yn;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Test)]|exact Cut]).
assert(Mem:forall a,(forall i,List.In i[64;72;192] ->a<>(ev+n2w i)%w) ->memory u a=memory s a)by(intros a Outside;rewrite(Keep a Outside),Same;reflexivity).
split;[|split;[|split;[|auto]]];pose proof(Yaxp reg v).
all:try rewrite !word_sub_w2n by(apply WORD_LS;lia);lia. }
destruct(w2n spill<? w2n reservoir)eqn:L in Body.
- apply N.ltb_lt in L;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Body;cbn iota in Body.
rewrite(evaluate_eqn(Assign _ _ _))in Body;cbn[evaluate_body]in Body.
assert(Sp:eval entry(Ygk 192)=Some(ValWord spill))by exact S;rewrite Sp in Body.
destruct(is_valid_value _ _ _ _)eqn:Valid in Body;[|discriminate Body].
eapply(Post(set_var Y75(ValWord spill)entry)spill);try eassumption;try lia.
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+unfold test;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Cond,(proj2(N.ltb_lt _ _)L).
change(evaluate(Assign Local Y75(Ygk 192),entry)=(None,set_var Y75(ValWord spill)entry));rewrite evaluate_eqn;cbn[evaluate_body];rewrite Sp,Valid;reflexivity.
+reflexivity.
- apply N.ltb_ge in L;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;eapply(Post entry reservoir);try eassumption;try lia.
+unfold test;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Cond;rewrite(proj2(N.ltb_ge _ _)L);change(evaluate(panLang.Skip,entry)=(None,entry));rewrite evaluate_eqn;reflexivity.
+reflexivity.
Qed.

Theorem YfSX {F} (s t:state 64 F)parent child ret:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->
Ya s(strlit "child")child ->YaLI parent child ->
(forall i,List.In i YaLH ->(child+n2w 192)%w<>(parent+n2w i)%w) ->
(forall i,List.In i[64;72;192] ->memaddrs s(parent+n2w i)%w) ->
evaluate(Yh guestFn_incorporate_child_on_success,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F),evaluate(YT6,u)=(Some(panSem.Return ret),last) /\memory t=memory last/\
globals t=globals last/\memaddrs t=memaddrs last/\be t=be last/\code u=Yi/\
spendable u parent<=spendable s parent+spendable s child/\
reached(Yh guestFn_incorporate_child_on_success)s YT6 u/\
(forall a,YAM parent a ->memory u a=memory s a).
Proof.
intros Code Ev Child Sep ChildSp Dom Run.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)as Ct.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
rewrite success_merge_site in Run;destruct(YbNQ _ _ _ _ _ Code Child Run)as(en&post&mid&value&Merge&Gen&Men&Kid&Gmid&Mmid&Lmid&Tail&First).
assert(G:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by(rewrite Gen;exact Ev).
destruct(YaLJ _ _ _ _ _ G Kid Sep Merge)as(Gl&Merged&Outside).
assert(Parent:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord parent))by(rewrite Gmid,Gl;exact G).
assert(KidMid:Ya mid(strlit "child")child)by(unfold Ya;rewrite Lmid;exact Child).
destruct(Merged 64 ltac:(cbn;auto))as(pr&cr&P&Ch&Reg);destruct(Merged 72 ltac:(cbn;auto))as(pb&cb&_&_&Bank).
destruct(YcO _ _ _ _ _ _ Tail)as(w&Add&Repay).
destruct(YaLG _ _ _ _ 192 Parent KidMid Add)as(ps&cs&PS&CS&Debt&Other).
destruct(Ybj _ _ _ _ Add)as(_&Gw).
assert(Ew:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by(rewrite Gw;exact Parent).
assert(Dw:memaddrs w=memaddrs s)by(rewrite<-Dt;symmetry;exact(proj1(evaluate_invariants _ _ _ _ Repay))).
destruct(YfSW YT6 w t parent(pr+cr)%w(pb+cb)%w(ps+cs)%w ret Ew)
as(u&last&rr&rb&rs&R&Mem&Gm&Dm&Bm&Cu&Rr&_&Rs&_&_&Credit&Reach&Prefix).
- apply(YeI _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold Yj;rewrite Other by frame_offsets;rewrite Mmid;exact Reg].
- apply(YeI _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|unfold Yj;rewrite Other by frame_offsets;rewrite Mmid;exact Bank].
- apply(YeI _ parent);[exact Ew|rewrite Dw;apply Dom;cbn;auto|exact Debt].
- exact Repay.
- unfold Yj in P,Ch,PS,CS;rewrite Men in P,Ch;rewrite Mmid in PS,CS.
rewrite Outside in PS by(intros i In;destruct In as[<-|[<-|[<-|[]]]];frame_offsets).
rewrite Outside in CS by exact ChildSp;rewrite Men in PS,CS.
exists u,last;split;[exact R|split;[symmetry;exact Mem|split;[symmetry;exact Gm|split;[symmetry;exact Dm|split;[symmetry;exact Bm|split;[congruence|]]]]]].
split;[|split].
+unfold spendable,Ybi,Yj;rewrite Rr,Rs,P,Ch,PS,CS.
pose proof(Yaxp pr cr);pose proof(Yaxp ps cs);lia.
+rewrite success_merge_site;eapply Yn;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Add)]|exact Reach].
+intros a Dist;rewrite Prefix,Other,Mmid,Outside,Men;try reflexivity.
*intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
*apply Dist;cbn;auto.
*intros i In;apply Dist;destruct In as[<-|[<-|[<-|[]]]];cbn;auto.
Qed.
End QbDD.

Module QbDE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QS6 QgD QcN Qas Qbt QzR Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qnw QSK QzW QeP Qg6 QM8 QiM Qoh Qbb Qcl QeI Q1c QaI Qfv QgL QajE Qbz Qajo QacB QakG QdH Qbj QdB Qbp Qn5 QaF QaO Qaq QcF Qbd Qkk QakJ QayX QB1 QhE Qb8 QAs Qrj Qcg Qap QRG Qb9 QBM QayZ Q7p QaR QaE Qat Qd5 QayY Qah Qa3.
Theorem YfSY {F}(s t:state 64 F)bs tx msg fence first owns child floor account storage rv k:
mapped s ->Ya s(strlit "child")child ->YH child ->
YeT s floor child account storage ->Ybg s child msg ->
Y7 s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->
source_work YI(Yh guestFn_rollback_child_access)s=Some k ->
k<=YeYY(memory s)child/\Y7 t bs tx msg fence first owns/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a) /\
YvJ(fun a=>YDH account a \/YDH storage a)(memory s)(memory t) /\
exists hp old fresh,YF8 s bs tx msg fence first hp old fresh[account;storage]owns/\
(forall a,Yh9 bs tx msg(old++fresh)a ->memory t a=memory s a).
Proof.
intros M Ch(Low&Roof&_)Access Links(hp&old&fresh&warm&L)Bs Tx Msg Run Work.
pose proof L as(H&Al&Hi&BL&TL&MF&Fst&Limit&BG&TG&B&T&Warm&Gr&ND&Bounds).
destruct(YTG s hp floor child msg old fresh warm account storage _ Warm Gr Access Links)as(-> &AR&SR).
destruct Access as(A&S&A20&S52&_&_&Sep&_).
change(w2n child+280<=2965299200)in Roof;change(w2n hp<=scratchStart)in Hi.
destruct(YeYZ s t child hp account storage rv k M Ch ltac:(lia)
ltac:(change(dimword 64)with 18446744073709551616;lia)A S A20 S52 AR SR Sep Run Work)as(Price&AT&ST&Write).
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbG key _(Ybx key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YeYq s t bs tx msg fence first hp old fresh account storage owns L Bs Tx Msg Keys Dom Byte Write AT ST)as(Post&Cold).
split;[exact Price|split;[exists hp,old,fresh,[account;storage];exact Post|]].
split;[|split;[exact Write|exists hp,old,fresh;auto]].
refine(proj2(YeYo s t hp owns _ account storage Gr ND _ _ Dom Byte Write AT ST));
apply in_or_app;right;cbn;auto.
Qed.
End QbDE.

Module QqG.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s Qb9v Q68 Q1A Qkm QiP QbP Qaq Qib QzA Qku QOI QWH QGK Qbz QN2 QeN QbA6 QoN QfN.
Open Scope N_scope.

Import Qac QmS.






 



Import Qb9y Q9K Q87 Qd5 QOK QVx Qy0 QaI QaF Qm0 Qb9x Qll.
 



Import QLI QaO QDa QEk QiP QbP Qyy Qad Qae QZ Qap QY.
 



Import Qb9g QbK Qb47 QYq QbAU Qah QG Qaa Qab.







 






 



Import QLD QoA.
 



Import Qak QbX QpO.
 



 



 
Lemma Yko {F}(s t:state 64 F)bs tx msg fence first frames:
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
Ycp s bs tx msg fence first frames ->Ycp t bs tx msg fence first frames.
Proof.
intros Mem G Dom Be(owns&Rt&Res);exists owns;split.
- apply(YiS s t bs tx msg fence first owns Rt Dom Be);[intros k _;rewrite G;reflexivity|intros a _;rewrite Mem;reflexivity].
- intros p r I b len Seg;apply(Res p r I b len).
destruct Seg as(tab&keys&nodes&ord&cap&T136&K&N&O&C&Small&Heap&Eb&L).
unfold Yj in*;rewrite Mem in T136,K,N,O,C;exists tab,keys,nodes,ord,cap;unfold Yj;auto 10.
Qed.

Import extra.
Import alist.
Import QmG QaMb QaE Qat Qku QOI QpO Q9f Qbz QEk.





 



 



Import QaZ Q57 QhR Qay QaB.
 
Lemma YfSZ {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:
reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->
exists x u,reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\
memory t=memory u/\globals t=globals u/\memaddrs t=memaddrs u/\be t=be u.
Proof.
intros At E;destruct(YbNX _ _ _ _ _ _ _ _ _ At E)as(x' &u' &X' &A' &B' &_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&X&B& ->).
rewrite X in X';injection X' as<-;rewrite B in B';injection B' as<-.
exists x,u;repeat split;assumption.
Qed.

Import QYC Qds Qb9x Qd5 Qce QU8 Qag QbBO.
 



Import Q4n QbDC Q87 Q9K Qbi Qsk QsJ.



 



Import QbDD Qb9p QY Qy8 Qm0 Qbn.
 



Import QbDE Q1X QUD QFZ Qrj Qcp Qb8 Qpd Qn5 QRG QaA QaX Qpt QRh QbM QhE.
 



Import QBj.
 
End QqG.

Module QbDF.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import Qag QU QQ QY QhR Qc0 Qbn Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qac Qaa Qkl.
Theorem YfSa {F}(s t:state 64 F)ev empty flag:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\exists u last,reached Ybn s YPE u/\
evaluate(YPE,u)=(Some(panSem.Return flag),last) /\Yl t=Yl last/\globals u=globals s/\
(forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Code Ev Empty Run Nonone.
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in Run;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEG(Dec(strlit "msg")One(Yba(strlit "ev")112)YaoX)))s)in Root.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(Ydq _ _ _ _ _(Ymh YEG eq_refl)Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMp x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v&last&V&Tail&End2).
destruct(QiG.YQU _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Yba(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YUt(snd YxF),u)=(Some(panSem.Return flag),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YUt,u))as[[r|]mid]eqn:Guard.
2:{ exfalso;exact(Nonone(Yaoa _ _ _ Tail)). }
injection Tail as -> ->;split;[exact(Yap0 _ _ _ Guard)|].
unfold YUt in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst YxF)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate].
exists u,last;split.
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst YxF))YPE panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End QbDF.

Module Q0y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq Qn5 Qlc.
Definition Yjv:list N:=[64;72;144;152;192;216].
Lemma YfSb {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
YH ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,List.In i Yjv ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr Gl Dom Byte Keep((V&C&B&Stack) &Ix).
assert(Cells:forall j,List.In j[8;16;232] ->Yj t ev j=Yj s ev j).
{ intros j J;unfold Yj;apply Keep;intros i I Eq;apply Ydn in Eq;cbn[Yjv List.In]in*;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;rewrite Gl,!Cells by(cbn;auto);exact Fields. }
apply(YRY s t bs pl rows n bo arr tx log builder msg fence first Ix);try assumption;[intros;now rewrite Gl|].
intros addr Low;apply Keep;intros i I;apply Yp5;try exact Fr;cbn[Yjv List.In]in I;intuition lia.
Qed.
End Q0y.

Module QbDG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq Qn5 Qlc QaG Q0y.
Lemma YfSc {F}(s t:state 64 F)ev rec a e bs pl rows n bo arr tx log builder msg fence first:
Yvn Yjv a e=true ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(panLang.Store a e,s)=(None,t) ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Safe Fr Live Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YAb _ _ _ s ev dst v Safe(proj1(proj1 Live))A V)as(i&scalar&In& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YfSb s t ev rec bs pl rows n bo arr tx log builder msg fence first Fr(proj2(Ybj _ _ _ _ Run))D B);[|exact Live].
intros addr Away;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run)));exact(Away i In).
Qed.
End QbDG.

Module QbDH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq Qn5 Qlc.
Import Qbn Q0y QFZ Qrj Qa62 QcA QbZ Qah ProtectedGlobal QiW.
Lemma YfSd {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ypu,s)=(None,t) ->
Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run;pose proof(proj1(proj1 Live))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbG k _(Ybx k 3) (Ypu)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YfSb s t ev rec bs pl rows n bo arr tx log builder msg fence first Fr Gl D B);[|exact Live].
rewrite evaluate_eqn in Run;cbn[Ypu evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVp s t _ _(panLang.Const(n2w 183600)) (n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycf s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yay5 entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybp entry ev 64)(Ybp entry ev 72)(Ybp entry ev 192)Call)as(_&_&_&Other).
intros addr Away;apply Other;apply Away;cbn[Yjv List.In];auto 8.
Qed.
End QbDH.

Module QbDI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq Qlc Q0y QbDG QbDH QqM Qx7 Qrj QaB Qn5.
Definition YIG:=match snd(fst YxF)with Seq _ tail=>tail|_=>panLang.Skip end.
Example reject_refund_shape:YPE=Seq(Yux 64 "gas")(Seq(Yux 72 "reservoir")(Seq Ypu YIG)).
Proof. reflexivity. Qed.
Example reject_push_effect:Yef(effect_function YcH 2)YIG=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfSe {F}(s t:state 64 F)ev rec rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YPE,s)=(Some(panSem.Return rv),t) ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(YaD(Yux 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD(Yux 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaD Ypu _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(YfSc s u ev rec(Yfn(strlit "ev")64)(Op Add[Yba(strlit "ev")64;Var Local(strlit "gas")])bs pl rows n bo arr tx log builder msg fence first eq_refl Fr I A)as Iu.
pose proof(YfSc u v ev rec(Yfn(strlit "ev")72)(Op Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])bs pl rows n bo arr tx log builder msg fence first eq_refl Fr Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(YfSd v w ev rec bs pl rows n bo arr tx log builder msg fence first Mv Fr Iv Cond)as Iw.
exact(YqG YIG w t ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first reject_push_effect(YQ _ _ _ _ Cond Mv)Fr Iw Push Logic.I).
Qed.
End QbDI.

Module QbDJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq Qlc Q0y QbDG QbDH QqM Qx7 Qrj QaB Qn5 QbDF QbDI Qbh Qkl.
Theorem YfSf {F}(s t:state 64 F)ev rec flag bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I Run Reject;pose proof(proj1 I)as(Ev&Cur& (empty&Empty) &Placed).
destruct(YfSa s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Yed u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YfSb s u ev rec bs pl rows n bo arr tx log builder msg fence first Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbh.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjv List.In]in*;tauto. }
exact(YjU last t ev rec bs pl rows n bo arr tx log builder msg fence first End(YfSe u last ev rec flag bs pl rows n bo arr tx log builder msg fence first Mu Fr Iu Branch)).
Qed.
End QbDJ.

Module QbDK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq Qn5 Qlc.
Import QaG Qbn Q0y QFZ Qrj Qa62 QcA QbZ Qah ProtectedGlobal QiW.
 
Import Qpm QDx Qd8.
Lemma YfSg {F}(s t:state 64 F)ev rec:
YH ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,List.In i Yjv ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
YiG s ev rec ->YiG t ev rec.
Proof.
intros Fr Gl Dom Byte Keep((V&C&B&Stack) &Ix).
assert(Cells:forall j,List.In j[8;16;232] ->Yj t ev j=Yj s ev j).
{ intros j J;unfold Yj;apply Keep;intros i I Eq;apply Ydn in Eq;cbn[Yjv List.In]in*;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;rewrite Gl,!Cells by(cbn;auto);exact Fields. }
apply(YiL s t ev);[now rewrite Gl| |exact Ix].
intros j J;unfold Yj;apply Keep;intros i I Eq;apply Ydn in Eq;
cbn[Yjv List.In]in I;unfold YmJ in J;change(dimword 64)with 18446744073709551616 in*;intuition lia.
Qed.
Lemma YfSh {F}(s t:state 64 F)ev rec a e:
Yvn Yjv a e=true ->YH ev ->YiG s ev rec ->
evaluate(panLang.Store a e,s)=(None,t) ->YiG t ev rec.
Proof.
intros Safe Fr Live Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YAb _ _ _ s ev dst v Safe(proj1(proj1 Live))A V)as(i&scalar&In& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YfSg s t ev rec Fr(proj2(Ybj _ _ _ _ Run))D B);[|exact Live].
intros addr Away;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run)));exact(Away i In).
Qed.
Lemma YfSi {F}(s t:state 64 F)ev rec:
mapped s ->YH ev ->YiG s ev rec ->
evaluate(Ypu,s)=(None,t) ->
YiG t ev rec.
Proof.
intros M Fr Live Run;pose proof(proj1(proj1 Live))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbG k _(Ybx k 3) (Ypu)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YfSg s t ev rec Fr Gl D B);[|exact Live].
rewrite evaluate_eqn in Run;cbn[Ypu evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVp s t _ _(panLang.Const(n2w 183600)) (n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycf s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yay5 entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybp entry ev 64)(Ybp entry ev 72)(Ybp entry ev 192)Call)as(_&_&_&Other).
intros addr Away;apply Other;apply Away;cbn[Yjv List.In];auto 8.
Qed.
End QbDK.

Module QbDL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq Qlc Q0y QbDG QbDH QqM Qx7 Qrj QaB Qn5 QbDK QbDI QbDF Qbh Qkl Qpm QDx Qd8.
Lemma YfSj {F}(s t:state 64 F)ev rec rv:
mapped s ->YH ev ->YiG s ev rec ->
evaluate(YPE,s)=(Some(panSem.Return rv),t) ->YiG t ev rec.
Proof.
intros M Fr I Run;rewrite reject_refund_shape in Run.
destruct(YaD(Yux 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD(Yux 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaD Ypu _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(YfSh s u ev rec(Yfn(strlit "ev")64)(Op Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr I A)as Iu.
pose proof(YfSh u v ev rec(Yfn(strlit "ev")72)(Op Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(YfSi v w ev rec Mv Fr Iv Cond)as Iw.
exact(Ysl YIG w t ev rec 2 _ reject_push_effect(YQ _ _ _ _ Cond Mv)Fr Iw Push Logic.I).
Qed.
Theorem YfSk {F}(s t:state 64 F)ev rec flag:
mapped s ->YH ev ->YiG s ev rec ->
evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\YiG t ev rec.
Proof.
intros M Fr I Run Reject;pose proof(proj1 I)as(Ev&Cur& (empty&Empty) &Placed).
destruct(YfSa s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:YiG u ev rec).
{ apply(YfSg s u ev rec Fr Gl);[now rewrite(proj2 Mu),(proj2 M)|exact(Qbh.reached_byte_order _ _ _ _ At)| |exact I].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjv List.In]in*;tauto. }
exact(YM9 last t ev rec End(YfSj u last ev rec flag Mu Fr Iu Branch)).
Qed.
End QbDL.

Module QDW.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi.
Open Scope N_scope.
Import finite_map.
Import QN Qk5 QJ Qa7 Qbi.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QC2 QjP Qaw Qac QcI QU.
Definition after_started:prog 64:=Seq
(If(Cmp Equal(Var Local(strlit "started")) (panLang.Const(n2w 0)))
(panLang.Call(Some(None,None)) (strlit "pc_add") [panLang.Const(n2w 1)])panLang.Skip)
(panLang.Return(panLang.Const(n2w 0))).
Lemma started_skip {F}(s t:state 64 F)ret:
Ya s(strlit "started")(n2w 1) ->
evaluate(after_started,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[after_started evaluate_body]in E.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya in H;rewrite H in E.
change(word_cmp Equal(n2w 1)(n2w 0:word 64))with false in E.
cbn[ValWord]in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
cbn in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=? _)%N in E;congruence.
Qed.

Import QOr QeY Qacf QGw QoU Qch QjE Qag Qab Qap Qn5 QeF Qe2 Qeo Qbq Qaa.
Example started_tail_checked:Yef(effect_function YcH 1)after_started=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfSl {F} op(p:prog 64)(s t:state 64 F)ret:
(op=244 \/op=250) ->fst(Ykw p)=fst(Ykw(Yot op)) ->
prefix_target Yg6[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw p))after_started) ->
mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre en mid flag,evaluate(YdK p,s)=(None,pre) /\Yy pre=Yy en/\
reached p s(Yh guestFn_generic_call)en/\evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\
Yl7 en/\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
(forall ev rec bs pl rows n bo arr tx log builder msg fence first,YH ev ->Yed mid ev rec bs pl rows n bo arr tx log builder msg fence first ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros Kind Actual Cut M Run.
destruct(YgF _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site&last&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yyr _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs&b&ls&rt&flag&mid&fin&Args&Look&R&Body&Reach&Tail).
assert(Q:Yl7(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(Yll _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdFS op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(Yll _ _ _ _ Site),(proj1 M)in Fn;apply Yaod in Fn;subst b.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
exists pre,(set_locals ls(dec_clock site)),mid,flag;split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[exact Q|]]]]].
assert(End:Yl t=Yl fin).
{ destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs' &b' &ls' &rt' &val&z&u&A&L&B&T&E).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-;rewrite Body in B;injection B as<- <-;rewrite Tail in T;injection T as<-;rewrite Exit,E;reflexivity. }
split.
2:{ intros ev rec bs pl rows n bo arr tx log builder msg fence first Fr Im.
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
apply(YjU fin t ev rec bs pl rows n bo arr tx log builder msg fence first End).
exact(YqG after_started post fin ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first started_tail_checked Mp Fr(YjU mid post ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Im)Tail Logic.I). }
intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
Qed.
End QDW.

Module QRT.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qhu QaP.
Open Scope N_scope.

Import QaN Qbr.
Local Opaque evaluate.

 
Theorem YDo {F} mark p target:
prefix_target mark[]p=Some target ->
forall root(start s t:state 64 F)tag err,reached root start p s ->
evaluate(p,s)=(Some(Exception tag err),t) ->
evaluate(before_mark mark p,s)=(Some(Exception tag err),t) \/
exists u last,caller_path mark target u p s/\reached root start target u/\
evaluate(target,u)=(Some(Exception tag err),last).
Proof.
induction p;intros Q root start st t tag err Reach E;cbn[prefix_target]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as<-;right;exists st,t;split;[apply at_mark;exact Mark|auto]];try discriminate Q.
- cbn[before_mark];rewrite Mark,evaluate_eqn;rewrite evaluate_eqn in E;cbn[evaluate_body]in E|-*.
destruct(eval st e)as[val|]eqn:V;[|discriminate E].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate E].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
pose proof(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))as R.
destruct(IHp Q _ _ _ _ _ _ R Tail)as[Early|(u&last&Path&T&Run)].
+left;unfold set_var,upd_locals in Early;rewrite Early;reflexivity.
+right;exists u,last;split;[eapply after_dec;eassumption|auto].
- destruct(_&&_)%bool in Q;[|discriminate Q].
cbn[before_mark];rewrite Mark,evaluate_eqn;rewrite evaluate_eqn in E;cbn[evaluate_body]in E|-*.
rewrite fix_clock_evaluate in E|-*.
destruct(evaluate(p1,st))as[[r|]z]eqn:A;[left;exact E|].
pose proof(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))as R.
destruct(IHp2 Q _ _ _ _ _ _ R E)as[Early|(u&last&Path&T&Run)].
+left;exact Early.
+right;exists u,last;split;[eapply after_seq;eassumption|auto].
- cbn[before_mark];rewrite Mark,evaluate_eqn;rewrite evaluate_eqn in E;cbn[evaluate_body]in E|-*.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate E].
destruct(clock st=?0)eqn:Clock;[discriminate E|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E|-*.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
2:{ left;exact E. }
destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
destruct(IHp Q _ _ _ _ _ _ R Tail)as[Early|(u&last&Path&Target&Run)].
+left;rewrite Early;reflexivity.
+right;exists u,last;split;[eapply after_bind;eassumption|auto].
Qed.
End QRT.

Module Q7S.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi.
Open Scope N_scope.
Import finite_map.
Import QN Qk5 QJ Qa7 Qbi.
Local Opaque evaluate source_work Yi Yh.
Import asm.
Import QC2 QjP Qaw Qac QcI QU QDW QOr QeY Qacf QGw QoU Qch QjE Qag Qab Qap Qn5 QeF Qe2 Qeo Qbq Qaa.

Import QdX.

 
Theorem YfSm {F} op(p:prog 64)(s t:state 64 F)ret:
(op=244 \/op=250) ->fst(Ykw p)=fst(Ykw(Yot op)) ->
prefix_target Yg6[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw p))after_started) ->
mapped s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists pre en mid flag post fin,evaluate(YdK p,s)=(None,pre) /\Yy pre=Yy en/\
reached p s(Yh guestFn_generic_call)en/\evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\
Yl7 en/\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
Yl post=Yl mid/\mapped post/\evaluate(after_started,post)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros Kind Actual Cut M Run.
destruct(YgF _ _ _ _ Cut _ _ _ _ _(reached_root p s)Run)as(site&last&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yyr _ _ _ _ _ _ _ _ _ _ Site Bind)as(vs&b&ls&rt&flag&mid&fin&Args&Look&R&Body&Reach&Tail).
assert(Q:Yl7(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(Yll _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdFS op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(Yll _ _ _ _ Site),(proj1 M)in Fn;apply Yaod in Fn;subst b.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
assert(End:Yl t=Yl fin).
{ destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs' &b' &ls' &rt' &val&z&u&A&L&B&T&E).
rewrite Args in A;injection A as<-;rewrite Look in L;injection L as<- <- <-;rewrite Body in B;injection B as<- <-;rewrite Tail in T;injection T as<-;rewrite Exit,E;reflexivity. }
set(post:=set_var(strlit "started")flag(set_locals(locals site)mid))in*.
pose proof(path_mapped _ _ _ _ M Reach)as Mp.
exists pre,(set_locals ls(dec_clock site)),mid,flag,post,fin.
split;[exact Exec|split;[exact Data|split;[exact R|split;[exact Body|split;[exact Q|split]]]]].
- intros ->;assert(Same:fin=empty_locals(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals site)mid))).
{ apply(started_skip _ _ ret);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Tail]. }
rewrite End,Same;reflexivity.
- split;[reflexivity|split;[exact Mp|split;[exact Tail|exact End]]].
Qed.


Import Qe8 QRT.
Local Opaque evaluate source_work Yi Yh.
Local Example tail_quiet_c:evm_free YeH after_started=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem YfSn {F} op(p:prog 64)(s t:state 64 F)err:
(op=244 \/op=250) ->fst(Ykw p)=fst(Ykw(Yot op)) ->
prefix_target Yg6[]p=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw p))after_started) ->mapped s ->
evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->
evaluate(YdK p,s)=(Some(Exception(strlit "EvmErr")err),t) \/
exists pre en mid,evaluate(YdK p,s)=(None,pre) /\Yy pre=Yy en/\
reached p s(Yh guestFn_generic_call)en/\
Yl7 en/\
evaluate(Yh guestFn_generic_call,en)=(Some(Exception(strlit "EvmErr")err),mid) /\
Yl t=Yl mid.
Proof.
intros Kind Actual Cut M Run.
destruct(YDo _ _ _ Cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(site&last&Path&Site&Bind)];[left;exact Early|right].
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
rewrite evaluate_eqn in Bind;cbn[evaluate_body]in Bind.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Bind].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate Bind].
destruct(clock site=?0)eqn:Tick;[discriminate Bind|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Bind.
assert(Q:Yl7(set_locals ls(dec_clock site))).
{ assert(Installed:lookup_code Yi(strlit "generic_call")vs=Some(b,(ls,rt)))by(now rewrite<-(proj1 M),<-(Yll _ _ _ _ Site)).
rewrite Actual in Args;pose proof(YdFS op site vs b ls rt Kind Args Installed)as T;destruct T as(tr&addr&a&c&d&e&size&Tr&Ca&V&_&Z);exists tr,addr,a,c,d,e;auto 6. }
pose proof Look as Fn;rewrite(Yll _ _ _ _ Site),(proj1 M)in Fn;apply Yaod in Fn;subst b.
assert(Entry:QJ.entry_call site(strlit "generic_call")(fst(Ykw p))(Yh guestFn_generic_call)ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ _ _ _ _ Entry))as At.
destruct(evaluate(Yh guestFn_generic_call,_))as[[r|]mid]eqn:Body;[destruct r|];try discriminate Bind.
- destruct(_&&_)%bool;[|discriminate Bind].
destruct(evaluate(after_started,_))as[r fin]eqn:Tail;injection Bind as ->_.
exfalso;refine(Yjw(after_started,_)_ tail_quiet_c _ _ Tail err eq_refl).
exact(proj1(YQ _ _ _ _ Body(path_mapped _ _ _ _ M At))).
- injection Bind as -> -> <-.
exists pre,(set_locals ls(dec_clock site)),mid;exact(conj Exec(conj Data(conj At(conj Q(conj Body Exit))))).
Qed.
End Q7S.

Module QbDM.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import Qag QU QQ QY QhR Qc0 Qbn Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qac Qaa Qkl Qe8 Qjs.
Local Opaque evaluate Yi.
Lemma YFx {F} p q(s t:state 64 F)err:
code s=Yi ->evm_free YeH p=true ->
evaluate(Seq p q,s)=(Some(Exception evm_tag err),t) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(Some(Exception evm_tag err),t).
Proof.
intros C Free E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]u]eqn:A.
- injection E as -> <-;exfalso;exact(Yjw(p,s)C Free _ _ A err eq_refl).
- exists u;auto.
Qed.
Local Example clear_quiet:evm_free YeH YEG=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfSo {F}(s t:state 64 F)ev empty err:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->
exists u last branch,(branch=YPE \/branch=snd YxF) /\
reached Ybn s branch u/\
evaluate(branch,u)=(Some(Exception evm_tag err),last) /\Yl t=Yl last/\globals u=globals s/\
(forall a,(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory u a=memory s a).
Proof.
intros Code Ev Empty Run.
pose proof(reached_root Ybn s)as Root;rewrite begin_generic_shape in Run;change(reached Ybn s(Dec(strlit "empty")One(Var Global(strlit "evm_empty")) (Seq YEG(Dec(strlit "msg")One(Yba(strlit "ev")112)YaoX)))s)in Root.
destruct(Yd7x true _ _ _ _ _ _ err Run)as(e&z&Read&Next&End).
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e)in Read;rewrite Empty in Read;injection Read as<-.
set(x:=set_var(strlit "empty")(ValWord empty)s)in*.
assert(At:=reached_child _ _ _ _ _ _ Root(dec_run(strlit "empty")One(Var Global(strlit "evm_empty"))_ s(ValWord empty)Empty eq_refl)).
destruct(YFx YEG _ x z err Code clear_quiet Next)as(y&Clear&Body).
assert(Local:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YcMp x y ev empty Code Local Ev Empty Clear)as(G&Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Clear)).
destruct(Yd7x true _ _ _ _ _ _ err Body)as(v&last&V&Tail&End2).
destruct(QiG.YQU _ _ _ V)as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y)in*.
pose proof(reached_child _ _ _ _ _ _ AtY(dec_run(strlit "msg")One(Yba(strlit "ev")112)_ y(ValWord msg)V eq_refl))as D.
change(evaluate(Seq YUt(snd YxF),u)=(Some(Exception evm_tag err),last))in Tail.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(YUt,u))as[[r|]mid]eqn:Guard.
2:{ destruct(Yaoz _ _ Guard)as(-> &_).
exists u,last,(snd YxF);split;[now right|split].
- exact(reached_child _ _ _ _ _ _ D(seq_right_run _ _ _ _ Guard)).
- split;[exact Tail|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]]. }
injection Tail as -> ->.
unfold YUt in Guard;rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval u(fst(fst YxF)))as[[[w]| |]|]eqn:Test;try discriminate Guard.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|rewrite evaluate_eqn in Guard;discriminate Guard].
exists u,last,YPE;split;[now left|split].
- eapply reached_child;[eapply reached_child;[exact D|apply seq_left_run]|pose proof(branch_run(fst(fst YxF))YPE panLang.Skip u w Test)as Br;now rewrite On in Br].
- split;[exact Guard|split;[rewrite End,End2;reflexivity|exact(conj G Foot)]].
Qed.
End QbDM.

Module QbDN.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QdH QdX.
Local Opaque evaluate Yi.
Import Qpm QDx Qd8.
Lemma YfSp {F}(s t:state 64 F)ev rec gas bank val:
code s=Yi ->YH ev ->
YiG s ev rec ->
Yaoo s gas bank ->
evaluate(Yh guestFn_child_message,s)=(Some(panSem.Return val),t) ->
(exists m,val=ValWord m) /\ YiG t ev rec.
Proof.
intros C Fr((Ev&Cur& (empty&Empty) &Stack) &Ix)Args Run.
pose proof Stack as(base&height&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Floor&Ord&Top).
destruct(YP7 s t fp sp val C Sp Fp Ord Run)as(m&V&Low&High&Globals).
destruct(YVK s t fp sp gas bank val C Sp Fp Ord Args Run)
as(region&Above&End&Keep).
assert(Key:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Globals,FLOOKUP_UPDATE;match goal with|-context[if ?b then _ else _]=>destruct b eqn:E end;[congruence|reflexivity]. }
split;[now exists m|split].
- unfold Ya3,YF;rewrite Key by discriminate;split;[exact Ev|].
rewrite Key by discriminate;split;[exact Cur|split].
+exists empty;rewrite Key by discriminate;exact Empty.
+apply(YfBL s t ev Stack).
*intros a(i&In& ->);apply Keep;right.
pose proof(proj1(proj2 Fr))as Fit;change(w2n ev+280<=2965299200)in Fit.
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*exists fp,m;split;[rewrite Key by discriminate;exact Fp|].
rewrite Globals,FLOOKUP_UPDATE;split;[reflexivity|lia].
- apply(YiL s t ev);[apply Key;discriminate| |exact Ix].
intros i I;unfold Yj;apply Keep;right.
pose proof(proj1(proj2 Fr))as Fit;change(w2n ev+280<=2965299200)in Fit.
unfold YmJ in I;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbDN.

Module QbDO.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 QwW QBz Qmd QiG QaG Qa6 Qa0 QaP Qog QqM QaZ Qay QJ Qe5 Qx7 Qkl QnE Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 Qs3 Qgp QbF QZ QcZ QVi QaK Qa69 Qnu Qba QaN Qch Qbr QdU QAe Qq7 Ql5 Qdt Qap QxI Qgu Qbz QuA Qac QFn QEC Qe8 QIm Qjs QkY QbDM.
Local Opaque evaluate Yi.
Lemma YfSq {F}(s t:state 64 F)err:
code s=Yi ->Ya s(strlit "kind")(n2w 1) ->
evaluate(Yh guestFn_start_child,s)=(Some(Exception evm_tag err),t) ->
Yy t=Yy s.
Proof.
intros C Kind Run;rewrite start_child_exn_shape in Run.
destruct(Yd7x true _ _ _ _ _ _ err Run)as(v&u& [= <-] &B& ->).
lazymatch type of B with evaluate(?q,_) =_=>change(evaluate(q,Yju s)=(Some(Exception evm_tag err),u))in B end.
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate,(proj1(Yap2 s Kind))in B.
destruct(YJA _ _ _ _ _ B)as[(r&_&Guard)|(v&Guard&Rest)].
- destruct(YdJp _ _ _ _ _ _ Guard)as(M&G);exact(f_equal2 pair M G).
- exfalso;pose proof(evaluate_code_invariant _ _ _ _ Guard)as Cv.
change(code v=code s)in Cv;rewrite C in Cv.
destruct(YFx panLang.Skip _ v u err Cv eq_refl Rest)as(w&Skip&Start).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YFx YdJo _ v u err Cv ltac:(vm_compute;reflexivity)Start)as(z&Open&After).
exact(YdBn z u err(eq_trans(evaluate_code_invariant _ _ _ _ Open)Cv)After).
Qed.

Lemma YfSr {F}(s t:state 64 F)m err:
code s=Yi ->Ya s(strlit "cm")m ->
evaluate(launch_tail,s)=(Some(Exception evm_tag err),t) ->
Yy t=Yy s.
Proof.
intros C Cm E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(Exception evm_tag err),t))in E.
unfold discard in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in E.
cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_))as[[r|]z]eqn:Body;[destruct r|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;discriminate E.
- injection E as -> -> <-.
cbn[launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval]in A.
change(eval s(Var Local(strlit "cm")))with(FLOOKUP(locals s)(strlit "cm"))in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)eqn:? in A;[|discriminate A]end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(YdF4,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
injection A as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
exact(YfSq entry z err C eq_refl Body).
Qed.
End QbDO.

Module QjZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.

Import QdH QQC QSo Qmw QdX QUU QU7 QSy QVb QSp QAC Qi8 Qjv Qqi.

Import QPs QpU QBl Qad4 QGi Qgl.

Import QkM QbA9 Q5f QRN QGK.








Import QBo QGQ Qzm Qrb QwR QbI QaG Qce QnO QBk QbZ Qbn Qb4 QNm QA5 Qkn Qd9 QJp QLg QkA Qcz Qai QcO QbB QG Qau Qa4 Qaj Qcm Qbe QHT QO6 QN4 Qym QtZ Qkw QqE QJg Qtn QPM QbAA Qaql QCs Qgy Qd3.

Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq Qep QaL QJ Qac.
Import QkF QaA QcW Qbp Qah ProtectedGlobal QbX Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ Qaqc QHS QwY Qcg Qqm QtM Qro Qbz Qqx Qet Qbc QQ Qkm Qaq QwG QfN QiP QN2 QbP QaS Qad Qb3.

Import QU8 QFh QkN QgA Qav QaX Qc4 Qj8 Qfb QbY Qba Qh7 QAf QcZ.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Lemma YfSs {F}(s t:state 64 F)root stack ev rec tail l k:
mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Y8 s ->
evaluate(YV,s)=(None,t) ->source_work YI YV s=Some k ->
YfFp s t k \/xinv ev rec tail l t.
Proof.
intros M N Live(hp&fp&sp& (Hp&_) &_&Hi&_)Run Work.
destruct(YnJ s t k(proj1 M)Run Work)as[Finish|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)];[left;now left|].
destruct(YpZ(w2n b))eqn:C;[|left;right;exists pc,b;auto].
set(en:=Ybm(Ya5 s)pc)in*.
pose proof(YfBK en u root stack ev rec tail l hp(w2n b)C Fetch M N Hp Hi Live Call)as Lu.
right;apply(Yhg u t root stack ev rec tail l N(f_equal(@Yy _)End));[|exact Lu].
apply YzT;[exact(YQ _ _ _ _ Call M)|exact(YQ _ _ _ _ Run M)].
Qed.




Lemma Yip {F}(s t:state 64 F)ev rec xs:memory t=memory s ->spill_chain s ev rec xs ->spill_chain t ev rec xs.
Proof.
intros Mem C;induction C as[ev rec R|ev rec parent prev kind msg tail K L C IH].
- apply spill_root;unfold Yj in*;rewrite Mem;exact R.
- apply(spill_child t ev rec parent prev kind msg tail K);[|exact IH].
unfold YiQ,Yj in*;rewrite Mem;exact L.
Qed.







Import QbB Qcz Qai QG Qaa Qaj QQ QaE.
Import SourceSemantics.
 
End QjZ.

Module QbDP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.

Import QdH QQC QSo Qmw QdX QUU QU7 QSy QVb QSp QAC Qi8 Qjv Qqi.

Import QPs QpU QBl Qad4 QGi Qgl.

Import QkM QbA9 Q5f QGK.








Import QBo QGQ Qzm Qrb QwR QbI QaG Qce QnO QBk QbZ Qbn Qb4 QNm QA5 Qkn Qd9 QJp QLg QkA Qcz Qai QcO QbB QG Qau Qa4 Qaj Qcm Qbe QHT QO6 QN4 Qym QtZ Qkw QqE QJg Qtn QPM QbAA Qaql QCs Qgy Qd3.

Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq Qep QaL QJ Qac.
Import QkF QaA QcW Qbp Qah ProtectedGlobal QbX Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ Qaqc QHS QwY Qcg Qqm QtM Qro Qbz Qqx Qbc QQ QN2 QaS Qad Qb3.

Import QU8 QFh QkN QgA Qav QaX Qc4 Qj8 Qfb QbY Qba Qh7 QAf QcZ.

Import QjZ QoN QfN QwG QiP Qkm Qaq QRN QbP Qet.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Fixpoint parked_packets {F}(s:state 64 F)(tail:list(word 64*word 64)):Prop:=
match tail with[]=>True|(p,r)::older=>(exists l,YCn s p r l/\Yj s p 88=panSem.Word l) /\YfAZ s p older/\parked_packets s older end.

Lemma YfSt {F}(s t:state 64 F)root stack p r older:
nested_frames root stack((p,r)::older) ->Yct s p r ->Yyw s older ->YfAZ s p older ->
(forall a,w2n r+104<=w2n a ->memory t a=memory s a) ->YfAZ t p older.
Proof.
intros N Act Tl Sep High tab stride T136 T8 Sb q u b len In Rt a Cw.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct(Ylv _ _ _ _ _ N q u In)as(Above&Fq).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&P136&R0&O0&_&Rb&_).
pose proof O0 as(O1&O2&O3&O4&O5).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(E136:Yj t p 136=Yj s p 136)by(unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hdr:forall i,i<88 ->Yj t tab0 i=Yj s tab0 i)
by(intros i I;unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Hdr in T8 by lia.
pose proof(YeK s q u(Tl q u In))as(tab' &ok&on&oo&oc&size' &stride' &Q136&R' &Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->Yj t tab' i=Yj s tab' i/\Yj t q i=Yj s q i).
{ intros i I;unfold Yj;split;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:Yev s q b len).
{ destruct Rt as(tb&k&n&o&c&R136&K32&N40&O48&C80&Cb&Low& -> &Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as<-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;
rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(YfAK s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb q u b len In Rs a Cw)).
Qed.

Theorem YfSu {F}(s t:state 64 F)root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->Yyw s tail ->parked_packets s tail ->
(forall a,w2n ev+280<=w2n a ->memory t a=memory s a) ->parked_packets t tail.
Proof.
revert root stack ev rec;induction tail as[|(p,r)older IH];intros root stack ev rec N Tl Pk High;[exact I|].
inversion N as[|root' stack' parent prev tail' child rec' Old Frame Below Gap];subst.
destruct Pk as((l&Pl&L88) &Sep&Rest).
destruct(YaM _ _ _ Old)as((Fp&Gp&_) &_).
pose proof Fp as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Tl':Yyw s older)by(intros q u In;exact(Tl q u(or_intror In))).
assert(Off:forall i,i<=232 ->w2n(p+n2w i)%w=w2n p+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall i,i<=232 ->memory t(p+n2w i)%w=memory s(p+n2w i)%w)by(intros i I;apply High;rewrite Off by lia;lia).
split;[|split].
- exists l;split;[intros b c Bb Cc;unfold Yj in Bb,Cc;rewrite Kp in Bb,Cc by lia;exact(Pl b c Bb Cc)|unfold Yj;rewrite Kp by lia;exact L88].
- apply(YfSt s t root stack' p r older Old(Tl p r(or_introl eq_refl))Tl' Sep).
intros a A;apply High;lia.
- apply(IH root stack' p r Old Tl' Rest);intros a A;apply High;lia.
Qed.
End QbDP.

Module Qzg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.

Import QdH QQC QSo Qmw QdX QUU QU7 QSy QVb QSp QAC Qi8 Qjv Qqi.

Import QPs QpU QBl Qad4 QGi Qgl.

Import QkM QbA9 Q5f QGK.








Import QBo QGQ Qzm Qrb QwR QbI QaG Qce QnO QBk QbZ Qbn Qb4 QNm QA5 Qkn Qd9 QJp QLg QkA QcO Qau Qa4 Qcm Qbe QHT QO6 QN4 Qym QtZ Qkw QqE QJg Qtn QPM QbAA Qaql QCs Qgy Qd3.

Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq Qep QaL QJ Qac.
Import QkF QaA QcW Qbp Qah ProtectedGlobal QbX Qae.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ Qaqc QHS QwY Qcg Qqm QtM Qro Qbz.

Import Qbc QN2 QaS Qad Qb3.

Import QU8 QaX Qc4 Qj8 Qfb QAf QcZ.

Import QjZ QoN QfN QwG QiP Qkm Qaq QRN QbP Qet.

Import QbDP QFh QkN QgA Qav QbY Qba Qh7 Qqx QbB Qcz Qai QG Qaa Qaj QQ QaE.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Yuw {F}(start s:state 64 F):=YSI start s/\
forall ev rec tail,YaK s ev rec tail ->(exists l,xinv ev rec tail l s) /\parked_packets s tail.

Lemma YfSv {F}(s t:state 64 F)root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->Yyw s tail ->memory t=memory s ->parked_packets s tail ->parked_packets t tail.
Proof. intros N Tl Mem Pk;exact(YfSu s t root stack ev rec tail N Tl Pk(fun a _=>f_equal(fun m=>m a)Mem)). Qed.

Lemma YfSw {F}(s:state 64 F)tail:parked_packets s tail ->parked_packets(dec_clock s)tail.
Proof. induction tail as[|(p,r)older IH];[auto|intros(A&B&C);exact(conj A(conj B(IH C)))]. Qed.

Lemma YfSx {F}(start s:state 64 F):Yuw start s ->Yuw start(dec_clock s).
Proof.
intros(B&X);split;[exact(YfFz start s B)|].
intros ev rec tail(E&R&C);destruct(X ev rec tail(conj E(conj R(Yip(dec_clock s)s ev rec _ eq_refl C))))as(Xl&Pk).
exact(conj Xl(YfSw s tail Pk)).
Qed.

Theorem YfSy {F}(start s t:state 64 F)k:
mapped s ->Yuw start s ->Y8 s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some k ->
(YfFp s t k ->Yuw start t) ->Yuw start t.
Proof.
intros M(B&X)Arena Run Work Rest.
pose proof B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &Pk).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfSs s t root stack ev rec tail l k M Nest Xs Arena Run Work)as[Other|Xt];[exact(Rest Other)|].
destruct(YfFq s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)];[exact(Rest Other)|].
destruct(YUV start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&La).
pose proof Xs as(_& (_&Tl&_) &_).
assert(Pt:parked_packets t tail).
{ apply(YfSu s t root stack ev rec tail Nest Tl Pk).
intros a A;apply Keep;split;[right;exact A|].
intro E;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi;lia);lia. }
split.
- exact(YfG0 start s t k M B Arena Run Work(fun O=>proj1(Rest O))).
- intros ev' rec' tail'(E&R&C).
pose proof(proj1 Next)as(Et&Ct&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Yls t ev rec _ Sp _ C)as Eq;injection Eq as<-.
exact(conj(ex_intro _ l Xt)Pt).
Qed.




Import Qcy.
 
Theorem YfSz {F}(start s:state 64 F):
Yne s ->YSI start s ->
(forall ev rec,YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->exists l,xinv ev rec[]l s) ->
Yuw start s.
Proof.
intros(p&r&E&R&Tag)B X;split;[exact B|].
intros ev rec tail(E' &R' &C).
rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(Yls s p r _ C _(spill_root s p r Tag))as Eq;injection Eq as ->.
split;[exact(X p r E R)|exact I].
Qed.
End Qzg.

Module QbDQ.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Lemma linked_header_below_scratch {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b:
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
forall off,off=168 \/off=176 ->w2n(Yaa(memory s)ev off)+32<=scratchStart.
Proof.
intros(G& (h&Rows) &A&B).
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first ev h a b G Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&_).
assert(Bound:forall r,YaP s hp r ->w2n(Yx r)+88<=w2n hp).
{ intros r((Base&Width&Wide&Rep) &_);exact(proj2(proj2(YcA s hp _ _ _ _ Rep Base Wide _ _(or_introl(conj eq_refl eq_refl))))). }
change(w2n hp<=scratchStart)in Limit;intros off[->| ->];[rewrite<-Pa;pose proof(Bound _ Ra)|rewrite<-Pb;pose proof(Bound _ Rb)];lia.
Qed.
Import QQN Qj3 QoU Qac Qag QadS QBc QdX Qfv Qb3z QdB.
Theorem YfT0 input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y8 s ->child_arena s rec ->Yjf ev rec tail ->
Yet s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydb s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists en opened child,reached Ybn s(Yh guestFn_frame_open)en/\reached QG.entry_call start(Yh guestFn_frame_open)en/\evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
FLOOKUP(globals opened)(strlit "ev")=Some(ValWord child) /\YH child/\w2n child+280<=w2n ev/\
YPI opened child 168 264/\YPI opened child 176 272/\(exists childrec,scratchStart<=w2n childrec/\w2n childrec+104<=w2n child/\Ya3 opened child childrec) /\(Yet opened bs pl rows n bo arr tx log builder rootmsg fence first/\Ydb opened bs pl rows n bo arr tx log builder rootmsg fence first child a b) /\
exists ready endcall rv,reached Ybn s Qgu.YmC ready/\Yl ready=Yl opened/\Qgu.YiP ready(strlit "csnap"::Qgu.YfD) /\evaluate(Qgu.YmC,ready)=(Some(panSem.Return rv),endcall) /\Yy t=Yy endcall/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory ready addr=memory s addr) /\exists cm,Yj ready child 112=panSem.Word cm/\w2n child+280<=w2n cm/\w2n cm+176<=dimword 64/\(Yl7 s ->Yiw ready cm).
Proof.
intros D start Site Ev(hp&fp&sp& (Hp&Fp&Sp) &Order)Ar Geo Ix Group Run.
pose proof(linked_header_below_scratch s bs pl rows n bo arr tx log builder rootmsg fence first ev a b Group)as Tabs.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(YeE input ctxt s0 k _ _ _(strlit "evm_empty")D Site(or_introl eq_refl))as(empty&Empty).
destruct(YdF2 s t ev rec tail empty(proj1 Ms)Ev Empty Ar Geo Run)
as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S&Fp' &Low&High&G&Addr&Stor&Outer&Keep&Qmsg).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S;injection S as<-.
pose proof(Yn _ _ _ _ _ _ Site R)as At.
destruct(YdF7 Ybn s site last msg _(proj1 Ms)Cm R Launch)
as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last).
pose proof(Yn _ _ _ _ _ _ Site LocalOpen)as Reach.
assert(Mem:memory en=memory site)by exact(f_equal fst Data).
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbI hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YLF;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbI;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(A:Yaa(memory en)msg 152=Yaa(memory s)ev 168).
{ unfold Yaa;rewrite Mem;unfold Yj in Addr;rewrite Addr;reflexivity. }
assert(B:Yaa(memory en)msg 160=Yaa(memory s)ev 176).
{ unfold Yaa;rewrite Mem;unfold Yj in Stor;rewrite Stor;reflexivity. }
pose proof Order as(_&Limit&Floor&_).
assert(Dom:memaddrs en=memaddrs s)by(rewrite(YbD _ _ _ _ Reach),(YbD _ _ _ _ Site);reflexivity).
assert(Endian:be en=be s)by(rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Site);reflexivity).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(YGi en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(exact(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D Reach(or_introl eq_refl))).
assert(Cont:Yqb en)by(exact(YeE input ctxt s0 k _ _ en(strlit "cur_cont")D Reach ltac:(cbn;auto))).
destruct(YUN en opened ev(n2w 1)msg hp fp msg frame Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Hend&Old&_).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f&top&_&T&_&Cl);rewrite Sp in T;injection T as<-;destruct Geo as(_&Gap&_);lia. }
destruct(Y5c en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before(proj1 Geo)Open)as(child& -> &Fr&End&SeparatedRanges).
destruct(Yd1O input ctxt s0 k en opened msg(n2w 1) (ValWord child)hp fp msg D Reach K M
ltac:(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto)Ord(N.le_refl _)Room CodeRoom
ltac:(intros i[->| ->];[rewrite A;apply Tabs;auto|rewrite B;apply Tabs;auto])Open)
as(child2& [= <-] &Active& (H1&H2) &S1&S2).
destruct(YS1 en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom(Ybp en msg 40) (Ybp en msg 48)Open)as(other&Far& [= <-] &_&_&Ptr&_).
exists en,opened,child;split;[exact LocalOpen|];split;[exact Reach|split;[exact Open|split;[exact Active|split;[exact Fr|split]]]].
- lia.
- split;[exact S1|split;[exact S2|split]].
{ pose proof(YGM en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YTp en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Stack&_).
exists cr;split;[exact Bottom|split;[exact Gap|split;[exact Act|split;[exact Cur|split;[exact(Ytf _ _ _ _(strlit "evm_empty")Em Open)|exact Stack]]]]]. }
split.
2:{ exists ready,endcall,rv;split;[exact After|split;[exact AF|split;[exact Scalars|split;[exact Resumed|split;[exact(eq_trans(f_equal(@Yy _)Outer)Last)|]]]]].
split.
2:{ exists msg;split;[change(Yj(Yl ready)child 112=panSem.Word msg);rewrite AF;exact Ptr|split;[exact End|split;[exact Room|]]].
intro Q;change(Yiw(Yl ready)msg);rewrite AF;change(Yiw opened msg).
apply(YdEp site opened msg(w2n msg)Room(N.le_refl _));[rewrite(proj1(evaluate_invariants _ _ _ _ Open)),(YbD _ _ _ _ LocalOpen),(YbD _ _ _ _ R);reflexivity|intros x Hi;rewrite(Far Em x Hi),Mem;reflexivity|exact(Qmsg Q)]. }
intros addr H Away;pose proof(f_equal(@Yy _)AF)as Frozen;change(Yy ready=Yy opened)in Frozen;rewrite(f_equal fst Frozen:memory ready=memory opened),(Far Em addr ltac:(lia)),Mem;apply Keep;auto. }
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts"] ->FLOOKUP(globals opened)key=FLOOKUP(globals s)key).
{ intros key In;assert(Full:List.In key(map strlit["bs";"ts";"heap_ptr"]))by(destruct In as[<-|[<-|[]]];cbn;auto);pose proof((proj1(forallb_forall _ _))opening_group_keys key Full)as Checked;apply andb_true_iff in Checked as(_&Bound);rewrite(YbG key _(Ybx key 10)_ Bound en opened _(proj1 Me)Open),Gen;destruct In as[<-|[<-|[]]];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(evaluate_invariants _ _ _ _ Open)as(Do&_&By&_).
split.
{ apply(YesV s opened bs pl rows n bo arr tx log builder rootmsg fence first hp Hp Hend Ix);try congruence.
- intros key[<-|[<-|[<-|[]]]];[exact(eq_trans Hend(eq_sym Hp))|apply Keys;now left|apply Keys;right;now left].
- intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|change(w2n hp<=scratchStart)in Limit;lia]. }
apply(YdEm s opened bs pl rows n bo arr tx log builder rootmsg fence first ev child a b Group Fr);[intros h H;unfold Yo in H;rewrite Hp in H;injection H as<-;exact Hend|apply Keys;cbn;auto|apply Keys;cbn;auto|congruence|congruence| |congruence|congruence].
intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|exact Small].
Qed.
End QbDQ.

Module QbDR.
Import QZ4 Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAO QbAT Qjt Qj4 QdG QG Qaf QJ Qa2 QGR QaT QkT Qah Qaa Qm6 QQ QT QN Qap.

Import QbAb Qyg QbAq QafN Qbg QfI Qag QlW Qaw Qac Qay QaB QmG Qat QaE Qb56 Qjt QcG Qcs QbN Qft Qan2 QbAK QbAs QU.



Import QbAu QbAt QfN QU8 QbA1 QsJ QQ QbAr QaS Qb9y Qy0 QLI QaO QiP QZ QY QDa QEk Qf0 Qad Qae Qap QaF QG Qah Qaf Qab Ql3 QfO Qax QN QT Qm6 Qce.
Open Scope N_scope.
Local Opaque evaluate.

 
Lemma YfT1 {F}(s t:state 64 F)ev rec entry cursor rv a:
Yct s ev rec ->mapped s ->YH ev ->Yo s cursor ->w2n cursor<=w2n Yz ->
Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->w2n ev+280<=w2n a ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&P136&R&Order&Own&Rb&Lh&Cl)M Fr Hp Lim E Log Hi Run.
set(P:=fun x=>x=(ev+n2w 88)%w \/x=a).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:forall x,P x ->w2n x+8<=w2n cursor \/scratchStart<=w2n x)by(intros x[->| ->];right;[rewrite Off by lia|];lia).
assert(OwnP:YiX s ev P).
{ destruct Own as(l&data&count&c&L88&Words&Sl&Lp&Pos&Fit&Span&Disj).
exists l,data,count,c;repeat(split;[assumption|]).
intros x[->| ->]W;[exact(Disj _(or_introl eq_refl)W)|].
destruct W as[(j&J&E2)|(Lo&Hi2)];[|lia].
apply(f_equal(@w2n 64))in E2;destruct J as[<-|[<-|[<-|[]]]];rewrite Yq in E2 by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Yf9u s t ev entry cursor rv P M Fr Hp Lim Band ltac:(left;reflexivity)OwnP E Log Run)as(_&Keep).
exact(Keep a(or_intror eq_refl)).
Qed.

 
Theorem YfT2 input ctxt s0 k en t ev rec hp rv a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)en ->YH ev ->YF en ev ->
Yo en hp ->w2n hp<=w2n Yz ->
Yct en ev rec ->(forall a,Yec en ev a ->scratchStart<=w2n a) ->w2n ev+280<=w2n a ->
evaluate(Yh guestFn_emit_transfer_log,en)=(Some(panSem.Return rv),t) ->memory t a=memory en a.
Proof.
intros D start M Enter Fr Ev H Hi Pk Scr Ha Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lo:scratchStart<=w2n a)by lia.
destruct(YfFj en t rv Me Run)as[Same|(x&b&ls&rt&v&z&At&E&Ex&Same)].
- rewrite(f_equal fst Same:memory t=memory en);reflexivity.
- pose proof(YP _ _(proj1 Me)_ _ At)as Cx.
destruct(ProofBatch0082.QbAu.heap_checks)as(Table&Marks&Pure&NoInit).
assert(NoReset:forall q y args,reached(Yh guestFn_emit_transfer_log)en q y ->YN q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)_ _ _ _(proj1 Me)NoInit Visit)as Off.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
destruct(Ym9 _ en(w2n hp)(proj1 Me)NoReset YfFh Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))ProofBatch0082.QbAu.log_site x At eq_refl)as(h&Ptr&Bound).
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Me)ProofBatch0082.QbAu.ev_check At))Ev)as Owner.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
assert(Px:Yct x ev rec).
{ apply(Ynl en x ev rec Pk(YzT en x Me Mx)).
- intros low(h0&H0&L0&U0);exists h;split;[exact Ptr|];unfold Yo in H;rewrite H in H0;injection H0 as<-;lia.
- intros c A;exact(YfFi input ctxt s0 k en x ProofBatch0082.QbAu.log_site ProofBatch0082.QbAu.log_args c D(proj1 M)Enter(Scr c A)At(conj eq_refl eq_refl)). }
destruct(Ydh x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E ProofBatch0082.QbAu.append_decl eq_refl eq_refl)as(w& -> &Read&Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as<-.
destruct(Ydh x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E ProofBatch0082.QbAu.append_decl eq_refl eq_refl)as(entry&_&_&Log).
rewrite(f_equal fst Same:memory t=memory z).
rewrite(YfT1(set_locals ls(dec_clock x))z ev rec entry h v a Px Mx Fr Ptr(proj2 Bound)Name Log Ha Ex).
exact(YfFi input ctxt s0 k en x ProofBatch0082.QbAu.log_site ProofBatch0082.QbAu.log_args _ D(proj1 M)Enter Lo At(conj eq_refl eq_refl)).
Qed.
End QbDR.

Module QX7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QwJ QdG QbAQ QjU Qjt Qap QacM QQv Qbw Qbg QaU Qag QJ Qao Qaf Qaa QG QN QT Qax Qdv.

Open Scope N_scope.
Local Opaque evaluate.

Import Qj4 QaV QcR Qe8 QdW.
Local Definition YfT3(p:prog 64):bool:=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "emit_transfer_log")|_=>false end.

Local Example emitter_prefix_checked:
forallb(YaG YfT3 ProofBatch0082.Qj4.YfCd)(functions guestAst)=true/\
reached_prefix_check YfT3 ProofBatch0082.Qj4.YfCd
(arithmetic_read_only prologue_reads)ProofBatch0082.Qj4.YfCe prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YWB input ctxt initial k en s site a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start prologue en ->
lower<=clock(snd(evaluate(prologue,en))) ->
(forall p u args body ls rt r z,reached prologue en p u ->YN p(strlit "move_ether")args ->
QJ.entry_call u(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,z) ->Yaf r ->lower<=clock z ->memory z a=memory u a) ->
reached prologue en site s ->(exists args,YN site(strlit "emit_transfer_log")args) ->
memory s a=memory en a.
Proof.
intros D start Root Time Transfer Visit Here.
assert(C0:code start=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D). }
pose proof(YP _ _ C0 _ _ Root)as C.
assert(Mark:YfT3 site=true).
{ destruct Here as(args&H);destruct site;cbn in H|-*;try contradiction;destruct H as[->_];reflexivity. }
pose proof(emitter_prefix_checked)as(Closed&Prefix).
refine(reached_prefix_sound YfT3 ProofBatch0082.Qj4.YfCd
(arithmetic_read_only prologue_reads)ProofBatch0082.Qj4.YfCe prologue en
(Ymt a(memory en a))(YwX a(memory en a))_ _ Closed prologue Prefix
en site s C(reached_root _ _)eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
apply(YwX _ _ u t);[|exact Prior].
exact(Ydk prologue_reads YbMk p Pure u t outcome
(YP _ _ C _ _ At)Run).
- intros p f args Summary Called u body ls rt outcome t At Prior Enter Run Flow.
unfold ProofBatch0082.Qj4.YfCe in Summary;apply orb_true_iff in Summary as[Pure|Move].
+pose proof Enter as(vs&Operands&Lookup&Tick).
pose proof(YP _ _ C _ _ At)as Cu;rewrite Cu in Lookup.
apply(YwX _ _ u t);[|exact Prior].
exact(YbMk f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
+apply bool_decide_spec in Move;subst f;unfold Ymt in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Called Enter)as Inside.
pose proof(YaO _ _ _ _ Inside)as Cut;rewrite Run in Cut;cbn[snd]in Cut.
exact(eq_trans(Transfer p u args body ls rt outcome t At Called Enter Run Flow ltac:(lia))Prior).
Qed.
End QX7.

Module QbDS.
Import QZ4 Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAO QbAT Qjt Qj4 QdG QG Qaf QJ Qa2 QGR QaT QkT Qah Qaa Qm6 QQ QT QN Qap.

Import QbAb Qyg QbAq QafN Qbg QfI Qag QlW Qaw Qac Qay QaB QmG Qat QaE Qb56 Qjt QbAr Qax Ql3 QcG Qcs QbN Qft Qan2 QfO QaS QbAK QbAs QbAu QbAt QfN QU8 QbA1 QsJ QiP QDa QEk QRx QbAx QR2 QbBK QY Qyy QJ Qaa Qah QkT QdG QwJ Qj4 Qab Qaf Qe8 QgI QbBN QaF QG Qns Qci QaU QQ QZ Q48 QeN QbDR QbAO QbI Qsk QbBO QGK Qad Qae.
Open Scope N_scope.
Local Opaque evaluate.

Definition YfT4 {F}(p:state 64 F)ev rec bs tx msg fence first frames(x:state 64 F):=
YfIU p ev rec x/\YDd x bs tx msg fence first frames.

Lemma YfT5 {F}(x y:state 64 F)bs tx msg fence first frames:
Yy y=Yy x ->mapped x ->mapped y ->be y=be x ->
YDd x bs tx msg fence first frames ->YDd y bs tx msg fence first frames.
Proof.
intros E Mx My B(C&Full).
pose proof(f_equal fst E:memory y=memory x)as Mem;pose proof(f_equal snd E:globals y=globals x)as Gl.
split.
- apply(YfIc x y bs tx msg fence first frames C Full(YzT x y Mx My)B);
[intros k _;rewrite Gl;reflexivity|intros a _;rewrite Mem;reflexivity|intros p r _ a _;rewrite Mem;reflexivity].
- intros p r I;exact(proj1(YfIX x y p r E Mx My(Full p r I))).
Qed.

 
Theorem YfT6 input ctxt s0 k p z rr ev rec bs tx msg fence first frames:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start prologue p ->
YF p ev ->YH ev ->Yct p ev rec ->
(forall a,Yec p ev a ->scratchStart<=w2n a) ->
(forall a,Yec p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,Yec p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Ywz p a) ->
YDd p bs tx msg fence first frames ->
(forall q r,List.In(q,r)frames ->YH q/\w2n ev+280<=w2n r+104) ->
(forall site f u args body ls rt r t,(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue p site u ->YN site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->
YDd u bs tx msg fence first frames ->YDd t bs tx msg fence first frames) ->
(forall site u args body ls rt,reached prologue p site u ->YN site(strlit "emit_transfer_log")args ->
QJ.entry_call u(strlit "emit_transfer_log")args body ls rt ->
YhL(set_locals ls(dec_clock u))(strlit "vm_system_address") /\YfCG(set_locals ls(dec_clock u))) ->
evaluate(prologue,p)=(rr,z) ->Yaf rr ->YfT4 p ev rec bs tx msg fence first frames z.
Proof.
intros D start M Root Act Fr Pk0 Scr Out Move C0 Frs Mut EmitF Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
set(L:=fun x:state 64 HostMemory.HostMemory=>forall y,Yy y=Yy x ->mapped y ->be y=be p ->
YfT4 p ev rec bs tx msg fence first frames y).
pose proof(YQ _ _ _ _ Run Mp)as Mz.
assert(Bz:be z=be p)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
enough(Lz:L z)by exact(Lz z eq_refl Mz Bz).
apply(YfG7 p z L 0 rr Cp Run Flow(N.le_0_l _)).
- intros u t E Lu y Ey My By;exact(Lu y(eq_trans Ey E)My By).
- intros y E My By;split.
+apply(YfIV p p y ev rec E Mp My);split;[exact Pk0|split;[auto|split;[reflexivity|split;reflexivity]]].
+exact(YfT5 p y bs tx msg fence first frames E Mp My By C0).
- intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ Pu y E My By.
pose proof(Yn _ _ _ _ _ _ Root At)as Ru.
pose proof(path_mapped _ _ _ _ M Ru)as Mu.
pose proof(YP _ _ Cp _ _ At)as Cu.
assert(Bu:be u=be p)by exact(reached_byte_order _ _ _ _ At).
destruct(Pu u eq_refl Mu Bu)as(Qu&Cq).
set(en:=set_locals ls(dec_clock u))in*.
assert(Child:child_run site u body en).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Ru Child)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(YQ _ _ _ _ Ex Men)as Mt.
assert(Bt:be t=be u)by exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ex)))).
assert(Bty:be y=be t)by(rewrite By,Bt,Bu;reflexivity).
pose proof(eq_trans(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At))Act)as EvU.
assert(Mono:forall low,YaJ low(globals u) ->YaJ low(globals t))
by(intros low Lw;exact(YXT u t f args body ls rt r low Cu(Y3g f Wr)Enter Lw Ex Fl)).
pose proof Qu as(Pk&Ow&K8&K232&K88).
assert(Sub:forall a,Yec u ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Yec p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w)
by(intros a[O|R];[left;exact(Ow a O)|right;exact R]).
assert(Cen:YDd en bs tx msg fence first frames)
by exact(YfT5 u en bs tx msg fence first frames eq_refl Mu Men eq_refl Cq).
enough(Qt:YfT4 p ev rec bs tx msg fence first frames t).
{ destruct Qt as(Qt&Ct);split;[exact(YfIV p t y ev rec E Mt My Qt)|exact(YfT5 t y bs tx msg fence first frames E Mt My Bty Ct)]. }
destruct(Y3g f Wr)as[->|[->| ->]].
+split;[|exact(Mut site _ u args body ls rt r t(or_introl eq_refl)At Here Enter Ex Fl Cq)].
apply(q_step p u t ev rec Qu Mu Mt Mono).
intros a A;exact(Move a(Sub a A)site u args body ls rt At Here Enter r t Ex Fl).
+split;[|exact(Mut site _ u args body ls rt r t(or_intror eq_refl)At Here Enter Ex Fl Cq)].
apply(q_step p u t ev rec Qu Mu Mt Mono).
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1 ProofBatch0082.Q48.writer_bodies)in Eb;subst body.
intros a A;assert(High:scratchStart<=w2n a)by(destruct(Sub a A)as[B|[->| ->]];[exact(Scr a B)|rewrite Off by lia;lia|rewrite Off by lia;lia]).
pose proof(@Qns.Y1m HostMemory.HostMemory a High)as Ma.
destruct A as[O|[->| ->]].
*destruct(Out a(Ow a O))as[->|[->|Outside]].
-- exact(YfII input ctxt s0 k site u args ls rt ev 88 r t D Ru Here Enter EvU Fr(or_introl eq_refl)Ex Fl).
-- exact(YfII input ctxt s0 k site u args ls rt ev 136 r t D Ru Here Enter EvU Fr(or_intror eq_refl)Ex Fl).
-- exact(YfHu input ctxt s0 k site u args ls rt ev a r t D Ru Here Enter EvU Fr(Scr a(Ow a O))(or_introl Outside)Ma Ex Fl).
*refine(YfHu input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl);
[rewrite Off by lia;lia|right;exists 8;split;[right;left;reflexivity|reflexivity]].
*refine(YfHu input ctxt s0 k site u args ls rt ev _ r t D Ru Here Enter EvU Fr _ _ Ma Ex Fl);
[rewrite Off by lia;lia|right;exists 232;split;[right;right;right;reflexivity|reflexivity]].
+destruct(EmitF site u args body ls rt At Here Enter)as(Sys&Layout).
pose proof(YrU u _ args body ls rt Cu Enter(proj2(proj2 ProofBatch0082.Q48.writer_bodies)))as Quiet.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 ProofBatch0082.Q48.writer_bodies))in Eb;subst body.
destruct r as[res|];[|contradiction].
destruct res;cbn in Fl;try contradiction.
2:{ subst;exfalso;exact(Yjw(_,en)(YP _ _(proj1 M)_ _ Ren)Quiet _ _ Ex _ eq_refl). }
assert(Hp:exists hp,Yo u hp/\w2n hp<=w2n Yz)
by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&_&R&_);exact(ready_heap u _ _ _ _ _ _ _ R)).
destruct Hp as(hp&H&Hi).
assert(Pen:Yct en ev rec)by(apply(Ynl u en ev rec Pk eq_refl);[intros low Lw;exact Lw|intros;reflexivity]).
assert(Sen:forall a,Yec en ev a ->scratchStart<=w2n a)
by(intros a A;exact(Scr a(Ow a(Y5G u en ev rec a Pk ltac:(intros;reflexivity)A)))).
split.
*split;[|split;[|split;[|split]]].
-- exact(YfFk input ctxt s0 k en t ev rec hp _ D M Ren Fr EvU H Hi Pen Sen Ex).
-- intros a A;apply Ow;apply(YfIT u t ev rec a Pk);[|exact A].
intros tab T b B;exact(YfFo input ctxt s0 k en t ev rec hp _ tab b D M Ren Fr EvU H Hi Pen Sen T B Ex).
-- rewrite(YfFm input ctxt s0 k en t ev rec hp _ 8 D M Ren Fr EvU H Hi Pen Sen(or_introl eq_refl)Ex);exact K8.
-- rewrite(YfFm input ctxt s0 k en t ev rec hp _ 232 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_intror eq_refl))Ex);exact K232.
-- rewrite(YfFm input ctxt s0 k en t ev rec hp _ 88 D M Ren Fr EvU H Hi Pen Sen(or_intror(or_introl eq_refl))Ex);exact K88.
*pose proof Cen as((owns&Rt&_) &_).
pose proof Rt as(h2&_&_&_&H2&Al2&Lim2&_).
apply(YfIi en t h2 _ bs tx msg fence first frames Men Sys H2 Al2 Lim2 Layout Ex Cen(fun q r I=>proj1(Frs q r I))).
intros q r I a A B;pose proof(proj2(Frs q r I))as G.
exact(YfT2 input ctxt s0 k en t ev rec hp _ a D M Ren Fr EvU H Hi Pen Sen ltac:(lia)Ex).
Qed.

Import QX7 QbAr Qjt Qj4.
 
Theorem YfT7 input ctxt s0 k p z rr ev rec bs tx msg fence first frames cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start prologue p ->
YF p ev ->YH ev ->Yct p ev rec ->
(forall a,Yec p ev a ->scratchStart<=w2n a) ->
(forall a,Yec p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,Yec p ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Ywz p a) ->
YDd p bs tx msg fence first frames ->
(forall q r,List.In(q,r)frames ->YH q/\w2n ev+280<=w2n r+104) ->
(forall site f u args body ls rt r t,(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue p site u ->YN site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->
YDd u bs tx msg fence first frames ->YDd t bs tx msg fence first frames) ->
YgM p ev cut ->scratchStart<=w2n cut ->
evaluate(prologue,p)=(rr,z) ->Yaf rr ->YfT4 p ev rec bs tx msg fence first frames z.
Proof.
intros D start M Root Act Fr Pk0 Scr Out Move C0 Frs Mut Fresh Low Run Flow.
apply(YfT6 input ctxt s0 k p z rr ev rec bs tx msg fence first frames D M Root Act Fr Pk0 Scr Out Move C0 Frs Mut);[|exact Run|exact Flow].
intros site u args body ls rt At Here Enter.
pose proof(YP _ _(proj1 M)_ _ Root)as Cp.
pose proof(YP _ _ Cp _ _ At)as Cu.
pose proof(entry_body u _ args body ls rt Cu Enter)as Eb;rewrite(proj1(proj2 ProofBatch0082.Q48.writer_bodies))in Eb;subst body.
set(en:=set_locals ls(dec_clock u)).
assert(Child:child_run site u(Yh guestFn_emit_transfer_log)en).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ At Child)as To.
pose proof(Yn _ _ _ _ _ _ Root To)as Ren.
split.
- apply(YqJ _ _ _ _ _ Ren);change(YhL s0(strlit "vm_system_address")).
exact(Y08 _ guestAst _ s0 false ltac:(discriminate)D ProofBatch0082.QbAr.system_word).
- destruct Fresh as(l&data&Lt&Ld&Le&L88&L0&L8&L16).
assert(Kc:forall a,Yec p ev a ->memory u a=memory p a).
{ intros a Oa.
refine(YWB input ctxt s0 k p u site a 0 D Root(N.le_0_l _)_ At(ex_intro _ args Here)).
intros q w args' b' ls' rt' r' z' At' Here' Enter' E' F' _.
exact(Move a(or_introl Oa)q w args' b' ls' rt' At' Here' Enter' r' z' E' F'). }
destruct Pk0 as(tab&keys&nodes&ord&cap&size&stride&P136&_).
assert(O88:Yec p ev(ev+n2w 88)%w)by(left;exists tab;split;[exact P136|left;reflexivity]).
assert(Ol:forall i,List.In i[0;8;16] ->Yec p ev(l+n2w i)%w)by(intros i I;right;exists l;split;[exact L88|exists i;split;[exact I|reflexivity]]).
apply(YfFf input ctxt s0 k p en ev cut D(proj1 M)Root To Act Fr);[|exact Low].
exists l,data;split;[exact Lt|split;[exact Ld|split;[exact Le|]]].
unfold Yj in*;change(memory en)with(memory u).
rewrite(Kc _ O88),(Kc _(Ol 0 ltac:(cbn;auto))),(Kc _(Ol 8 ltac:(cbn;auto))),(Kc _(Ol 16 ltac:(cbn;auto))).
split;[exact L88|split;[exact L0|split;[exact L8|exact L16]]].
Qed.
End QbDS.

Module QbDT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Import Qap QcZ QX0 Qk4 Qnu QQt QFo QbZ Qgp Qda QbF QX3 QbK Qaw QaD.
Import Qa3 ProtectedGlobal QYn Q1G Qnc QTJ QTe.
Import QJA QKS Qyy Q3j QAw QaS QQ.
Import SourceSemantics Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY Q0P Qaw QTe QQk Q2W QaG QaK Qnu Qak QQ Qa6 Qap QZ.
Import QOF Q3G Q2a QbF QbK QbZ QYn QX3 Qda ProtectedGlobal Qa3 Qac.
Import QJA QKS Qyy.
Import Parameters.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Import QLz QnN QfG Qzn QpB Qqb QtC QbK Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK QpO.

Import QhR QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Import Qap QcZ QX0 Qk4 QQ Qnu QQt QFo QbZ Qgp Qda QbF QX3 QbK Qaw QaD.
Import Qa3 ProtectedGlobal QYn Q1G Qnc QTJ QTe.
Import QJA QKS Qyy QYO QAw.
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
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QcP QDY QnV QjH Q0s QMH QaG QcZ QhR QbZ QbF QbI Q2P QJA QKS Q3q QTe Qnu Q4a Qav QaS Qmy QYO Q3T QEk QAw Qyy QZ4 Qbz.

Import Q4l Q2e QYC QLE QTJ QDa Qy0 QLI QaO Qf0 Qad.

Import QsJ Q2f.
Open Scope N_scope.
Local Opaque evaluate.

 

Import QiP Q2f QsJ QDa QEk QKS Qyy Qy0.

 
Theorem YfT8 input ctxt s0 k s t kind msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_open)s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->Y8 t ->Ybh t ->
exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
forall a,Yec t child a ->
a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n rec+104<=w2n a/\w2n a<w2n child).
Proof.
intros D At Kind Msg Run Arena Empty.
assert(Code:code(set_clock k s0)=Yi)by(change(code s0=Yi);exact(evaluate_decls_functions _ _ _ D)).
assert(M:mapped s)by(split;[exact(YP _ _ Code _ _ At)|rewrite(YbD _ _ _ _ At);exact(YR _ _ _ D)]).
assert(Prev:Yqb s)by(apply(YeE input ctxt s0 k _ _ _ _ D At);cbn;auto).
destruct(YeE input ctxt s0 k _ _ _(strlit "ev")D At ltac:(cbn;auto))as(parent&Ev).
destruct(YfA4 s t parent kind msg ret M Ev Prev Kind Msg Run)
as(child&rec&tab&f& -> &_&Cur&Gap&Cells&Key&Ext&Pub&Fresh).
destruct(Yf9i s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run Empty)as(c&Eq&_& (l&data&tab' &L88&L0&L136&Ord)).
injection Eq as<-.
rewrite(Pub Empty)in L136;injection L136 as<-.
destruct(YcNG s t parent kind msg(ValWord child)M Ev Prev Kind Msg Run)
as(c&rec' &Eq&_&_&_&_& (l' &data' & (fp' &Below) &D32&L24&G88&G0&G8&G16)).
injection Eq as<-.
rewrite G88 in L88;injection L88 as<-;rewrite G0 in L0;injection L0 as<-.
pose proof Arena as(hp&fp&sp& (Hpg&Fp&Sp) & (Lo&HpHi&Low&_)).
change(FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord f))in Key;rewrite Fp in Key;injection Key as<-.
destruct(Fresh Low)as(keys&nodes&ord&Al&An&Order&Fields&Rb).
pose proof(proj1 Cells)as Room.
pose proof Order as(O1&O2&O3&O4&O5).
exists child,rec;split;[reflexivity|split;[exact Cur|]].
intros a[(t' &T' &Dl)|(l&L&i&I& ->)].
- rewrite(Pub Empty)in T';injection T' as<-.
destruct Dl as[->|[->|[(Hl&Hh)|(nodes' &cap&Cap&N40&N80&Hl&Hh)]]];[left;reflexivity|right;left;reflexivity| |].
+right;right;lia.
+rewrite(Fields 40 nodes ltac:(cbn;tauto))in N40;injection N40 as<-.
rewrite(Fields 80(n2w 4)ltac:(cbn;tauto))in N80;injection N80 as N80.
rewrite !N.mod_small in N80 by(change(dimword 64)with 18446744073709551616;lia);subst cap.
right;right;lia.
- rewrite G88 in L;injection L as<-;pose proof(w2n_lt child)as Wc.
right;right;rewrite Yq by(destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616 in*;lia).
destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.
End QbDT.

Module QbDU.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QR2 Q96 QxC Qvq Qap Qd9 QjH QdG QgI QdW QG Qam QJ Qao Qaf Qaa QY QaO QaU QN QT.

Open Scope N_scope.
Local Opaque evaluate.

Local Example dispatch_declaration:
FLOOKUP Yi(strlit "run_precompile")=
Some([(strlit "idx",One)],(Yg8,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem YfT9 input ctxt initial k en ev rec site s args body ls rt r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)prologue en ->
reached prologue en site s ->YN site(strlit "run_precompile")args ->
QJ.entry_call s(strlit "run_precompile")args body ls rt ->
Ypx s ev rec ->
YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
let a:=(rec+n2w 16)%w in
@modular_division_memory_frame HostMemory.HostMemory a ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->
holds(YiB a(panSem.Word(n2w 0)))(memory t).
Proof.
intros Decls Visit At Here Entry(Active&Cur&Tag)Record Floor Gap a Exp Run Flow.
assert(C0:code(set_clock k initial)=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ _ _ Decls). }
pose proof(Yn _ _ _ _ _ _ Visit At)as Site.
pose proof(YP _ _ C0 _ _ Site)as Cs.
pose proof Entry as(vs&Operands&Lookup&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cs dispatch_declaration Lookup)as ->.
assert(Addr:w2n a=w2n rec+16).
{ unfold a;apply YvQ.
destruct Record as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(Above:scratchStart<=w2n a)by(rewrite Addr;lia).
assert(Below:w2n a<w2n ev)by(rewrite Addr;lia).
change(memory t a=panSem.Word(n2w 0)).
rewrite(YfHv input ctxt initial k site s args ls rt ev a r t
Decls Site Here Entry Active Record Above(or_introl Below)Exp Run Flow).
exact Tag.
Qed.
End QbDU.

Module QpQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdW QbDU QbAT Qjt QbAQ QxC Qap Qd9 QwJ QdG QjH Qvq Qe8 Qah Qce QmZ Qdv Qax QJ Qaf Qaa QG Qao Qac QN QT Qjy QbAS Qj4 Qai Qde Qb7 QqR Qda QjU Qcy.


Open Scope N_scope.
Local Opaque evaluate.

Local Definition YfTA(xs:list(exp 64)):bool:=
match xs with Var Global x::[_]=>bool_decide(x=strlit "ev")|_=>false end.
Local Definition YfTB(p:prog 64):bool:=
match p with
|Call _ f xs|DecCall _ _ f xs _=>
bool_decide(f=strlit "log_append") &&negb(YfTA xs)
|_=>false end.
Local Definition YfTC:=
let fs:=call_closure 5000[] [strlit "frame_prologue"]in fun f=>memb f fs.

Local Example prologue_append_operands:
forallb(YaG YfTB YfTC)(functions guestAst)=true/\
excludes_site YfTB YfTC prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example prologue_preserves_ev:
keeps_key(strlit "ev")YmA prologue=true.
Proof. vm_compute;reflexivity. Qed.

Local Example append_quiet:YeH(strlit "log_append")=true.
Proof. vm_compute;reflexivity. Qed.

Local Strategy opaque[YfTC].
Local Lemma YfTD {F}(en s:state 64 F)site xs:
code en=Yi ->reached prologue en site s ->YN site(strlit "log_append")xs ->
exists value,xs=[Var Global(strlit "ev");value].
Proof.
intros Code Visit Called.
pose proof(YaT _ _(proj1 prologue_append_operands)_ _ _ _ Code
(proj2 prologue_append_operands)Visit)as Valid.
assert(Args:YfTA xs=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];
cbn[YfTB]in Valid;rewrite(proj2(bool_decide_spec(strlit "log_append"=strlit "log_append"))eq_refl)in Valid;
apply Bool.negb_false_iff;exact Valid. }
destruct xs as[|owner[|value[|extra xs]]];try discriminate Args.
all:destruct owner;cbn[YfTA]in Args;try discriminate Args.
all:destruct v;try discriminate Args.
apply bool_decide_spec in Args;subst;exists value;reflexivity.
Qed.

Definition YfTE {F}(en:state 64 F)ev a:Prop:=
forall site s xs,reached prologue en site s ->YN site(strlit "log_append")xs ->
YgM s ev a.

Theorem YfTF input ctxt initial k en ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start prologue en ->Ypx en ev rec ->
YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
let a:=(rec+n2w 16)%w in
Ywz en a ->YfTE en ev a ->
@modular_division_memory_frame HostMemory.HostMemory a ->
YcM5 en ev rec.
Proof.
intros D start Pro Initial Record Floor Gap a Transfer LogLayout Modexp.
assert(StartCode:code start=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D). }
pose proof(YP _ _ StartCode _ _ Pro)as Code.
assert(Above:scratchStart<=w2n a).
{ unfold a;rewrite YvQ;[lia|].
destruct Record as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
intros site f xs Mut Called s body ls rt outcome t At Entry Root Run Flow.
pose proof(YP _ _ Code _ _ At)as Cs.
pose proof(Yn _ _ _ _ _ _ Pro At)as All.
unfold YGb,YbMj in Mut;apply existsb_exists in Mut as(name&Seen&Same).
apply bool_decide_spec in Same;subst f;destruct Seen as[<-|[<-|[<-|[]]]].
- change(memory t a=panSem.Word(n2w 0)).
rewrite(Transfer site s xs body ls rt At Called Entry outcome t Run Flow).
exact(proj2(proj2 Root)).
- change(memory t a=panSem.Word(n2w 0)).
refine(eq_trans(YfDE input ctxt initial k prologue en site s xs body ls rt a
D Pro At Called Cs Entry Above _ outcome t Run Flow)(proj2(proj2 Root))).
intros p u actual bd als art Visit Append Cu Enter r last Eval Good.
destruct(YcF u last(strlit "log_append")actual bd als art r
Cu append_quiet Enter Eval Good)as(rv& ->).
destruct(YfTD en u p actual Code Visit Append)as(value& ->).
pose proof(proj2(Yak _ _(proj1 active_writer_table)prologue en p u
Code prologue_preserves_ev Visit))as Current.
rewrite(proj1 Initial)in Current.
exact(Ye07 u last _ bd als art ev a rv Cu Enter
(ex_intro _(Var Global(strlit "ev"))(ex_intro _ value(conj eq_refl Current)))
Record(LogLayout p u _ Visit Append)Eval).
- exact(YfT9 input ctxt initial k en ev rec site s xs body ls rt outcome t
D Pro At Called Entry Root Record Floor Gap Modexp Run Flow).
Qed.







Theorem YfTG input ctxt initial k lower x en r fin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
YgM en ev(rec+n2w 16)%w ->
lower<=clock x ->reached QG.entry_call start Ycg x ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
Ypx x ev rec ->YH ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->Yb68 r ->lower<=clock fin ->
(forall a,scratchStart<=w2n a ->Yd7(w2n a)(globals en) ->Ywz en a) ->
@modular_division_memory_frame HostMemory.HostMemory(rec+n2w 16)%w ->
Ypx fin ev rec.
Proof.
intros D start Earlier Saved Logs Low Origin Visit Frame Root Record Floor Gap Whole End Time Scopes Modexp.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
pose proof(YP _ _ Code _ _ Visit)as Ce.
destruct(Ye0H start x Code Origin)as(saved&Current&Scratch).
rewrite(proj1(proj2 Root))in Current;injection Current as<-.
set(a:=(rec+n2w 16)%w)in*.
assert(Tag:w2n a=w2n rec+16).
{ unfold a;apply YvQ.
destruct Record as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(Above:scratchStart<=w2n a)by lia.
assert(SameRoot:Ypx en ev rec)by(change(Ypx(Yl en)ev rec);rewrite Frame;exact Root).
assert(Transfer:forall cell,w2n a<=w2n cell ->Ywz en cell).
{ intros cell Later.
apply(Scopes cell ltac:(lia)).
change(Yd7(w2n cell)(globals(Yl en)));rewrite Frame.
destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Tags:YcM5 en ev rec).
{ exact(YfTF input ctxt initial k en ev rec D Visit SameRoot
Record Floor Gap(Transfer a(N.le_refl _))
(YfDJ input ctxt initial k en ev a
D Code Visit Record Logs Above(fun cell Later=>Transfer cell ltac:(lia)))Modexp). }
apply(YbMo fin ev rec),(YbMn en fin ev rec YT2 r Ce).
- exact(proj1(YbMo en ev rec)SameRoot).
- exact(YcM6 en ev rec Ce Tags).
- exact Whole.
- exact End.
Qed.
End QpQ.

Module Q1g.
Import Qao Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbAO QbAT Qjt Qj4 QdG QG Qaf QJ Qa2 QGR QaT QkT Qah Qaa Qm6 QQ QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import QbAr QbAR QX7 QaF QZ QcR Qvq QdW QpQ Qsx QjU Qe8 Qah.
Import lemmas.

Theorem YfTH input ctxt s0 k p q x args b ls rt ev floor addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
code start=Yi ->reached QG.entry_call start prologue p ->YF p ev ->
YH ev ->scratchStart<=w2n floor ->w2n ev<=w2n addr ->
(forall site caller actual,reached prologue p site caller ->YN site(strlit "emit_transfer_log")actual ->
YgM caller ev floor) ->
reached prologue p q x ->YN q(strlit "emit_transfer_log")args ->
entry_call x(strlit "emit_transfer_log")args b ls rt ->Yn6 addr x b ls.
Proof.
intros D start C Root Ev Fr Low Above Live At Here Enter.
pose proof(YP _ _ C _ _ Root)as Cp.
assert(Scratch:scratchStart<=w2n addr)by(destruct Fr as(L&_);lia).
refine(YfDE input ctxt s0 k prologue p q x args b ls rt addr D Root At Here(YP _ _ Cp _ _ At)Enter Scratch _).
intros site u xs bd als art Visit Called Cu Entry r t Run Flow.
destruct(YcF u t _ _ _ _ _ r Cu QpQ.append_quiet Entry Run Flow)as(value& ->).
destruct(YfCm p u site xs Cp Visit Called)as(pr&caller&actual&locs&sh&Before&_&Call&E&Inner).
set(en:=set_locals locs(dec_clock caller))in*.
pose proof(YbK _ _ _ _ _ _ _ _ _ Before Call E)as To.
assert(Fresh:YgM en ev floor)by exact(Live pr caller actual Before Call).
destruct(YfFe input ctxt s0 k en u site xs ev floor D C(Yn _ _ _ _ _ _ Root To)Fr Fresh Low Inner Called)
as(l&data&Old&Gap&Span&Field&Data&Count&Cap).
destruct(QpQ.YfTD p u site xs Cp Visit Called)as[expr ->].
pose proof(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)Visit))as Key.
destruct(Ydh u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry ProofBatch0082.QbAr.decl eq_refl eq_refl)as(w& -> &Read&Owner).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as<-.
destruct(Ydh u _ _ _ _ _ _ _ _ 1%nat _ _ Cu Entry ProofBatch0082.QbAr.decl eq_refl eq_refl)as(log&_&_&Log).
apply(YcMl(set_locals als(dec_clock u))t ev log l data(n2w 0)(n2w 4)value Cu Owner Log Field Data Count Cap ltac:(vm_compute;reflexivity)Run addr).
- intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(w2n_lt ev);lia);lia.
- rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst addr;lia.
Qed.
End Q1g.

Module Qp3.
Import Qac QbT QaU Qjt Qa2.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6b Q1g QX7 QwJ QdG QjU Qap QZ QG Qaf QJ Qao Qaa Qj4 QaF QN QT QQ Qbw.
Open Scope N_scope.

 
Theorem YfTI input ctxt s0 k p z outcome child floor a lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start prologue p ->
YF p child ->YH child ->YgM p child floor ->
scratchStart<=w2n floor ->w2n floor<w2n child ->w2n child<=w2n a ->
evaluate(prologue,p) = (outcome,z) ->Yaf outcome ->lower<=clock z ->
(forall site x args b ls rt r y,reached prologue p site x ->
YN site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yaf r ->lower<=clock y ->
forall w,w2n floor<w2n w ->memory y w=memory x w) ->
(forall site x args b ls rt r y,reached prologue p site x ->
YN site(strlit "run_precompile")args ->
QJ.entry_call x(strlit "run_precompile")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yaf r ->lower<=clock y ->
memory y a=memory x a) ->
memory z a=memory p a.
Proof.
intros D start Root Active Record Fresh Low Before High Run Flow Clock Move Precompile.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(AtEmitter:forall site x args,reached prologue p site x ->
YN site(strlit "emit_transfer_log")args ->YgM x child floor).
{ intros site x args At Call.
apply(Ytv p x child floor Record Fresh).
intros w Later.
refine(YWB input ctxt s0 k p x site w lower D Root _ _ At
(ex_intro _ args Call)).
- rewrite Run;exact Clock.
- intros. eapply Move;eassumption. }
apply(YfG6 p z a lower outcome(YP _ _ Code _ _ Root)Run Flow Clock).
intros site f args x b ls rt r y Writer Call At Entry Eval Good Time.
unfold YGb,YbMj in Writer.
cbn[existsb]in Writer.
repeat rewrite orb_true_iff in Writer.
destruct Writer as[W| [W| [W|W]]];try discriminate W;
apply bool_decide_spec in W;subst f.
- exact(Move site x args b ls rt r y At Call Entry Eval Good Time a ltac:(lia)).
- exact(YfTH input ctxt s0 k p site x args b ls rt child floor a D Code Root
Active Record Low High AtEmitter At Call Entry r y Eval Good).
- exact(Precompile site x args b ls rt r y At Call Entry Eval Good Time).
Qed.

Import finite_map.
Import QlL Qd3 QbF QcH QY QaG QaV Qat.

Lemma YfTJ child rec off:
YH child ->w2n rec+104<=w2n child -> (off=168 \/off=176) ->
YeC child rec(child+n2w off)%w/\ w2n child<=w2n(child+n2w off)%w.
Proof.
intros(_&Bound&_)Gap Off.
change scratchEnd with 2965299200 in Bound.
assert(Room:w2n child+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split; [split|rewrite Yq by lia;lia].
- intros i I Eq;apply(f_equal w2n)in Eq.
cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;
rewrite !Yq in Eq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
End Qp3.

Module Qxm.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qp3 Qgu Qmi Qap Qjt QjU QaG QZ QY QaU QbF QaF QQ QG Qaf QJ Qao Qa2 QdG Qac QbT QN QT Qaa QLE Quh QcZ.
Open Scope N_scope.

 
Theorem YfTK {F} (s t:state 64 F)parent kind msg fp sp ret:
mapped s ->YF s parent ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s) (strlit "frame_mem_ptr") =Some(ValWord fp) ->
FLOOKUP(globals s) (strlit "scratch_ptr") =Some(ValWord sp) ->
scratchStart<=w2n fp ->w2n fp<=w2n sp ->w2n sp<=scratchEnd ->
evaluate(Yh guestFn_frame_open,s) = (Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child/\ YF t child/\
FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ YH child/\
w2n rec+104<=w2n child/\ YgM t child(rec+n2w 103)%w.
Proof.
intros M Ev C K Msg Fp Sp Low Order High Run.
destruct(YcNF s t parent kind msg ret M Ev C K Msg Run)
as(child&rec&Result&Active&Cur&Gap&_&Logs&Bounds).
destruct(YcLZ s t fp sp ret(proj1 M)Fp Sp Low Order High Run)
as(other&Result' &Record&_).
rewrite Result in Result';injection Result' as<-.
exists child,rec;refine(conj Result(conj Active(conj Cur(conj Record(conj Gap _))))).
apply(Ye06 t child _ Logs).
intros l data List Base. specialize(Bounds l data List Base).
rewrite Yq by(pose proof(w2n_lt child);lia);lia.
Qed.

 
End Qxm.

Module QbDV.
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
Import Qaj Qam QaMR Qaa QbT QI2 Qeh Qgy Qa5B QdG Qac.
Local Opaque evaluate Yi guestAst.
Import Q1l QbAD Qab QbAF QbAG QbAH QlQ QGe QaU QbAB Qgy Qce Qah QlL Q48 Q5f QfN QsJ QiP QU8 QGK Qj4 QbAx QaS Qad Qae QG QaF Qap.
Import Parameters.

Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)Ymy)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem YfTL input ctxt s0 k s t ev rec ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->
Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yct s ev rec ->
(forall a,Yec s ev a ->scratchStart<=w2n a) ->
(forall a,Yec s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall en,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
forall a,Yec s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Ywz en a) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
Yct t ev rec/\(forall a,Yec t ev a ->Yec s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w/\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w/\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YS2 _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yn _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yy en=Yy s)by(unfold Yy;rewrite Mem,Glo;reflexivity).
destruct(YfIV s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen&Oen&_&_&_).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr/\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\
forall a,YeC ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yhs handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YQ _ _ _ _ B Men)).
assert(Em:Ybh st).
{ change(Ybh(Yl st));rewrite Hst;change(YhL z(strlit "evm_empty")).
refine(Ytf _ en z _ _ _ B);change(Ybh(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(YnI st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YKF st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Hb&Kb).
destruct(YJD _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,YeC ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YQ _ _ _ _ B Men)as Mz.
pose proof(YQ _ _ _ _ Run Ms)as Mt.
destruct(YfIW input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))
(fun a A=>Move en Site Entry a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R]))B Flow)as(Pz&Oz&K8&K232&K88).
assert(Hpz:exists hp,Yo z hp)
by(destruct Pz as(tab&keys&nodes&ord&cap&size&stride&_&R&_);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp&H&_);exists hp;exact H).
destruct Hpz as(hp&Hpz).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->YeC ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia
|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,Yec z ev a ->memory t a=memory z a)
by(intros a A;exact(Kt a(YfAl z ev rec hp a(YeK z ev rec Pz)Fr Hpz Rlow A))).
split;[|split;[|split;[|split]]].
- apply(Ynl z t ev rec Pz(YzT z t Mz Mt));[|exact Keep].
intros low(h&H&L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(Y5G z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
Qed.
End QbDV.

Module QbDW.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QbDQ QaiI QbM QQN Qj3 QoU Qac Qag QadS QBc QdX Qfv Qb3z QdB QbDC QeN QbDS QbP QoN QcA QoQ Qap QiU Qgp Qsk Qbi QU8.
Open Scope N_scope.

 




Import QfN QbDT Qxm QjU Qmi QsJ Q48 Qjt QaS QRN.
 
Theorem YfTM input ctxt s0 k s t ev rec tail root stack bs tx msgR fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y8 s ->child_arena s rec ->Yjf ev rec tail ->
nested_frames root stack((ev,rec)::tail) ->YDd s bs tx msgR fence first((ev,rec)::tail) ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists entry final out child childrec,
reached QG.entry_call start(Yh guestFn_frame_start)entry/\mapped entry/\Ybh entry/\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord childrec) /\
YH child/\w2n childrec+104<=w2n child/\scratchStart<=w2n childrec/\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yy t=Yy final/\
YDd entry bs tx msgR fence first((ev,rec)::tail) /\
(forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) /\
Yct entry child childrec/\
(forall a,Yec entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n childrec+104<=w2n a/\w2n a<w2n child)) /\
YgM entry child(childrec+n2w 103)%w/\
exists l,YCn entry child childrec l/\Yj entry child 88=panSem.Word l.
Proof.
intros D start Site Ev Ga Ar Geo N Cs Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(YeE input ctxt s0 k _ _ _(strlit "evm_empty")D Site(or_introl eq_refl))as(empty&Empty).
destruct(YfSV s t ev rec tail empty root stack bs tx msgR fence first(proj1 Ms)Ev Empty Ar Geo Ga N Cs Run)
as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S&Fp' &Low&High&G&Addr&Stor&Outer&_&Csite).
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S;injection S as<-.
destruct(YdF7 Ybn s site last msg _(proj1 Ms)Cm R Launch)
as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last).
pose proof(Yn _ _ _ _ _ _ Site LocalOpen)as Reach.
pose proof(Yn _ _ _ _ _ _ Site R)as Rsite.
pose proof(path_mapped _ _ _ _ Map Rsite)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaL en hp fp msg)by(unfold YaL;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbI hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YLF;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbI;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(YGi en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)Open)as CodeRoom.
assert(Em:Ybh en)by(exact(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D Reach(or_introl eq_refl))).
assert(Cont:Yqb en)by(exact(YeE input ctxt s0 k _ _ en(strlit "cur_cont")D Reach ltac:(cbn;auto))).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f&top&_&T&_&Cl);rewrite Sp in T;injection T as<-;destruct Geo as(_&Gap&_);lia. }
assert(SpRec:w2n sp<=w2n rec)by(destruct Ar as(f&top&_&T&Cl);rewrite Sp in T;injection T as<-;lia).
destruct(Y5c en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before(proj1 Geo)Open)as(child& -> &Fr&End&_).
assert(Bnd:forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n msg<=w2n r+104/\w2n child+280<=w2n r+104).
{ intros p r[E|I];[injection E as E1 E2;subst p r;split;[exact(proj1 Geo)|lia]|].
destruct(Ylv _ _ _ _ _ N p r I)as(Hr&Fp2);split;[exact Fp2|lia]. }
assert(Cen:YDd en bs tx msgR fence first((ev,rec)::tail)).
{ apply(YfT5 site en bs tx msgR fence first _ Data Msite Me);[|exact Csite].
rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Rsite);reflexivity. }
pose proof(YfIk en opened ev(n2w 1)msg hp fp msg _ _ _ _ bs tx msgR fence first _ Me Em P Ord(or_intror(N.le_refl _))Room
(Ybp en msg 120)CodeRoom(Ybp en msg 40)(Ybp en msg 48)Ee Cont K M Open Cen
(fun p r I=>conj(proj1(Bnd p r I))(proj1(proj2(Bnd p r I)))))as Copen.
pose proof(YQ _ _ _ _ Open Me)as Mo.
pose proof(YGM en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YTp en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybp en msg 120)CodeRoom Open Post)
as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(MGr:Yy ready=Yy opened)by(unfold Yy;rewrite(f_equal memory AF:memory ready=memory opened),(f_equal globals AF:globals ready=globals opened);reflexivity).
pose proof(YfT5 opened ready bs tx msgR fence first _ MGr Mo Mr(f_equal be AF)Copen)as Cready.
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
pose proof Cready as((owns&Rt&_) &_).
pose proof Rt as(h2&_&_&_&H2&_&Lim2&_).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
assert(CrB:forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n cr+104<=w2n r+104).
{ intros p r I;destruct(Bnd p r I)as(F1&_&F3);split;[exact F1|lia]. }
destruct(YfIl QG.entry_call start ready endcall cr rv bs tx msgR fence first h2 _
(Yn _ _ _ _ _ _ Site After)Mr CurR Scalars Resumed Bottom Room2 Cready H2 Lim2
CrB)
as(entry&final&out&Re&Men&Ge&Keep&Body&Fin&Centry).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
assert(EmO:Ybh opened)by(pose proof(Ytf _ _ _ _(strlit "evm_empty")Em Open)as(e&Ew);exists e;exact Ew).
destruct(YfAN input ctxt s0 k en opened(n2w 1)msg(ValWord child)D Reach K M Open Post EmO)as(c1&r1&R1&Cur1&_&Full1).
injection R1 as<-;rewrite Cur in Cur1;injection Cur1 as<-.
pose proof(Full1 ltac:(destruct Fr as(_&Rf&_);lia))as Po.
destruct(YfT8 input ctxt s0 k en opened(n2w 1)msg(ValWord child)D Reach K M Open Post EmO)as(c2&r2&R2&Cur2&Wo).
injection R2 as<-;rewrite Cur in Cur2;injection Cur2 as<-.
destruct(YfTK en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)
as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(Ko:forall a,Yec opened child a ->memory entry a=memory opened a).
{ intros a A;apply Above;destruct(Wo a A)as[->|[->|(Lo&_)]];[rewrite Yq by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia|rewrite Yq by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia|exact Lo]. }
exists entry,final,out,child,cr.
split;[exact Re|split;[exact Men|split;[|split;[|split;[|split;[exact Fr|split;[exact Gap|split;[exact Bottom|split;[exact Body|split;[|split;[exact Centry|split;[|split;[|split;[|split]]]]]]]]]]]]]].
- pose proof(Ytf _ _ _ _(strlit "evm_empty")Em Open)as(e&Ew);exists e;rewrite Gentry;exact Ew.
- rewrite Gentry;exact Act.
- rewrite Gentry;exact Cur.
- transitivity(Yy last);[unfold Yy;rewrite(f_equal memory Outer:memory t=memory last),(f_equal globals Outer:globals t=globals last);reflexivity|rewrite Last;exact Fin].
- intros p r I;exact(conj(proj1(Bnd p r I))(proj2(proj2(Bnd p r I)))).
- apply(Ynl opened entry child cr Po(YzT opened entry Mo Men));[intros low Lw;unfold YaJ in*;rewrite Gentry;exact Lw|exact Ko].
- intros a A;exact(Wo a(Y5G opened entry child cr a Po Ko A)).
- apply(Ytv opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YfAj en opened ev(n2w 1)msg(ValWord child)Me Em Ee Cont K M Open)as(c4&r4&l&R4&Cur4&L88&Pl).
injection R4 as<-;rewrite Cur in Cur4;injection Cur4 as<-.
assert(Fk:forall j,(j=8 \/j=88 \/j=232) ->memory entry(child+n2w j)%w=memory opened(child+n2w j)%w).
{ intros j J;apply Above;rewrite Yq by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;destruct J as[->|[->| ->]];change(dimword 64)with 18446744073709551616;lia);lia. }
exists l;split.
+intros base cap B8 B232;apply Pl;unfold Yj in*;[rewrite<-(Fk 8 ltac:(auto));exact B8|rewrite<-(Fk 232 ltac:(auto));exact B232].
+unfold Yj in*;rewrite(Fk 88 ltac:(auto));exact L88.
Qed.

Import QbDV Qj4 QdG QaU QN QT QJ Qah Qce QaF Qaa QQ Qab Qao QbBO Qsk.
 
Theorem YfTN input ctxt s0 k s t ev rec tail root stack bs tx msgR fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Y8 s ->child_arena s rec ->Yjf ev rec tail ->
nested_frames root stack((ev,rec)::tail) ->YDd s bs tx msgR fence first((ev,rec)::tail) ->
(forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
Yec entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->Ywz en a) ->
(forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) ->
(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue en site u ->YN site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yaf r ->
YDd u bs tx msgR fence first((ev,rec)::tail) ->YDd t' bs tx msgR fence first((ev,rec)::tail)) ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists(final:state 64 HostMemory.HostMemory)child cr,Yy t=Yy final/\mapped final/\be t=be final/\
FLOOKUP(globals final)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\w2n cr+104<=w2n child/\scratchStart<=w2n cr/\
Ycp final bs tx msgR fence first((child,cr)::(ev,rec)::tail) /\
(forall p r,List.In(p,r)((ev,rec)::tail) ->Yct final p r/\w2n child+280<=w2n r+104) /\Yct final child cr/\
(forall a,Yec final child a ->scratchStart<=w2n a) /\
exists l,YCn final child cr l/\Yj final child 88=panSem.Word l.
Proof.
intros D start Site Ev Ga Ar Geo N Cs MoveC MutC Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
destruct(YfTM input ctxt s0 k s t ev rec tail root stack bs tx msgR fence first D Site Ev Ga Ar Geo N Cs Run)
as(entry&final&out&child&cr&Re&Men&Emp&Ev' &Cur' &Fr&Gap&Bot&Body&Fin&Cen&Frs&Pkc&Wc&Frc& (l&Ple&L88e)).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n child)in Pf.
assert(Off:forall j,j<=232 ->w2n(child+n2w j)%w=w2n child+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(ScrE:forall a,Yec entry child a ->scratchStart<=w2n a)
by(intros a A;destruct(Wc a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(OutE:forall a,Yec entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/w2n a<w2n child \/w2n child+280<=w2n a)
by(intros a A;destruct(Wc a A)as[E|[E|(_&Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
assert(Pro:forall en z rr,reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
evaluate(prologue,en)=(rr,z) ->Yaf rr ->YDd en bs tx msgR fence first((ev,rec)::tail) ->
YDd z bs tx msgR fence first((ev,rec)::tail)).
{ intros en z rr R SF B F Cr.
assert(Mn:mapped en)by(change(mapped(Yl en));rewrite SF;exact Men).
assert(MG:Yy en=Yy entry)by(unfold Yy;rewrite(f_equal memory SF:memory en=memory entry),(f_equal globals SF:globals en=globals entry);reflexivity).
destruct(YfIX entry en child cr MG Men Mn Pkc)as(Pn&On).
assert(Act:YF en child)by(unfold YF;rewrite(f_equal globals SF:globals en=globals entry);exact Ev').
assert(Fn:YgM en child(cr+n2w 103)%w)
by(apply(Ytv entry en child _ Fr Frc);intros cell _;exact(f_equal(fun m=>m cell)(f_equal memory SF:memory en=memory entry))).
destruct(YfT7 input ctxt s0 k en z rr child cr bs tx msgR fence first _(cr+n2w 103)%w D M(Yn _ _ _ _ _ _ Re R)Act Fr Pn
(fun a A=>ScrE a(On a A))(fun a A=>OutE a(On a A))
(fun a A=>MoveC entry en child a Re R SF Ev' ltac:(destruct A as[O|Rr];[left;exact(On a O)|right;exact Rr]))
Cr Frs(fun site f u args body ls rt r t'=>MutC entry en child site f u args body ls rt r t' Re R SF Ev' Frs)
Fn ltac:(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia)B F)as(_&Cz).
exact Cz. }
pose proof(YfIm entry final child cr out bs tx msgR fence first _ Men Emp Ev' Cur' Fr Gap Bot Pro Cen Frs Body)as(Cf&Pf2).
destruct(YfTL input ctxt s0 k entry final child cr out D M Re Emp Ev' Cur' Fr Gap Bot Pkc ScrE OutE
(fun en R SF a A=>MoveC entry en child a Re R SF Ev' A)Body)as(Pcf&Ocf&K8&K232&K88).
pose proof(YQ _ _ _ _ Body Men)as Mf.
exists final,child,cr;split;[exact Fin|split;[exact Mf|split;[|split;[|split;[|split;[exact Fr|split;[exact Gap|split;[exact Bot|split;[|split;[|split;[exact Pcf|split]]]]]]]]]]].
- rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))).
rewrite(reached_byte_order _ _ _ _ Re),(reached_byte_order _ _ _ _ Site);reflexivity.
- rewrite<-Ev';exact(Yap _ _(proj1 active_writer_table)(Yh guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity)_ _ Body).
- rewrite<-Cur';exact(Yap _ _(proj2 active_writer_table)(Yh guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity)_ _ Body).
- exact(YfIf final bs tx msgR fence first _ child cr Cf(fun a A=>ScrE a(Ocf a A))).
- intros p r I;exact(conj(Pf2 p r I)(proj2(Frs p r I))).
- intros a A;exact(ScrE a(Ocf a A)).
- exists l;split;[intros base cap B8 B232;apply Ple;unfold Yj in*;[rewrite<-K8;exact B8|rewrite<-K232;exact B232]|unfold Yj in*;rewrite K88;exact L88e].
Qed.
End QbDW.

Module QbDX.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QbDQ QaiI QbM QQN Qj3 QoU Qac Qag QadS QBc QdX Qfv Qb3z QdB QbDC QeN QbDS QbP QoN QcA QoQ Qap QiU Qgp Qsk Qbi QU8.
Open Scope N_scope.
Import QbDT Qxm QjU Qmi QsJ Q48 Qjt QaS QbDV Qj4 QdG QaU QN QT QJ Qah Qce QaF Qaa Qab Qao QbBO Qsk QqG QbDW QBp Qkl QeN QfN QRN QQ Qk4.

 



Import Qb4 Qbm Qps QaJ Qiu QaX Qjo QaD Qf5.
Local Lemma launch_body op:(op=244 \/op=250) ->
exists f,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\Yh(Yaz op)=Yh f.
Proof. intros[->| ->];[exists guestFn_op_delegatecall|exists guestFn_op_staticcall];auto. Qed.

 



Import Qba QbY.
 
Lemma YfTO {F}(t:state 64 F)a b tl0 bs tx msg fence first:
Ycp t bs tx msg fence first((a,b)::tl0) ->YaK t a b tl0 ->
forall ev r tl,YaK t ev r tl ->Ycp t bs tx msg fence first((ev,r)::tl).
Proof.
intros C(Ea&Eb&Ca)ev r tl(E&R&Ch).
rewrite Ea in E;injection E as<-;rewrite Eb in R;injection R as<-.
pose proof(Yls t a b _ Ca _ Ch)as Eq;injection Eq as<-;exact C.
Qed.
End QbDX.

Module QbDY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qak QpO QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE Qex Qbc Qgv Qll Qah Qa3 QeX QD1 QaP Qa1 QaK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Qc7 QaZ Q9H Qog Ql6 Qak QD1 Qaw Qc0 Quy QZ Q8f Qfu Qae Qad QcK QakE QyU QmG Qbp.
Import alignment.
Import QakI Qn5 Qfv QgL QaI Qd4 Qlc Qcg Qbn.

Import QRK QakV Q7n QcX Qmd QakX QakY QJ QaD Qdt QTp QRh Qd8 QbM QTG QakF QakW Q8f QRG Qd5 Qex QaO Qas Qhz.
Theorem YfTP {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yyd s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(YoF,s)=(None,t) ->
(forall i,(i=168 \/i=176) ->Yj t ev i=Yj s ev i) /\
(exists hp old fresh warm,YV5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm/\
forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
Proof.
intros M Fr(Stack&Ix)Valid Run;pose proof Stack as(Ev&Cur& (empty&Empty) &Pl).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,(i=168 \/i=176) ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i[->| ->];apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(Away:forall i,(i=168 \/i=176) ->forall j,List.In j[144;152;216] ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros i[->| ->]j[<-|[<-|[<-|[]]]]E;apply WORD_EQ_ADD_LCANCEL in E;discriminate. }
assert(Sep:forall a,w2n a+8<=scratchStart ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply Yp5;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|lia]. }
destruct(Ydgo s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMq s t ev empty(proj1 M)Len Ev Empty Run)as(Gl&Keep);split;[intros i I;apply Keep;exact(Away i I)|].
destruct(YAI s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L).
exists hp,old,fresh,warm;split;[exact L|].
intros a A;apply Keep,Sep;pose proof(proj1 L)as(_&_&Hi&_);change(w2n hp<=scratchStart)in Hi.
pose proof(Ys0 s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 L)a A);lia.
- destruct(Yj s ev 216)as[cap]eqn:Capacity.
pose proof(YSg s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+destruct(YAI s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Hi&_).
destruct(Ydg5 s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys&Span&_&_&_&Keep).
split.
*intros i I;apply Keep;[right;rewrite(Off i I);change(w2n Yz)with scratchStart in Span;lia|exact(Away i I)].
*exists hp,old,fresh,warm;split;[exact L|].
intros a A;pose proof(Ys0 s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 L)a A)as B.
apply Keep;[left;exact B|apply Sep;change(w2n hp<=scratchStart)in Hi;lia].
+destruct(Ydgw _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp&old&fresh&warm&dst&cap' &Layout&Dst&Cap' &Bound&Disj).
rewrite Capacity in Cap';injection Cap' as<-;pose proof(proj1 Layout)as(_&_&Hi&_);change(w2n hp<=scratchStart)in Hi.
destruct(YaN YI YoF s)as(k&W).
destruct(Ydfy s t ev dst cap len k(proj1 M)Ev Len Cap(YSg s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);lia)Run W)as(_&Keys&_&Keep).
split;[intros i I;apply Keep;[right;rewrite(Off i I);lia|apply(Away i I);cbn;auto]|].
exists hp,old,fresh,warm;split;[exact Layout|].
intros a A;apply Keep.
*specialize(Disj a A);unfold Yny in Disj;lia.
*apply(Sep a);[pose proof(Ys0 s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm(proj1 Layout)a A);lia|cbn;auto].
Qed.
End QbDY.

Module QbDZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qak QpO QY QaG Qay Qap QaF Qam Qa0 QQ Qat QaE Qex Qbc Qgv Qll Qah Qa3 QeX QD1 QaP Qa1 QaK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Qc7 QaZ Q9H Qog Ql6 Qak QD1 Qaw Qc0 Quy QZ Q8f Qfu Qae Qad QcK QakE QyU QmG Qbp.
Import alignment.
Import QakI Qn5 Qfv QgL QaI Qd4 Qlc Qcg Qbn.

Import QRK QakV Q7n QcX Qmd QakX QakY QJ QaD Qdt QTp QRh Qd8 QbM QTG QakF QakW Q8f QRG Qd5 Qex QaO Qas Qhz QbDY.
 
Theorem YfTQ {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yyd s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(YoF,s)=(None,t) ->
forall a,scratchStart<=w2n a ->(forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w) ->memory t a=memory s a.
Proof.
intros M Fr(Stack&Ix)Valid Run;pose proof Stack as(Ev&Cur& (empty&Empty) &Pl).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydgo s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
intros a Sa Away.
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMq s t ev empty(proj1 M)Len Ev Empty Run)as(Gl&Keep);exact(Keep a Away).
- destruct(Yj s ev 216)as[cap]eqn:Capacity.
pose proof(YSg s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+destruct(YAI s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Hi&_).
destruct(Ydg5 s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys&Span&_&_&_&Keep).
apply Keep;[right;change(w2n Yz)with scratchStart in Span;lia|exact Away].
+destruct(Ydgw _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp&old&fresh&warm&dst&cap' &Layout&Dst&Cap' &Bound&Disj).
rewrite Capacity in Cap';injection Cap' as<-;pose proof(proj1 Layout)as(_&_&Hi&_);change(w2n hp<=scratchStart)in Hi.
destruct(YaN YI YoF s)as(k&W).
destruct(Ydfy s t ev dst cap len k(proj1 M)Ev Len Cap(YSg s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);lia)Run W)as(_&Keys&_&Keep).
apply Keep;[right;lia|apply Away;cbn;auto].
Qed.

Import QakF QakE.
Import alignment.
 
Theorem YfTR {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
Yyd s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(YoF,s)=(None,t) ->
exists hs stop,Yo s hs/\Yo t stop/\aligned 3 stop/\w2n hs<=w2n stop<=w2n Yz/\
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts").
Proof.
intros M Fr(Stack&Ix)Valid Run;pose proof Stack as(Ev&Cur& (empty&Empty) &Pl).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydgo s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(YAI s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Hi&_).
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMq s t ev empty(proj1 M)Len Ev Empty Run)as(Gl&_).
exists hp,hp;split;[exact Ptr|split;[unfold Yo;rewrite Gl;exact Ptr|split;[exact Al|split;[lia|rewrite Gl;split;reflexivity]]]].
- destruct(Yj s ev 216)as[cap]eqn:Capacity.
pose proof(YSg s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+destruct(Ydg5 s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys&Span&_).
exists hp,(Y9w hp len);split;[exact Ptr|split;[unfold Yo;rewrite Keys,FLOOKUP_UPDATE;reflexivity|split]].
*unfold Y9w,Yab;apply aligned_align.
*split;[lia|split;[now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE]].
+destruct(Ydgw _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp2&old2&fresh2&warm2&dst&cap' &Layout&Dst&Cap' &Bound&Disj).
rewrite Capacity in Cap';injection Cap' as<-;pose proof(proj1 Layout)as(Ptr2&_&Hi2&_).
unfold Yo in Ptr,Ptr2;rewrite Ptr in Ptr2;injection Ptr2 as<-.
destruct(YaN YI YoF s)as(k&W).
destruct(Ydfy s t ev dst cap len k(proj1 M)Ev Len Cap(YSg s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);change(w2n hp<=scratchStart)in Hi;lia)Run W)as(_&Keys&_).
exists hp,hp;split;[exact Ptr|split;[unfold Yo;rewrite Keys;exact Ptr|split;[exact Al|split;[lia|split;apply Keys]]]].
Qed.
End QbDZ.

Module QwB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QY QZ Qap QaF QQ QT QN QJ QU Qab Qbz QaO Qad Qa0 Qa1 Qay QcX Qdv Qah Qpt Qm0 QvX Qrj Qxx QyU QBj QayX QaMf QLD QS2 Q87 QTG QlW QrI Qrw Qd4 Qeo Qcg QbF Qd8 QWN QWx Qat QaE Qas Qcp Qkk QpO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 

Definition parent_fields {F}(s t:state 64 F)ev:=forall i,List.In i Yz3 ->Yj t ev i=Yj s ev i.
Definition YfTS {F}(s t:state 64 F)ev:=forall a,hcell ev a ->memory t a=memory s a.

Lemma frame_offset ev i:YH ev ->i<=280 ->w2n(ev+n2w i)%w=w2n ev+i.
Proof. intros(_&Roof&_)I;change(w2n ev+280<=2965299200)in Roof;apply Yq;change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma YfTT ev i j:YH ev ->i<=280 ->j<=280 ->i<>j ->(ev+n2w i)%w<>(ev+n2w j)%w.
Proof. intros Fr I J D E;apply(f_equal w2n)in E;rewrite(frame_offset ev i Fr I),(frame_offset ev j Fr J)in E;lia. Qed.
Lemma YfTU i:List.In i Yz3 ->i<=280.
Proof. unfold Yz3;cbn;lia. Qed.
Lemma YfTV ev a:hcell ev a ->exists i,a=(ev+n2w i)%w/\List.In i Yz3.
Proof.
unfold Yz3;intros[[->|[->|[->|[-> | ->]]]]| ->];
[exists 8|exists 24|exists 32|exists 40|exists 232|exists 16];split;try reflexivity;cbn;tauto.
Qed.
Lemma YfTW {F}(s t:state 64 F)ev:parent_fields s t ev ->YfTS s t ev.
Proof. intros P a Ha;destruct(YfTV ev a Ha)as(i& -> &I);exact(P i I). Qed.
Lemma YfTX {F}(s u t:state 64 F)ev:parent_fields s u ev ->parent_fields u t ev ->parent_fields s t ev.
Proof. intros A B i I;rewrite(B i I);exact(A i I). Qed.
Lemma YfTY {F}(s u t:state 64 F)ev:YfTS s u ev ->YfTS u t ev ->YfTS s t ev.
Proof. intros A B a Ha;rewrite(B a Ha);exact(A a Ha). Qed.

 
Lemma YfTZ {F}(s t:state 64 F)child hp account storage parent:
mapped s ->Ya s(strlit "child")child ->w2n hp<=w2n child ->YH child ->YH parent ->w2n child<=w2n parent ->
Yx account=Yaa(memory s)child 168 ->Yx storage=Yaa(memory s)child 176 ->
Yau account=20 ->Yau storage=52 ->YaP s hp account ->YaP s hp storage ->
Yav(YZ storage)account ->evaluate(YhR,s)=(None,t) ->parent_fields s t parent.
Proof.
intros M Ch Floor(_&RoofC&_)Fp Above Ac St A20 S52 AR SR Away E i I.
change(w2n child+280<=2965299200)in RoofC.
destruct(YaN YI YhR s)as(k&W).
destruct(YeYl s t child hp account storage k M Ch Floor ltac:(change(dimword 64)with 18446744073709551616;lia)Ac St A20 S52 AR SR Away E W)as(_&_&_&Write).
pose proof(YfTU i I)as Small.
unfold Yj;apply Write;intros[In|In];[apply(YeYm s hp account AR)in In|apply(YeYm s hp storage SR)in In];
rewrite(frame_offset parent i Fp Small)in In;lia.
Qed.

 
Lemma YfTa {F}(s t:state 64 F)parent r:
code s=Yi ->YF s parent ->YH parent ->evaluate(YnE,s)=(r,t) ->parent_fields s t parent.
Proof.
intros C Ev Fr Run i I;unfold Yj;apply(YLr s t parent r C Ev Run).
pose proof(YfTU i I)as Small;unfold Yz3 in I.
intros j J;unfold accounting_slots in J;apply YfTT;[exact Fr|exact Small|cbn in J;lia|cbn in I,J;lia].
Qed.

 



 
Lemma YfTb {F}(s t:state 64 F)(parent prev rd cp hp ew:word 64):
mapped s ->YF s parent ->YH parent ->
Yj s parent 144=panSem.Word rd ->Yj s parent 216=panSem.Word cp ->w2n rd+w2n cp<=w2n prev ->
Yo s hp ->w2n hp<=scratchStart ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(YoF,s)=(None,t) ->YfTS s t parent.
Proof.
intros M Ev Fr R144 R216 Old Hp Hpl Low Gap Emp E a Ha.
destruct(Ydgo s t M E)as(nv&N&Bound).
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
change(extra.OPT_MMAP(eval s)[YkV 120;YkV 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(YkV 120))as[v|]in Args;try discriminate Args.
rewrite N in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
change(memory z a=memory s a).
assert(Fit:w2n nv+40<dimword 64)by(change(w2n nv<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Run with evaluate(_,?en)=_=>
exact(Ydim en z parent prev nv rd cp hp ew rv(proj1 M)Ev eq_refl Fit R144 R216 Old Hp Hpl Low Emp Fr Gap Run a Ha)end.
Qed.

Import QTp QakF QRK Qae.
Lemma YfTc ev a:hcell ev a ->exists i,a=(ev+n2w i)%w/\List.In i[8;16;24;32;40;232].
Proof. intros[[->|[->|[->|[-> | ->]]]]| ->];[exists 8|exists 24|exists 32|exists 40|exists 232|exists 16];split;try reflexivity;cbn;tauto. Qed.
 
Lemma YfTd {F}(s t:state 64 F)(parent prev rd cp hp ew:word 64):
mapped s ->YF s parent ->YH parent ->
Yj s parent 144=panSem.Word rd ->Yj s parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
Yo s hp ->w2n hp<=scratchStart ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(YoF,s)=(None,t) ->YfTS s t parent.
Proof.
intros M Ev Fr R144 R216[Z|Old]Hp Hpl Low Gap Emp E;[|exact(YfTb s t parent prev rd cp hp ew M Ev Fr R144 R216 Old Hp Hpl Low Gap Emp E)].
subst cp;intros a Ha;destruct(YfTc parent a Ha)as(i& -> &I).
assert(Small:i<=280)by(cbn in I;lia).
assert(Away:forall j,List.In j[144;152;216] ->(parent+n2w i)%w<>(parent+n2w j)%w).
{ intros j J;apply YfTT;[exact Fr|exact Small|cbn in J;lia|cbn in I,J;lia]. }
destruct(Ydgo s t M E)as(nv&N&Bound).
destruct(decide(nv=n2w 0))as[->|NZ].
- destruct(YcMq s t parent ew(proj1 M)N Ev Emp E)as(_&Keep);exact(Keep _ Away).
- pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
pose proof(YSg s parent 216(n2w 0)M Fr Ev ltac:(cbn;auto)R216)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n nv).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n nv)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n nv),Z;reflexivity|lia]. }
assert(Fit:w2n nv+32<dimword 64)by(change(w2n nv<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydg5 s t parent hp nv(n2w 0)(proj1 M)Ev Hp ltac:(change(w2n Yz)with scratchStart;lia)
ltac:(change(w2n Yz)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)N Cap Pos Fit E)
as(_&Span&_&_&_&Keep).
apply Keep;[right;rewrite(frame_offset parent i Fr Small);change(w2n Yz)with scratchStart in Span;lia|exact Away].
Qed.

Definition YqZ {F}(s:state 64 F)(parent prev:word 64):=Yj s parent 216=panSem.Word(n2w 0) \/
exists rd cp,Yj s parent 144=panSem.Word rd/\Yj s parent 216=panSem.Word cp/\w2n rd+w2n cp<=w2n prev.
Lemma YfTe {F}(s t:state 64 F)(parent prev:word 64):parent_fields s t parent ->YqZ s parent prev ->YqZ t parent prev.
Proof.
intros P[Z|(rd&cp&A&B&C)];[left;rewrite(P 216 ltac:(cbn;tauto));exact Z|].
right;exists rd,cp;rewrite(P 144 ltac:(cbn;tauto)),(P 216 ltac:(cbn;tauto));auto.
Qed.


Lemma YfTf {F}(s t:state 64 F)(parent prev hp ew:word 64):
mapped s ->YF s parent ->YH parent ->YqZ s parent prev ->
Yo s hp ->w2n hp<=scratchStart ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(YoF,s)=(None,t) ->YfTS s t parent.
Proof.
intros M Ev Fr[R216|(rd&cp&R144&R216&Old)]Hp Hpl Low Gap Emp E;
[|exact(YfTb s t parent prev rd cp hp ew M Ev Fr R144 R216 Old Hp Hpl Low Gap Emp E)].
intros a Ha;destruct(YfTc parent a Ha)as(i& -> &I).
assert(Small:i<=280)by(cbn in I;lia).
assert(Away:forall j,List.In j[144;152;216] ->(parent+n2w i)%w<>(parent+n2w j)%w).
{ intros j J;apply YfTT;[exact Fr|exact Small|cbn in J;lia|cbn in I,J;lia]. }
destruct(Ydgo s t M E)as(nv&N&Bound).
destruct(decide(nv=n2w 0))as[->|NZ].
- destruct(YcMq s t parent ew(proj1 M)N Ev Emp E)as(_&Keep);exact(Keep _ Away).
- pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
pose proof(YSg s parent 216(n2w 0)M Fr Ev ltac:(cbn;auto)R216)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n nv).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n nv)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n nv),Z;reflexivity|lia]. }
assert(Fit:w2n nv+32<dimword 64)by(change(w2n nv<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydg5 s t parent hp nv(n2w 0)(proj1 M)Ev Hp ltac:(change(w2n Yz)with scratchStart;lia)
ltac:(change(w2n Yz)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)N Cap Pos Fit E)
as(_&Span&_&_&_&Keep).
apply Keep;[right;rewrite(frame_offset parent i Fr Small);change(w2n Yz)with scratchStart in Span;lia|exact Away].
Qed.

 
Definition pre_names:=Eval vm_compute in call_closure 5000[]
(map strlit["rollback_child_access";"incorporate_child_on_error";"credit_state_gas_refund";"set_retdata";"incorporate_child_on_success";"address_to_u256"]).
Definition YfTg f:=existsb(fun g=>bool_decide(g=f))pre_names.
Definition YfTh:=Eval vm_compute in call_closure 5000[]
(map strlit["rollback_child_access";"incorporate_child_on_error";"credit_state_gas_refund"]).
Definition YfTi f:=existsb(fun g=>bool_decide(g=f))YfTh.
Definition YfTj:=map strlit["frame_mem_ptr";"scratch_ptr";"ev";"cur_cont";"evm_empty"].
Definition YTd {F}(s t:state 64 F):=forall k,List.In k YfTj ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Lemma YfTk:forallb(fun k=>forallb(entry_ok k YfTg)(functions guestAst))YfTj=true/\
forallb(entry_ok(strlit "heap_ptr")YfTi)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfTl:
forallb(fun p=>forallb(fun k=>keeps_key k YfTg p)YfTj)
[YhR;YnE;YoF;Ydd]=true/\
keeps_key(strlit "heap_ptr")YfTi YhR=true/\keeps_key(strlit "heap_ptr")YfTi YnE=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma pre_keys {F} p(s t:state 64 F)r:code s=Yi ->List.In p[YhR;YnE;YoF;Ydd] ->
evaluate(p,s)=(r,t) ->YTd s t.
Proof.
intros C P E k I;refine(Yap k YfTg _(p,s)C _ r t E).
- exact(proj1(forallb_forall _ _)(proj1 YfTk)k I).
- exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)(proj1 YfTl)p P)k I).
Qed.
Lemma YfTm {F} p(s t:state 64 F)r:code s=Yi ->(p=YhR \/p=YnE) ->
evaluate(p,s)=(r,t) ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros C P E;refine(Yap _ YfTi(proj2 YfTk)(p,s)C _ r t E).
destruct P as[->| ->];[exact(proj1(proj2 YfTl))|exact(proj2(proj2 YfTl))].
Qed.
Lemma YfTn {F}(s u t:state 64 F):YTd s u ->YTd u t ->YTd s t.
Proof. intros A B k I;rewrite(B k I);exact(A k I). Qed.
Lemma YHP {F}(s t:state 64 F)ev:YTd s t ->YF s ev ->YF t ev.
Proof. intros K E;unfold YF;rewrite(K(strlit "ev")ltac:(cbn;tauto));exact E. Qed.
Lemma YfTo {F}(s t:state 64 F)ew:YTd s t ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->
FLOOKUP(globals t)(strlit "evm_empty")=Some(ValWord ew).
Proof. intros K E;rewrite(K(strlit "evm_empty")ltac:(cbn;tauto));exact E. Qed.

 


Theorem YfTp {F}(ds a c x:state 64 F)(parent prev rd cp hp ew:word 64):
mapped ds ->YF ds parent ->YH parent ->
Yj ds parent 144=panSem.Word rd ->Yj ds parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
Yo ds hp ->w2n hp<=scratchStart ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(YhR,ds)=(None,a) ->parent_fields ds a parent ->
evaluate(YnE,a)=(None,c) ->evaluate(YoF,c)=(None,x) ->
YfTS ds x parent/\YTd ds x.
Proof.
intros M Ev Fr R144 R216 Old Hp Hpl Low Gap Emp Roll Pa Acc Ret.
pose proof(YQ _ _ _ _ Roll M)as Ma;pose proof(YQ _ _ _ _ Acc Ma)as Mc.
pose proof(pre_keys YhR _ _ _(proj1 M)ltac:(cbn;tauto)Roll)as Ka.
pose proof(pre_keys YnE _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(pre_keys YoF _ _ _(proj1 Mc)ltac:(cbn;tauto)Ret)as Kx.
pose proof(YfTa a c parent None(proj1 Ma)(YHP _ _ _ Ka Ev)Fr Acc)as Pc.
pose proof(YfTX _ _ _ _ Pa Pc)as Pac.
assert(Hc:Yo c hp).
{ unfold Yo;rewrite(YfTm YnE _ _ _(proj1 Ma)(or_intror eq_refl)Acc),(YfTm YhR _ _ _(proj1 M)(or_introl eq_refl)Roll);exact Hp. }
assert(Ec:YF c parent)by exact(YHP _ _ _(YfTn _ _ _ Ka Kc)Ev).
pose proof(YfTd c x parent prev rd cp hp ew Mc Ec Fr
ltac:(rewrite(Pac 144 ltac:(cbn;tauto));exact R144)ltac:(rewrite(Pac 216 ltac:(cbn;tauto));exact R216)
Old Hc Hpl Low Gap(YfTo _ _ _(YfTn _ _ _ Ka Kc)Emp)Ret)as Px.
split;[exact(YfTY _ _ _ _(YfTW _ _ _ Pac)Px)|exact(YfTn _ _ _(YfTn _ _ _ Ka Kc)Kx)].
Qed.

 


Theorem YfTq {F}(ds a x:state 64 F)(parent prev rd cp hp ew:word 64):
mapped ds ->YF ds parent ->YH parent ->
Yj ds parent 144=panSem.Word rd ->Yj ds parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(Ydd,ds)=(None,a) ->parent_fields ds a parent ->Yo a hp ->w2n hp<=scratchStart ->
evaluate(YoF,a)=(None,x) ->
YfTS ds x parent/\YTd ds x.
Proof.
intros M Ev Fr R144 R216 Old Low Gap Emp Merge Pa Hp Hpl Ret.
pose proof(YQ _ _ _ _ Merge M)as Ma.
pose proof(pre_keys Ydd _ _ _(proj1 M)ltac:(cbn;tauto)Merge)as Ka.
pose proof(pre_keys YoF _ _ _(proj1 Ma)ltac:(cbn;tauto)Ret)as Kx.
pose proof(YfTd a x parent prev rd cp hp ew Ma(YHP _ _ _ Ka Ev)Fr
ltac:(rewrite(Pa 144 ltac:(cbn;tauto));exact R144)ltac:(rewrite(Pa 216 ltac:(cbn;tauto));exact R216)
Old Hp Hpl Low Gap(YfTo _ _ _ Ka Emp)Ret)as Px.
split;[exact(YfTY _ _ _ _(YfTW _ _ _ Pa)Px)|exact(YfTn _ _ _ Ka Kx)].
Qed.

 
Lemma YfTr {F}(s t:state 64 F)ev:YfTS s t ev ->YTd s t ->Ygq s ev ->Ygq t ev.
Proof.
intros W K(base&sp&cap&fp&top&C8&C16&C232&Rest).
assert(Fp:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr"))by(apply K;cbn;tauto).
assert(Sp:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr"))by(apply K;cbn;tauto).
exists base,sp,cap,fp,top;unfold Yj in*;rewrite !W by(unfold hcell,YdJa;tauto);rewrite Fp,Sp;auto.
Qed.
Corollary YfTs {F}(ds x:state 64 F)parent:
Ygq ds parent ->YfTS ds x parent ->YTd ds x ->Ygq x parent/\YdAH x parent.
Proof. intros P W K;pose proof(YfTr ds x parent W K P)as Px;exact(conj Px(YdAP x parent Px)). Qed.
Lemma YfTt {F}(ds x:state 64 F)parent rec:
Ya3 ds parent rec ->YfTS ds x parent ->YTd ds x ->Ya3 x parent rec.
Proof.
intros(Ev&Cur& (w&Emp) &P)W K;split;[exact(YHP _ _ _ K Ev)|split;[|split;[exists w;exact(YfTo _ _ _ K Emp)|exact(YfTr _ _ _ W K P)]]].
rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur.
Qed.

 
Lemma YfTu ev i:YmJ i ->hcell ev(ev+n2w i)%w.
Proof. intros[->|[->| ->]];unfold hcell,YdJa;tauto. Qed.









Theorem YfTv {F}(ds a c x:state 64 F)(parent prev hp ew:word 64):
mapped ds ->YF ds parent ->YH parent ->
YqZ ds parent prev ->
Yo ds hp ->w2n hp<=scratchStart ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(YhR,ds)=(None,a) ->parent_fields ds a parent ->
evaluate(YnE,a)=(None,c) ->evaluate(YoF,c)=(None,x) ->
YfTS ds x parent/\YTd ds x.
Proof.
intros M Ev Fr Room Hp Hpl Low Gap Emp Roll Pa Acc Ret.
pose proof(YQ _ _ _ _ Roll M)as Ma;pose proof(YQ _ _ _ _ Acc Ma)as Mc.
pose proof(pre_keys YhR _ _ _(proj1 M)ltac:(cbn;tauto)Roll)as Ka.
pose proof(pre_keys YnE _ _ _(proj1 Ma)ltac:(cbn;tauto)Acc)as Kc.
pose proof(pre_keys YoF _ _ _(proj1 Mc)ltac:(cbn;tauto)Ret)as Kx.
pose proof(YfTa a c parent None(proj1 Ma)(YHP _ _ _ Ka Ev)Fr Acc)as Pc.
pose proof(YfTX _ _ _ _ Pa Pc)as Pac.
assert(Hc:Yo c hp).
{ unfold Yo;rewrite(YfTm YnE _ _ _(proj1 Ma)(or_intror eq_refl)Acc),(YfTm YhR _ _ _(proj1 M)(or_introl eq_refl)Roll);exact Hp. }
assert(Ec:YF c parent)by exact(YHP _ _ _(YfTn _ _ _ Ka Kc)Ev).
pose proof(YfTf c x parent prev hp ew Mc Ec Fr(YfTe _ _ _ _ Pac Room)Hc Hpl Low Gap(YfTo _ _ _(YfTn _ _ _ Ka Kc)Emp)Ret)as Px.
split;[exact(YfTY _ _ _ _(YfTW _ _ _ Pac)Px)|exact(YfTn _ _ _(YfTn _ _ _ Ka Kc)Kx)].
Qed.

Theorem YfTw {F}(ds a x:state 64 F)(parent prev hp ew:word 64):
mapped ds ->YF ds parent ->YH parent ->
YqZ ds parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew) ->
evaluate(Ydd,ds)=(None,a) ->parent_fields ds a parent ->Yo a hp ->w2n hp<=scratchStart ->
evaluate(YoF,a)=(None,x) ->
YfTS ds x parent/\YTd ds x.
Proof.
intros M Ev Fr Room Low Gap Emp Merge Pa Hp Hpl Ret.
pose proof(YQ _ _ _ _ Merge M)as Ma.
pose proof(pre_keys Ydd _ _ _(proj1 M)ltac:(cbn;tauto)Merge)as Ka.
pose proof(pre_keys YoF _ _ _(proj1 Ma)ltac:(cbn;tauto)Ret)as Kx.
pose proof(YfTf a x parent prev hp ew Ma(YHP _ _ _ Ka Ev)Fr(YfTe _ _ _ _ Pa Room)Hp Hpl Low Gap(YfTo _ _ _ Ka Emp)Ret)as Px.
split;[exact(YfTY _ _ _ _(YfTW _ _ _ Pa)Px)|exact(YfTn _ _ _ Ka Kx)].
Qed.

Theorem YfTx {F}(ds s:state 64 F)(parent rec prev hp:word 64):
mapped ds ->YH parent ->Ya3 ds parent rec ->
YqZ ds parent prev ->
Yo ds hp ->w2n hp<=scratchStart ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
(forall a,evaluate(YhR,ds)=(None,a) ->parent_fields ds a parent) ->
evaluate(Yjx,ds)=(None,s) ->forall i,YmJ i ->Yj s parent i=Yj ds parent i.
Proof.
intros M Fr Start Room Hp Hpl Low Gap Roll Run.
pose proof Start as(Ev&_& (ew&Emp) &_).
rewrite failed_message_code in Run.
destruct(Ya4 _ _ _ _ Run)as(a&Ra&Run1);destruct(Ya4 _ _ _ _ Run1)as(b&Rb&Run2).
destruct(Ya4 _ _ _ _ Run2)as(c&Rc&Run3);rewrite failed_result_shape in Run3.
destruct(Ya4 _ _ _ _ Run3)as(x&Rx&Push).
assert(Acc:evaluate(YnE,a)=(None,c)).
{ unfold YnE;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Rb;exact Rc. }
destruct(YfTv ds a c x parent prev hp ew M Ev Fr Room Hp Hpl Low Gap Emp Ra(Roll a Ra)Acc Rx)as(W&K).
pose proof(YQ _ _ _ _ Rx(YQ _ _ _ _ Acc(YQ _ _ _ _ Ra M)))as Mx.
change(evaluate(discard "stack_push"[YXD 0],x)=(None,s))in Push.
destruct(Yf82 x s _ parent rec None Mx Fr(YfTt _ _ _ _ Start W K)Push(or_introl eq_refl))as(Fields&_).
intros i I;rewrite(Fields i I);exact(W _(YfTu parent i I)).
Qed.

Theorem YfTy {F}(ds s:state 64 F)(parent rec prev:word 64):
mapped ds ->YH parent ->Ya3 ds parent rec ->
YqZ ds parent prev ->
scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->
(forall a,evaluate(Ydd,ds)=(None,a) ->parent_fields ds a parent/\exists hp,Yo a hp/\w2n hp<=scratchStart) ->
evaluate(Yk0,ds)=(None,s) ->forall i,YmJ i ->Yj s parent i=Yj ds parent i.
Proof.
intros M Fr Start Room Low Gap Merge Run.
pose proof Start as(Ev&_& (ew&Emp) &_).
unfold Yk0 in Run.
destruct(Ya4 _ _ _ _ Run)as(a&Ra&Run1);rewrite returned_result_shape in Run1.
destruct(Ya4 _ _ _ _ Run1)as(x&Rx&Push).
destruct(Merge a Ra)as(Pa&hp&Hp&Hpl).
destruct(YfTw ds a x parent prev hp ew M Ev Fr Room Low Gap Emp Ra Pa Hp Hpl Rx)as(W&K).
pose proof(YQ _ _ _ _ Rx(YQ _ _ _ _ Ra M))as Mx.
change(evaluate(discard "stack_push"[YXD 1],x)=(None,s))in Push.
destruct(Yf82 x s _ parent rec None Mx Fr(YfTt _ _ _ _ Start W K)Push(or_introl eq_refl))as(Fields&_).
intros i I;rewrite(Fields i I);exact(W _(YfTu parent i I)).
Qed.
Lemma YfTz {F}(s t:state 64 F)(parent prev:word 64):memory t=memory s ->YqZ s parent prev ->YqZ t parent prev.
Proof. intros Mm R;unfold YqZ,Yj in*;rewrite Mm;exact R. Qed.
End QwB.

Module Q3k.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s Qb9v Q68 Q1A Qkm Qaq Qib QzA Qku QOI QWH QGK Qbz QN2 QeN QbA6 QoN QfN Qac QmS Qb9y Q9K Q87 Qd5 QOK QVx Qy0 QaI QaF Qm0 Qb9x Qll QLI QaO QDa QEk QiP QbP Qyy Qad Qae QZ Qap QY Qb9g QbK Qb47 QYq QbAU Qah QG Qaa Qab QLD QoA Qak QbX QpO.
Import extra.
Import alist.
Import QmG QaMb QaE Qat Qku QOI QpO Q9f Qbz QEk QaZ Q57 QhR Qay QaB QYC Qds Qb9x Qd5 Qce QU8 Qag QbBO Q4n QbDC Q87 Q9K Qbi Qsk QsJ QbDD Qb9p QY Qy8 Qm0 Qbn QbDE Q1X QUD QFZ Qrj Qcp Qb8 Qpd QRG QaA QaX Qpt QbM QhE QBj QqG QbDZ QbDY Qn5 QRh QyU.
Open Scope N_scope.

 



Import Qkr QpU QBl QkD Qgl Qb3 QRN Qd4 Qqm QdL Qcg Q5f QoA QmS QaU Qa3 Qah QN QT.



 



Import QWx Qa1 Qeo.
 



Import Qxx Qrj QvX QBj QwB.



 



Import QRa QakR Qbn.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yr9)Yx5=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem copy_reserved {F}(s t:state 64 F)root stack ev rec tail tl bs tx msg fence first:
mapped s ->nested_frames root stack((ev,rec)::tail) ->Yjf ev rec tl ->
YwQ s scratchStart(w2n ev) ->QakR.output_window s rec ->
evaluate(Yr9,s)=(None,t) ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
(exists tab,Yj s ev 136=panSem.Word tab/\w2n rec+104<=w2n tab/\w2n tab+88<=w2n ev) ->
(forall q qr,List.In(q,qr)tail ->exists tab,Yj s q 136=panSem.Word tab/\w2n ev+280<=w2n tab/\w2n tab+88<=w2n q) ->
Ycp t bs tx msg fence first((ev,rec)::tail) /\Yj t ev 136=Yj s ev 136/\
(forall q qr,List.In(q,qr)tail ->Yj t q 136=Yj s q 136).
Proof.
intros M N Geo Range W Run(owns&Rt&Res)HeadP HeadO.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Ydft s t scratchStart(w2n ev)(proj1 M)ltac:(change(dimword 64)with 18446744073709551616;lia)Range Run)as K1.
pose proof(QakR.copied_message_output s t ev rec tl(proj1 M)Geo W Run)as K2.
assert(HK:forall a,w2n a+8<=scratchStart \/w2n rec<=w2n a ->memory t a=memory s a)
by(intros a[A|A];[apply K1;left;exact A|exact(K2 a A)]).
assert(Keys:forall k,List.In k Yx5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbG _ _(Ybx _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(KP:Yj t ev 136=Yj s ev 136)by(unfold Yj;apply HK;right;rewrite Off by lia;lia).
assert(KO:forall q qr,List.In(q,qr)tail ->Yj t q 136=Yj s q 136).
{ intros q qr I;destruct(HeadO q qr I)as(tab&T&L1&L2).
destruct(Ylv _ _ _ _ _ N q qr I)as(Hr&Fq);pose proof Fq as(Pq&Rq&_);change scratchEnd with 2965299200 in Rq.
assert(W136:w2n(q+n2w 136)%w=w2n q+136)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
unfold Yj;apply HK;right;rewrite W136;lia. }
split;[|exact(conj KP KO)].
exists owns;split.
- exact(YiS s t bs tx msg fence first owns Rt Dom Be Keys(fun a A=>HK a(or_introl A))).
- intros p q I b len Seg.
destruct I as[E|I].
+injection E as E1 E2;subst p q.
destruct HeadP as(tab&T&L1&L2).
apply(Res ev rec(or_introl eq_refl)b len);apply(YBJ s t ev tab b len T);[|intros i Ii|exact Seg].
*apply HK;right;rewrite Off by lia;lia.
*assert(Wt:w2n(tab+n2w i)%w=w2n tab+i)by(apply Yq;cbn in Ii;change(dimword 64)with 18446744073709551616 in*;intuition lia).
apply HK;right;rewrite Wt;lia.
+destruct(HeadO p q I)as(tab&T&L1&L2).
destruct(Ylv _ _ _ _ _ N p q I)as(Hr&Fq);pose proof Fq as(Pq&Rq&_);change scratchEnd with 2965299200 in Rq.
apply(Res p q(or_intror I)b len);apply(YBJ s t p tab b len T);[|intros i Ii|exact Seg].
*assert(W136:w2n(p+n2w 136)%w=w2n p+136)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply HK;right;rewrite W136;lia.
*assert(Wt:w2n(tab+n2w i)%w=w2n tab+i)by(apply Yq;cbn in Ii;change(dimword 64)with 18446744073709551616 in*;intuition lia).
apply HK;right;rewrite Wt;lia.
Qed.

Import QbU QbX Qbu.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yi0)Yx5=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_writes_checked:Ypk Yi0=true.
Proof. vm_compute;reflexivity. Qed.

 



 



Import QJB.
 



 



 




 



Import QakS Qd8 Qbz.
 
Definition buffer_below_rec {F}(s:state 64 F)(ev rec:word 64):=
scratchStart<=w2n(Yaa(memory s)ev 24) /\w2n(Yaa(memory s)ev 32)<=w2n(Yaa(memory s)ev 40) /\
w2n(Yaa(memory s)ev 24)+w2n(Yaa(memory s)ev 40)<=w2n rec.




Lemma YfU0 {F}(s t:state 64 F)(ev rec:word 64):
(forall i,YmJ i ->Yj t ev i=Yj s ev i) ->buffer_below_rec s ev rec ->buffer_below_rec t ev rec.
Proof.
intros K;unfold buffer_below_rec,Yaa;unfold Yj in K.
rewrite(K 24 ltac:(left;reflexivity)),(K 32 ltac:(right;left;reflexivity)),(K 40 ltac:(right;right;reflexivity));exact(fun H=>H).
Qed.

 
Lemma YfU1 {F}(s:state 64 F)(ev rec:word 64)size off base:
YF s ev ->buffer_below_rec s ev rec ->
eval s(Yba(strlit "ev")24)=Some(ValWord base) ->Ya s(strlit "out_start")off ->
Ya s(strlit "out_size")size ->
w2n off+w2n size<=w2n(Yaa(memory s)ev 32) ->
YwQ s scratchStart(w2n rec).
Proof.
intros Ev(Lo&Len&Hi)Read Off Size Fits.
assert(Base:Yaa(memory s)ev 24=base).
{ unfold Yba in Read;cbn[eval]in Read;rewrite(Ydx s _ ev 24 Ev)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;try discriminate Read.
unfold Yaa;destruct(memory s(ev+n2w 24)%w);injection Read as<-;reflexivity. }
rewrite Base in Lo,Hi;exists size;split;[exact Size|intros len _;right;exists base,off;split;[exact Read|split;[exact Off|]]].
assert(Sum:w2n(base+off)%w=w2n base+w2n off)by(unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt rec);lia]).
rewrite Sum;lia.
Qed.

Import Qc0 QcA QUD QU2 Qb9d.
 



 



 
Lemma YfU2 {F}(v:state 64 F)(parent rec:word 64)size off:
mapped v ->YH parent ->YF v parent ->buffer_below_rec v parent rec ->
Ya v(strlit "out_size")size ->Ya v(strlit "out_start")off ->
(size=n2w 0 \/eval v(YkV 128)=Some(ValWord(n2w 0)) \/w2n off+w2n size<=w2n(Yaa(memory v)parent 32)) ->
YwQ v scratchStart(w2n rec).
Proof.
intros M Fr Ev Below Sz Off[Z|[Z|Fit]].
- exact(Ydgg v size rec Sz(or_introl Z)).
- exact(Ydgg v size rec Sz(or_intror Z)).
- apply(YfU1 v parent rec size off(Yaa(memory v)parent 24)Ev Below);[|exact Off|exact Sz|exact Fit].
exact(YeI v parent 24 _ Ev(Ycf v parent 24 M Fr ltac:(lia)eq_refl)(Ybp v parent 24)).
Qed.

Import Qb9Y Qb9X Qb9q QS2 QRG.
 



Import Qah Qce Qpe QaF.
Local Example arms_keep_ev:keeps_key(strlit "ev")YmA Yjx=true/\keeps_key(strlit "ev")YmA Yk0=true.
Proof. vm_compute;split;reflexivity. Qed.

 



Import Qgy Qd3 QUy QoR Qf4.



 



 
End Q3k.

Module Qyn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QbP Qba QcZ Qap.
 
Lemma YfU3 root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->YH ev/\w2n rec+104<=w2n ev.
Proof. intros N;inversion N;subst;auto. Qed.
Lemma spill_head {F}(s:state 64 F)ev rec l:spill_chain s ev rec l ->exists tail,l=(ev,rec)::tail.
Proof. intros C;inversion C;subst;eauto. Qed.
End Qyn.

Module QYE.
Import Qcn.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QBK QyA Qh9 QNo Qde QJ Qaf Qaa Qav Qaj Qau Qbe QaX Qcm QbB QiN Qix Qcx Qnm Qji Qd1 QlQ Qwb QoR Qdn QbC QbH QmA Qkn QnV Qac QQ Qab QN QT QaY Qce Qky QaL QaM QDk QY QU Qak QaF Qa4 Qag Qah QEW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import alignment.
Import QaK8 QjW Qap Qbz QZ QbF Qae QEX QXJ QfW QbI Quj Qiy Ql9 Qb7 Qky QNo Qjy QnO Qyn QkN Qcg Qb3 Qro QcZ Qji.
Import lemmas.
Import Qd4 Qy3 QuA QAf Qba QbP QcA.
Lemma YfU4 {F}(s t:state 64 F)child parent prev tail:
Ygq s child ->w2n child<=w2n parent ->YfFr(memory s)parent prev tail=true ->
(forall off,List.In off[8;16;232] ->Yj t parent off=Yj s parent off) ->
(forall key,List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->
Ygq t parent/\ Yiq t parent.
Proof.
intros(_&_&_&fp&top&_&_&_&_&_&_&_&T&Fp&Low&Order&Hi)Above Park Cells Globals.
unfold YfFr in Park;apply Bool.andb_true_iff in Park as[Park Base];apply N.leb_le in Base.
destruct(proj1(YcNK s parent prev tail)Park)as[(base&sp&cap&B&S&C&_&End&_)Fit].
change(scratchStart<=w2n(theWord(Yj s parent 8)))in Base;rewrite B in Base.
unfold Yiq,Ybi in*;rewrite S,C in Fit;rewrite !Cells by(cbn;auto);rewrite S,C.
split;[|exact Fit];exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite !Globals by(cbn;auto).
repeat split;try assumption;lia.
Qed.
End QYE.

Module QbDa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq QadB QadC QadD QdP QUx Qbx Qax QaAD QbU Q6j QVC Qaqx QEo Qcg Qoy QtM Qqx Qj8 QgA Qro Qqm QXx Qbg Qde.
Import SourceSemantics.
Import QuC QbBw QbBb Q7F Qxa QdJ Qjp Qrs Qo2 QaMi Qkw QaS Qaj Qau Qah QbCU.

 
Theorem YfU5 input ctxt s0 k wide s t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(arithmetic_kernel wide)s ->evaluate(arithmetic_kernel wide,s)=(r,t) ->Yaf r ->
globals t=globals s/\exists ws,FLOOKUP(globals s)Yhq=Some(ValWord ws) /\w2n ws+640<=scratchStart/\
forall a,w2n ws+640<=w2n a ->memory t a=memory s a.
Proof.
intros D start At Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ydui start s YfMD _ M(Yae _ _ _ D)(YGx _ _ D)
arithmetic_head_checked(YfME wide)At)as(ws&_&Ws&hp&_&Fit&Hi).
split.
- apply fmap_eq_flookup;intro key.
exact(YbG key _(Ybx key 8)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t r C Run).
- exists ws;split;[exact Ws|split;[change(w2n Yz)with scratchStart in Hi;lia|]].
intros a Fits;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+destruct wide;[exact(YfJS false start s t ws a rv M At Ws Fits Run)|exact(YfJS true start s t ws a rv M At Ws Fits Run)|exact(YfKL start s t ws a rv M At Ws Fits Run)|exact(YeQz start s t ws rv M At Ws Run a Fits)].
+change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yke _(YjP 14)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t _ C Run).
Qed.

Import Q4m QgF QkM QbCO Qd3 Qgy QUy Qb3 QdJ Qiu QDS QaJ.
 
Lemma YfU6 input ctxt s0 k(s:state 64 HostMemory.HostMemory)ev rec a v ws site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->
FLOOKUP(globals s)Yhq=Some(ValWord ws) ->w2n ws+640<=w2n a ->
division_boundary f=true ->YN site f args ->YcE YA s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros D start Root Fr Gap Cls Ws Fa B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
unfold division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[Stack|Div]|Mul].
- exact(YB6 YA s ev rec a v Ms Fr Gap Cls site f args Stack Here).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached YA s(Yh guestFn_u256_divmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfU5 input ctxt s0 k divide_words _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yak _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yhq YJ7 YA=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y55 x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YFD x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YFD x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached YA s(Yh guestFn_u256_mulmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfU5 input ctxt s0 k multiply_mod _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yak _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yhq YJ7 YA=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Ba&Old).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y55 x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YFD x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YFD x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(Keep a Fa);exact Old.
Qed.


 
Theorem YfU7 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a ws op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YfJW op=true ->eval s Yaq=Some(ValWord op) ->
YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->YeC ev rec a ->
FLOOKUP(globals s)Yhq=Some(ValWord ws) ->w2n ws+640<=w2n a ->
cellP s ev rec a(memory s a) ->evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Check Fetch Fr Gap Cls Hand Ws Fa Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>cellP x ev rec a(memory s a)).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a(memory s a)Eq)).
set(en:=Ya0 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->P z).
{ intros z r Body Good.
unfold YfJW,Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiO YA s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YFy _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(Yk4 _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(Yup YA s P Transport _(YoW _ _ P Transport division_boundary
(fun site f args B H=>YfU6 input ctxt s0 k s ev rec a(memory s a)ws site f args D Root Fr Gap Cls Ws Fa B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YQ _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Lemma YfU8 input ctxt s0 k(s:state 64 HostMemory.HostMemory)ev rec l ws site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)Yhq=Some(ValWord ws) ->
division_boundary f=true ->YN site f args ->YcE YA s(fun x=>placeP x ev rec l)site f args.
Proof.
intros D start Root Fr Gap Ws B Here.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
unfold division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[Stack|Div]|Mul].
- exact(Y3w YA s ev rec l Ms Fr Gap site f args Stack Here).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached YA s(Yh guestFn_u256_divmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfU5 input ctxt s0 k divide_words _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yak _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yhq YJ7 YA=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y55 x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YFD x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YFD x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YFD x z ev Fr K 88 ltac:(lia));exact L88.
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
intros x p ls rt o z Visit L Enter Run Good.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Entry:reached YA s(Yh guestFn_u256_mulmod)(set_locals ls(dec_clock x)))
by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter]).
destruct(YfU5 input ctxt s0 k multiply_mod _ z o D(Yn _ _ _ _ _ _ Root Entry)Run Good)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yak _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root)(eq_refl:keeps_key Yhq YJ7 YA=true)Entry))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
destruct L as(W&Pl&L88).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)by(intros b B;exact(Keep b ltac:(lia))).
split;[exact(proj1(Y55 x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YFD x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YFD x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YFD x z ev Fr K 88 ltac:(lia));exact L88.
Qed.

Theorem YfU9 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l ws op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YfJW op=true ->eval s Yaq=Some(ValWord op) ->
YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)Yhq=Some(ValWord ws) ->
placeP s ev rec l ->evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Check Fetch Fr Gap Ws Live Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>placeP x ev rec l).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
set(en:=Ya0 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->P z).
{ intros z r Body Good.
unfold YfJW,Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiO YA s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YFy _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(Yk4 _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(Yup YA s P Transport _(YoW _ _ P Transport division_boundary
(fun site f args B H=>YfU8 input ctxt s0 k s ev rec l ws site f args D Root Fr Gap Ws B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YQ _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yer u t ev rec(f_equal(@Yy _)End)(Y64 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Import QwH QcQ Qmz QaR QeN Qet Qfb QbP QIi.
 
Theorem YfUA input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->YfJW op=true ->YZJ op=true ->
eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(YA,a)=(None,out) ->
(forall owns,Y7 a bs tx msg fence first owns ->Y7 out bs tx msg fence first owns) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call Tables C.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
destruct(Y5m input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns&Rt&_).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n Yz)with scratchStart in Hi.
apply(YfMm a out root stack ev rec tail l bs tx msg fence first N Live Tables).
- exact(proj2(YSH input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Ne0 Hand Ba.
exact(YfU7 input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hand W ltac:(lia)(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.

Import QuC Qxa QdJ Qjp QdE QhQ QQ QG QN QT Qaj Qau QJ Qad Qae.
Import Parameters.
Import QMU QEo QVC Qe2 QeF Qeo Qoy Qb49 Qj7 Qd4 Qcg Qa3 Qo2 Qiu QY Qap QZ Qbn Qbw Qab Qaa Qac Qag Qak Qat Qam QU Qah ProtectedGlobal QaF QaJ QaX Qaf QaU Qbm Qas Qb4 QaP Qbx Qch Qao.

Import Qb4A.
 
Theorem YfUB input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec op ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YfJW op=true ->
eval s Yaq=Some(ValWord op) ->YH ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya3 s ev rec ->FLOOKUP(globals s)Yhq=Some(ValWord ws) ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n ws+640<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Site Check Fetch Fr Rec Gap St Ws Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(Ye3c s t ev rec _(w2n ws+640)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(YiO YA s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>Ye3a s x ev rec(w2n ws+640)).
intros z r Run Good.
refine(YdAG YA s P
(fun x y D0 _ _=>Ye3b s x y ev rec(w2n ws+640)D0)division_boundary _ Ms 5 op
(Ya0 s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
unfold division_boundary in B;repeat rewrite orb_true_iff in B;destruct B as[[Basic|Div]|Mul].
- destruct(YDi YA s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Div;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_divmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One])],(Yh guestFn_u256_divmod,Comb[One;One;One;One;One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached YA s(Yh guestFn_u256_divmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfU5 input ctxt s0 k divide_words en u o D(Yn _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yak _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yhq YJ7 YA=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yj u ev off=Yj x ev off).
{ intros off H;unfold Yj;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
- apply bool_decide_spec in Mul;subst f.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_mulmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Visit)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Inside:reached YA s(Yh guestFn_u256_mulmod)en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct(YfU5 input ctxt s0 k multiply_mod en u o D(Yn _ _ _ _ _ _ Site Inside)Body Flow)as(G&ws' &Ws' &Sc&Keep).
rewrite(proj2(Yak _ _ workspace_table_checked _ _ _ _(proj1 Ms)(eq_refl:keeps_key Yhq YJ7 YA=true)Inside))in Ws'.
rewrite Ws in Ws';injection Ws' as<-.
assert(Field:forall off,off<=232 ->Yj u ev off=Yj x ev off).
{ intros off H;unfold Yj;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
Qed.

Import QPb QwG QPM QoN QfN QN2 QGK Qkm Qaq QiP.
 
Theorem YfUC input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->YfJW op=true ->YZJ op=true ->
eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->evaluate(YA,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
destruct(Y5m input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n Yz)with scratchStart in Hi.
destruct(YfU9 input ctxt s0 k a out ev rec l ws op D Site Check Fetch Fe Gap W(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfUB input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
pose proof(proj2(YSH input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
 
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->
w2n ws+640<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBF a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeK a ev rec Act)|exact(YeK a p r(Tl p r I))]).
destruct(YGR a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
apply(YR5 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJo a ev rec hp x(YeK a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:YlN ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:YeC ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(YfU7 input ctxt s0 k a out ev rec x ws op D Site Check Fetch Fe Gap Cls Hd W ltac:(lia)(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
Qed.

Import QVx QiD Q1X Qb7X Qbj.
 
Lemma YfUD {F}(s t:state 64 F)bs tx msg fence first owns P lo:
Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->
P(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp,Yo s hp ->forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Y7 t bs tx msg fence first owns.
Proof.
intros Ro Rp Pfx Low Kh BG TG Dom Be Keep.
pose proof(Yqu s bs tx msg fence first owns P Ro Rp)as RU.
pose proof RU as(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Rest).
apply(Yd0 t bs tx msg fence first(fun b len=>owns b len \/P b len)owns(fun b len O=>or_introl O)).
apply(Yeya s t bs tx msg fence first hp hp _ RU H);
[unfold Yo in*;rewrite Kh;exact H|exact A|lia|exact BG|exact TG|exact Dom|exact Be|].
intros old fresh warm B T W Gr a[C|[C|[C|(r&b&len&I&S&Cell)]]];apply(Keep hp H);unfold YB in*;try lia.
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Stride&Live);destruct(YcA s hp _ _ _ _ Live Base Stride b len S)as(L&Size&End);try lia.
all:pose proof(proj2(proj1 Gr r I)(n2w 88)(w2n bs+80-88)b len(or_intror Pfx)S)as Away;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.

 
Theorem YfUE input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->YfJW op=true ->YZJ op=true ->
eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(YA,a)=(None,out) ->
(exists P,Y7 a bs tx msg fence first P/\P(n2w 88)(w2n bs+80-88)) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call(P&Rp&Pfx)C.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcD a ev rec Sx)as Low.
destruct(Y5m input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in B;injection B as<-.
destruct(YfUB input ctxt s0 k a out ev rec op ws D Site Check Fetch Fe Low Gap(proj1 Sx)W Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
apply(YfUA input ctxt s0 k a out root stack ev rec tail l op bs tx msg fence first D Site Check Priced Fetch M N Live Call);[|exact C].
intros owns Ro.
pose proof Ro as(h&_&_&_&H&_&Hi&_).
change(w2n Yz)with scratchStart in Hi.
apply(YfUD a out bs tx msg fence first owns P(w2n ws+640)Ro Rp Pfx Fit);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|].
intros hp Hp x X Y;unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Wint x X ltac:(lia)).
Qed.
End QbDa.

Module QSk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QJs QwH QbCW Qgw Qu5 QDS Qgn QKI QbCj.
Example tload_nullary_route:
(exists cost,Ygc(n2w 92)dispatcher=Some(cost,Some(Yld(strlit "op_tload")))) /\
FLOOKUP Yi(strlit "op_tload")=Some([],(Yh guestFn_op_tload,One)).
Proof. split;[vm_compute;eexists;reflexivity|vm_compute;reflexivity]. Qed.

Theorem YfUF input ctxt s0 k s t ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 92)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec.
Proof.
intros D start;destruct tload_nullary_route as(R&Fn).
intros Site Fetch M Fr Gap;exact(YfMc input ctxt s0 k s t ev rec _ _ _ D R Fn(YfNQ input ctxt s0 k s ev rec D Fr Gap)Site Fetch M Fr Gap).
Qed.
Theorem YfUG input ctxt s0 k b price s t j ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YV s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some j ->~YbS s t j ->
w2n b=92 ->YH ev ->Ya3 s ev rec ->YsU s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other Byte Fr;destruct tload_nullary_route as(Route&Fn).
assert(R:exists cost,Ygc(w2w b:word 64)dispatcher=Some(cost,Some(Yld(strlit "op_tload")))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;exact Route. }
apply(YfMZ input ctxt s0 k b price s t j ev rec _ _ D At Run Work Other R Fn);[|exact Fr].
intros x u rv Reach M St E;pose proof(YfNR input ctxt s0 k x u ev rec rv D Reach M Fr St E);lia.
Qed.
End QSk.

Module QbDb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F QdJ Qjp Qrs QCY QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QRi QbCR QaX QdP QadE QeF Qe2 QbCV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QwH QbCW Qgw Qu5 QDS Qgn Qbw QJs QKI QbCO QgF QkM.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.

Import QPb QbCj QSk QbCi QbCh QCY.

 
Lemma YfUH input ctxt s0 k ev rec a v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->scratchStart<=w2n a ->
YdW QG.entry_call start(fun x=>cellP x ev rec a v)(Yh guestFn_op_tload).
Proof.
intros D start Fr Gap Cls Sa;set(P:=fun x=>cellP x ev rec a v).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Same:forall x y,Yy y=Yy x ->P x ->P y)by(intros x y E;exact(cellP_data x y ev rec a v E)).
assert(Ord:forall p,Yef(effect_function YcH 2)p=true ->YdW QG.entry_call start P p).
{ intros p Ch x r y At L E Fl;exact(Y1v p x y ev rec 2 r a v Ch(path_mapped _ _ _ _ M At)Fr Gap Cls L E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W&Ba&Old).
split;[exact(proj1(Y55 x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
- intros base cap Bb Cb;rewrite(YFD x y ev Fr K 8 ltac:(lia))in Bb;rewrite(YFD x y ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
- rewrite K by exact Sa;exact Old. }
apply YbMe;[exact Same| |].
- apply(YB6 _ start ev rec a v M Fr Gap Cls _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YbMb.
+apply Ord;vm_compute;reflexivity.
+refine(YfNP input ctxt s0 k P D Same _ _).
*intros x y(G&H);exact(Scr x y G H).
*intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key&Member&Id);apply bool_decide_spec in Id;subst key.
apply(YB6 Y6m x ev rec a v Mx Fr Gap Cls site f args);[destruct Member as[<-|[<-|[<-|[]]]];reflexivity|exact Here].
Qed.

Lemma YfUI input ctxt s0 k ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YH ev ->w2n rec+104<=w2n ev ->
YdW QG.entry_call start(fun x=>placeP x ev rec l)(Yh guestFn_op_tload).
Proof.
intros D start Fr Gap;set(P:=fun x=>placeP x ev rec l).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Same:forall x y,Yy y=Yy x ->P x ->P y)by(intros x y E;exact(placeP_data x y ev rec l E)).
assert(Ord:forall p,Yef(effect_function YcH 2)p=true ->YdW QG.entry_call start P p).
{ intros p Ch x r y At(W&Pl&L88)E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YYV p x y ev rec 2 r Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(YfAq p x y ev rec l 2 r Ch Mx Fr Gap W Pl L88 E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W&Pl&L88).
assert(Sl:forall i,i<=232 ->Yj y ev i=Yj x ev i)by exact(YFD x y ev Fr K).
split;[exact(proj1(Y55 x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
- intros base cap Bb Cb;rewrite Sl in Bb,Cb by lia;exact(Pl base cap Bb Cb).
- rewrite Sl by lia;exact L88. }
apply YbMe;[exact Same| |].
- apply(Y3w _ start ev rec l M Fr Gap _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YbMb.
+apply Ord;vm_compute;reflexivity.
+refine(YfNP input ctxt s0 k P D Same _ _).
*intros x y(G&H);exact(Scr x y G H).
*intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key&Member&Id);apply bool_decide_spec in Id;subst key.
apply(Y3w Y6m x ev rec l Mx Fr Gap site f args);[destruct Member as[<-|[<-|[<-|[]]]];reflexivity|exact Here].
Qed.

Theorem YfUJ input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 92)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->YeC ev rec a ->scratchStart<=w2n a ->
cellP s ev rec a(memory s a) ->evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Sa Live Call.
destruct tload_nullary_route as(R&Fn).
exact(YfN8 input ctxt s0 k s t ev rec(n2w 92)_ _ a D R Fn(YfUH input ctxt s0 k ev rec a(memory s a)D Fr Gap Cls Sa)Root Fetch M Fr Gap Hand Live Call).
Qed.

Theorem YfUK input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 92)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Live Call.
destruct tload_nullary_route as(R&Fn).
exact(YfNB input ctxt s0 k s t ev rec l(n2w 92)_ _ D R Fn(YfUI input ctxt s0 k ev rec l D Fr Gap)Root Fetch M Fr Gap Live Call).
Qed.

Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo Qcg Qoy QVC Qaqx QQ8.
Import Parameters.
Import SourceSemantics.
Import Qaf Qaa QG Qaj QQ Qah QaT Qc8 Qae QPl Qb5Z Qmz Qbk QcE Qao Qiu Qo2 QbJ QaU QeL QayU QT7 Qa9 Qf2 QaS Qca Q8O Qau QjC.
Import Qam Ql4 Qa2 QEI Qbq QbCh QdI ProtectedGlobal Qbx Qag Qe2 Qbg QeF Qa0 Qoo QmC QhT QbBf QhP QnA Qkw.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QQ QG QaU Qag Qaqy Q6j QVC QMU Qcg Qoy Qgw QEe QwN Q5m QEo.
Local Opaque Yi guestAst evaluate dispatcher.

Import Base Classical.
Import list.
Import alist.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.

 
Definition YfUL {F}(origin x:state 64 F)ev rec(K:word 64->Prop):=
Ya3 x ev rec/\(forall k,List.In k YP5 ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\
forall a,K a ->w2n a+8<=scratchStart ->memory x a=memory origin a.
Lemma YfUM {F}(origin x y:state 64 F)ev rec K:
Yy y=Yy x ->YfUL origin x ev rec K ->YfUL origin y ev rec K.
Proof.
intros D(St&Kx&W);split;[exact(YhZ x y ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals y=globals x);exact(Kx k In).
- intros a A B;rewrite(f_equal fst D:memory y=memory x);exact(W a A B).
Qed.
Lemma YfUN {F}(origin x y:state 64 F)ev rec K c len:
YH ev ->c+len<=scratchStart ->(forall a,K a ->w2n a+8<=c \/c+len<=w2n a) ->
globals y=globals x ->YdH x y c len ->YfUL origin x ev rec K ->YfUL origin y ev rec K.
Proof.
intros Fr Fit Out G W((V&Cur&Empty&Stack) &Kx&Wx).
assert(Keeps:forall a,scratchStart<=w2n a ->memory y a=memory x a)by(intros a A;apply W;right;lia).
split;[|split;[intros k I;rewrite G;exact(Kx k I)|intros a A B;rewrite(W a(Out a A));exact(Wx a A B)]].
unfold Ya3,YF,Ybh in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !(YFD x y ev Fr Keeps)by lia;now rewrite G.
Qed.
Lemma YfUO {F} root(st origin:state 64 F)ev rec K:
mapped st ->YH ev ->forall site f args,YcH f=true ->YN site f args ->
YcE root st(fun x=>YfUL origin x ev rec K)site f args.
Proof.
intros M Fr site f args Ch Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
destruct(YDi root st x ev rec M Fr site f args Ch Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k I)(Kx k I))(fun a A B=>eq_trans(Wu a B)(Wx a A B)))).
Qed.

 
Lemma YfUP {F}(e x z:state 64 F)q args p ls rt r kb:
code e=Yi ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
lreach Y6m e q x ->YN q(strlit "u256_to_be32")args ->QJ.entry_call x(strlit "u256_to_be32")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->globals z=globals x/\YdH x z(w2n kb)32.
Proof.
intros C Kb Fit R Here En Run Flow.
assert(Cu:code x=Yi)by exact(Yc2 _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs&A&L&_);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(YfNM e x q args kb Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock x))=Yi)by exact Cu.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Out:Ya entry YOA kb)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdP4 entry z kb rv Ce Out ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia)Run)as(Gl&W).
exact(conj Gl W).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yke _(YjP 6) (Yh guestFn_u256_to_be32)ltac:(vm_compute;reflexivity)_ z _ Ce Run).
Qed.
Lemma YfUQ {F} root(start:state 64 F)sk x p ls rt args o z:
mapped start ->w2n sk+52<=scratchStart ->(forall q u,reached root start q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord sk)) ->
forall site,reached root start site x ->QJ.entry_call x(strlit "get_transient_storage")args p ls rt ->
YN site(strlit "get_transient_storage")args ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->Yaf o ->
globals z=globals x/\YdH x z(w2n sk)52.
Proof.
intros M Fit Key site Visit En Here Run Good;set(en:=set_locals ls(dec_clock x))in*.
pose proof(YP _ _(proj1 M)_ _ Visit)as C.
assert(D:FLOOKUP Yi(strlit "get_transient_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_get_transient_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(At:reached root start(Yh guestFn_get_transient_storage)en).
{ eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact En]. }
set(P:=fun y:state 64 F=>globals y=globals x/\YdH x y(w2n sk)52).
assert(T:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v E _ _(G&W);split;[rewrite(f_equal snd E:globals v=globals u);exact G|intros a A;rewrite(f_equal fst E:memory v=memory u);auto]. }
set(skcall:=fun f=>bool_decide(f=strlit "sk_make")).
assert(Ch:Yef skcall(Yh guestFn_get_transient_storage)=true)by(vm_compute;reflexivity).
refine(Yup root start P T _ _ M _ Ch en o z At(conj eq_refl(fun _ _=>eq_refl))Run _).
- intros q f argv Selected Calls s b l sh r t Reach(G&W)Entry Body Flow;unfold skcall in Selected;apply bool_decide_spec in Selected;subst f.
pose proof(YP _ _(proj1 M)_ _ Reach)as Cs.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Entry as(vv&_&Ll&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn Ll)as ->.
set(entry:=set_locals l(dec_clock s))in Body;destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
+destruct(Yjp entry t sk ret Cs(Key q s Reach)ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia)Body)as(Gl&Bytes).
split;[exact(eq_trans Gl G)|intros a A;rewrite Bytes by exact A;exact(W a A)].
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yke _(YjP 6) (Yh guestFn_sk_make)ltac:(vm_compute;reflexivity)entry t _ Cs Body).
- destruct o;exact Good||contradiction.
Qed.

Import Q8O QT7 Qca Qby.
 
Lemma YfUR input ctxt s0 k(P:state 64 HostMemory.HostMemory->Prop)kb sk:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall x y,Yy y=Yy x ->P x ->P y) ->
(forall x y,globals y=globals x ->YdH x y(w2n kb)32 ->P x ->P y) ->
(forall x y,globals y=globals x ->YdH x y(w2n sk)52 ->P x ->P y) ->
(forall s,mapped s ->forall site f args,Yzb f=true ->YN site f args ->YcE Y6m s P site f args) ->
forall s r z,reached QG.entry_call start Y6m s ->FLOOKUP(globals s)Yee=Some(ValWord kb) ->FLOOKUP(globals s)sk_key=Some(ValWord sk) ->
P s ->evaluate(Y6m,s)=(r,z) ->YaW r ->P z.
Proof.
intros D start Same AK AS Neutral s r z At Kb0 Sk0 Ps E Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YfNJ input ctxt s0 k s D At)as(kb' &sk' &Kb&Fit&SkFit&Sk).
rewrite Kb0 in Kb;injection Kb as<-.
pose proof(Sk Y6m s(reached_root _ _))as S0;rewrite Sk0 in S0;injection S0 as<-.
refine(YfJd Y6m s P(fun x y H _ _=>Same x y H)YfNO _ Ms transient_tail_checked r z Ps E Flow).
intros site f args Ch Here;apply orb_true_iff in Ch as[Ch|Ch].
- apply orb_true_iff in Ch as[Ch|Ch].
+apply Ytg;exact(Neutral s Ms site f args Ch Here).
+apply bool_decide_spec in Ch;subst f;intros x p ls rt o y Reach Px En Run Good.
destruct(YfUP s x y site args p ls rt o kb(proj1 Ms)Kb0 Fit Reach Here En Run Good)as(G&W);exact(AK x y G W Px).
- apply bool_decide_spec in Ch;subst f;intros x p ls rt o y Reach Px En Run Good.
destruct(YfUQ Y6m s sk x p ls rt args o y Ms SkFit Sk site(Yac _ _ _ _ Reach)En Here Run Good)as(G&W);exact(AS x y G W Px).
Qed.

Definition YSv(kb sk a:word 64):=(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) /\(w2n a+8<=w2n sk \/w2n sk+52<=w2n a).
Lemma YfUS input ctxt s0 k s origin ev rec kb sk:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YH ev ->
FLOOKUP(globals s)Yee=Some(ValWord kb) ->(forall q u,reached YA s q u ->FLOOKUP(globals u)sk_key=Some(ValWord sk)) ->
w2n kb+32<=scratchStart ->w2n sk+52<=scratchStart ->
YdW YA s(fun x=>YfUL origin x ev rec(YSv kb sk))(Yh guestFn_op_tload).
Proof.
intros D start Root Fr Kb Sk KF SF;set(H:=fun x=>YfUL origin x ev rec(YSv kb sk)).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Cs.
assert(T2:forall x y,Yy y=Yy x ->H x ->H y)by(intros x y E;exact(YfUM origin x y ev rec _ E)).
assert(T4:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->H x ->H y)by(intros x y E _ _;exact(T2 x y E)).
assert(Ord:forall p,Yef(effect_function YcH 2)p=true ->YdW YA s H p)
by(intros p Ch;exact(Yup YA s H T4 _(YoW _ _ H T4 YcH(YfUO YA s origin ev rec _ Ms Fr)Ms 2)Ms p Ch)).
apply YbMe;[exact T2| |].
- apply(YfUO YA s origin ev rec _ Ms Fr _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YbMb.
+apply Ord;vm_compute;reflexivity.
+intros x r z At Hx E Flow.
assert(Kx:FLOOKUP(globals x)Yee=Some(ValWord kb)).
{ rewrite(proj2(Yak _ _(proj1(proj2(proj2 evm_startup_checks)))_ _ _ _ Cs(eq_refl:keeps_key Yee YeL1 YA=true)At));exact Kb. }
refine(YfUR input ctxt s0 k H kb sk D T2 _ _ _ x r z(Yn _ _ _ _ _ _ Root At)Kx(Sk _ _ At)Hx E Flow).
*intros u v G W;exact(YfUN origin u v ev rec _(w2n kb)32 Fr KF(fun a A=>proj1 A)G W).
*intros u v G W;exact(YfUN origin u v ev rec _(w2n sk)52 Fr SF(fun a A=>proj2 A)G W).
*intros y My site f args Sel Here;apply existsb_exists in Sel as(key&Member&Id);apply bool_decide_spec in Id;subst key.
apply(YfUO Y6m y origin ev rec _ My Fr site f args);[destruct Member as[<-|[<-|[<-|[]]]];reflexivity|exact Here].
Qed.

Theorem YfUT {F}(s t:state 64 F)ev rec op K:
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->YfUL s z ev rec K) ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,K a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Transfer Call;set(en:=Ya0 s op)in*.
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YhZ z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YhZ u t ev rec(f_equal(@Yy F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+intros a Above Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Above Small)).
Qed.

 
Theorem Y6l input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec kb sk:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 92)) ->
YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
FLOOKUP(globals s)Yee=Some(ValWord kb) ->(forall q u,reached YA s q u ->FLOOKUP(globals u)sk_key=Some(ValWord sk)) ->
w2n kb+32<=scratchStart ->w2n sk+52<=scratchStart ->evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,YSv kb sk a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Root Fetch Fr Low Gap St Kb Sk KF SF Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YfUT s t ev rec _ _ Fetch Ms Fr Low Gap St);[|exact Call].
intros z r Run Good.
destruct tload_nullary_route as((cost&R) &Fn).
set(en:=Ya0 s(n2w 92))in*.
pose proof(YiO YA s s t _(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
assert(O:Ya en(strlit "op")(n2w 92))by reflexivity.
pose proof(YFy _ _ _ _ _ _ _ R O Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en O)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(YyN en z(n2w 92)_ _(fun x=>YfUL s x ev rec(YSv kb sk))r(ex_intro _ cost R)Lookup O Ms
(fun x y=>YfUM s x y ev rec _));[|exact Run|exact Good].
intros y o Body Flow.
assert(Enter:QJ.entry_call en(strlit "op_tload")[](Yh guestFn_op_tload)FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(Ms:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached YA s(Yh guestFn_op_tload)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
refine(YfUS input ctxt s0 k s s ev rec kb sk D Root Fr Kb Sk KF SF _ o y Inside _ Body _).
- exact(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl))).
- destruct o;exact Flow||contradiction.
Qed.



Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA Qdc Qdz Qa5 QcF QaI QaA QgG Qbc QkZ QqP QiD Qaq QbBo QaR Q1X Qbj Qbt QaW Qa8 Qaz.
 
Lemma YfUU {F}(s t:state 64 F)bs tx msg fence first owns P:
Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->P(n2w 88)(w2n bs+80-88) ->P(YE bs)64 ->Yaj bs tx ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall row,List.In row(block_rows++[YaF]) ->Yj t bs(record_offset row)=Yj s bs(record_offset row)) ->
(forall hp,Yo s hp ->forall addr,w2n bs+80<=w2n addr ->w2n addr+8<=w2n hp ->(w2n addr+8<=w2n(YE bs) \/w2n(YE bs)+64<=w2n addr) ->memory t addr=memory s addr) ->
Y7 t bs tx msg fence first owns.
Proof.
intros Ro Rp Pfx Pk(Ok1&Ok2)Kh Kb Kt Dom Byte Fields W0.
pose proof(Yqu s bs tx msg fence first owns P Ro Rp)as RU.
apply(Yd0 t bs tx msg fence first(fun b len=>owns b len \/P b len)owns(fun b len O=>or_introl O)).
destruct RU as(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
pose proof(W0 hp Ptr)as W.
exists hp,old,fresh,warm;split;[unfold Yo in*;now rewrite Kh|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Kb;exact Bs|split;[rewrite Kt;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+destruct Entry as((D&V) &Width&Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _(or_introl eq_refl));exact V]|exact(conj Width Stride)].
+apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(YkD s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
pose proof(Away _ _ b len(or_intror Pk)Seg)as Ak;unfold YU in Ak.
specialize(Away _ _ b len(or_intror Pfx)Seg).
pose proof(YfJz s hp r bs b len Ready Seg Away).
pose proof Ready as(Base&Width&Wide&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Wide b len Seg)as(Lo' &Pos&End').
apply W;unfold YB in*;lia.
Qed.

Import QayU QcF QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm Qaq QiP QeN Qet Qfb QbP.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem YfUV input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 92)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->evaluate(YA,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Fetch M N Live C Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yz)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.

destruct(YJZ input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yz)with scratchStart;lia))as(Ok1&Ok2).
assert(Sk:forall q u,reached YA a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylp input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YE bs)+52<=scratchStart)by lia.
destruct(YfUK input ctxt s0 k a out ev rec l D Site Fetch M Fe Gap(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(Y6l input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_&Keys&Wint).
pose proof(proj2(YfUF input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->
YSv kb(YE bs)x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBF a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeK a ev rec Act)|exact(YeK a p r(Tl p r I))]).
destruct(YGR a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;[split;right;lia|lia]. }
apply(YR5 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJo a ev rec hp x(YeK a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNZ ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
exact(YfUJ input ctxt s0 k a out ev rec x D Site Fetch M Fe Gap Cls Hd Sa(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
Qed.

 
Theorem YfUW input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(n2w 92)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(YA,a)=(None,out) ->
(exists P,Y7 a bs tx msg fence first P/\P(n2w 88)(w2n bs+80-88) /\P(YE bs)64) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Fetch M N Live Call(P&Rp&Pfx&Pk)C.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yz)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.

destruct(YJZ input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yz)with scratchStart;lia))as(Ok1&Ok2).
assert(Sk:forall q u,reached YA a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylp input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YE bs)+52<=scratchStart)by lia.
destruct(Y6l input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yz)as Hl;change(w2n Yz)with scratchStart in Hl;lia).
apply(YfMm a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfUU a out bs tx msg fence first owns P Ro Rp Pfx Pk(conj Ok1 Ok2));
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yiz 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(Kx:YSv kb(YE bs)x)by(split;[right|left];lia).
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x Kx X8).
+intros hp Hp addr A1 A2 A3.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yz)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(Kx:YSv kb(YE bs)addr)by(split;[right|];lia).
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr Kx X8).
- exact(proj2(YfUF input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Ne0 Hand Ba.
exact(YfUJ input ctxt s0 k a out ev rec x D Site Fetch M Fe Gap Cls Hand Sa(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End QbDb.

Module QLn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QSN QtZ Qj8 QSk QKI QxX QIi QwH QnH.
Definition YfUX:list N:=[92;53;4;5;6;7;8;9;74;64].
Definition YfUY {F}(s:state 64 F):=exists pc(b:word 8),eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\In(w2n b)YfUX.
Definition YfUZ {F}(s t:state 64 F)k:=YbS s t k \/(YfLf s t k/\~YfUY s).



Lemma YfUa input ctxt s0 k s t ev rec j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YV s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YV,s)=(None,t) ->source_work YI YV s=Some j ->
YfUY s ->YbS s t j \/Ydw s t ev rec.
Proof.
intros D start At M Fr Gap L Run Work(pc&b&Pc&Fetch&Member).
destruct(classic(YbS s t j))as[Clean|NC];[auto|right].
pose proof(YlR _ start s t j pc(proj1 M)At Run Work NC Pc)as Caller.
destruct(YnJ s t j(proj1 M)Run Work)as[Clean|(p&u&byte&h&P0&B0&Call&W&End&_)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
assert(Seen:Ydw(Ybm(Ya5 s)pc)u ev rec).
{ destruct Member as[B|[B|Arith]].
- change(eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
exact(YfUF input ctxt s0 k _ u ev rec D Caller Fetch M Fr Gap L Call).
- change(eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(n2w(w2n b))))in Fetch;rewrite<-B in Fetch.
exact(YfMd input ctxt s0 k _ u ev rec D Caller Fetch M Fr Gap L Call).
- assert(C:YZJ(w2w b)=true)by(exact(proj1(forallb_forall _ _)arithmetic_bank_bytes(w2n b)Arith)).
exact(YSH input ctxt s0 k _ u ev rec(w2w b)D Caller C Fetch M Fr Gap L Call). }
exact(Yrf s u t ev rec(f_equal(@Yy _)End)Seen).
Qed.
End QLn.

Module QCi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QSN QtZ Qj8 QSk QKI QxX QIi QwH QnH.

Import QLn QTL QN3 QbM.
Definition YfUb {F}(s:state 64 F):=exists pc,
eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(n2w 81)).
Definition YfUc {F}(s:state 64 F):=YfUb s/\
forall ev,YF s ev ->Yad s ev.









Lemma YfUd {F}(s t:state 64 F)ev rec j:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YV,s)=(None,t) ->source_work YI YV s=Some j ->
~YbS s t j ->Y8 s ->YfUc s ->Ydw s t ev rec.
Proof.
intros M Fr Gap L Run Work NC Arena((pc&Pc&Fetch) &Buf).
destruct(YnJ s t j(proj1 M)Run Work)as[Clean|(p&u&byte&h&P0&B0&Call&W&End&_)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YfNS(Ybm(Ya5 s)pc)u ev rec Fetch M Fr Gap L(Buf ev(proj1(proj1 L)))Arena Call)as Seen.
exact(Yrf s u t ev rec(f_equal(@Yy _)End)Seen).
Qed.
End QCi.

Module QbDc.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.
Open Scope N_scope.

Import QaMt QaMv Qau Qde Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa.

Import QWo Qakf Qh9 Qju QyA Qai Qaa QaL QbI QhA QbY Qep Qba QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5.

Local Opaque Yc9g baselineSubmission YVt.
Import Qxv Qro QAC QkA QgA QLg Qr7 QiN Qa4 Q9s QBR QyA QaX QCm QCp.
Import words.
Import QkN QuA Q4T QAf Qkn QbP QKL Qr7 Qbe.




Theorem YfUe input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YL6 start ->YgD start ->forall s,reached QG.entry_call start Yca s ->
YlM s ->clock s<>0 ->YSI start s.
Proof.
intros D start Prefix Sites s Hit(w&G&NZ)Tick.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YgW start M(Yae _ _ _ D)(YgY _(proj1 M)Sites))as[U P].
destruct(YcCp QG.entry_call start 0 1 ltac:(lia)U P)as(U1&P1).
destruct(YWw start s(proj1 M)Hit)as(h&At&Past).
apply(Prefix 0 U1 P1 h s At Past);[|lia].
unfold Yao;rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;contradiction.
- apply N.eqb_neq in Tick;now rewrite Tick.
Qed.
End QbDc.

Module QEm.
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
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QeZ Qwj Qap QbI QaE QaF QFh QFt Qf4.
Local Opaque evaluate Yi.
Definition YfUf {F}(s:state 64 F)e:Prop:=match e with
|opcode_failed b _ _=>exists pc z,let at_call:=Ybm(Ya5 s)pc in
eval s(Yba(strlit "ev")0)=Some pc/\
evaluate(dispatcher,Ya0 at_call(w2w b))=(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),z)
|_=>True end.

Import Qc4.
Theorem YfUg {F}(s t:state 64 F)e k ev rec:
mapped s ->Ybh s ->YH ev ->w2n rec+104<=w2n ev ->
YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
evaluate(YV,s)=(None,t) ->source_work YI YV s=Some k ->
YsU s t e ->~YbS s t k ->
YfUf s e \/spendable t ev=0.
Proof.
intros M Em Fr Gap Et Rt Run Work Event Placed.
destruct e as[j|b j|b j h];try(left;exact I).
destruct Event as(pc&z&exn&Pc&Fetch&Grade&Fail&_).
destruct(YnJ s t k(proj1 M)Run Work)as[Clean|(pc' &u&byte&n&Pc' &Fetch' &Call&W&End&Cost)].
{ contradiction. }
rewrite Pc in Pc';injection Pc' as<-.
set(at_call:=Ybm(Ya5 s)pc)in*.
rewrite Fetch in Fetch';injection Fetch' as B.
destruct(Yhj at_call u _ n(proj1 M)Fetch Call W)as(y&price&G& [(rv&Ret&_)|(ex&m&Raised&Handler&_)]).
- rewrite Fail in Ret;discriminate.
- rewrite Fail in Raised;injection Raised as<- <-.
set(en:=Ya0 at_call(w2w b))in Fail.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Fail(M:mapped en)).
assert(Ez:Ybh z)by exact(Ytf _ _ _ _(strlit "evm_empty") (Em:Ybh en)Fail).
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yhs caught u exn(proj1 Mz)Err Handler)as(err&ls&fin&rv& -> &Slot&Body&Out).
destruct(bool_decide(err=n2w 1))eqn:Mode.
{ apply bool_decide_spec in Mode;subst err;left;exists pc,z;split;assumption. }
right;set(inner:=set_locals ls(dec_clock caught))in*.
assert(C:code inner=Yi)by exact(proj1 Mz).
pose proof(YbG _ _(Ybx(strlit "ev")2)_(f_equal fst Yay8)inner fin _ C Body)as Ev.
pose proof(YbG _ _(Ybx(strlit "cur_cont")2)_(f_equal snd Yay8)inner fin _ C Body)as Cur.
pose proof(f_equal(@globals 64 F)(eq_trans End Out))as Gf;change(globals t=globals fin)in Gf.
unfold YF in Et;rewrite<-Gf in Ev,Cur;rewrite Et in Ev;rewrite Rt in Cur;symmetry in Ev,Cur.
destruct Ez as(empty&Empty).
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs inner(ev+n2w i)%w).
{ intros i In;apply(Ycf _ _ _(Mz:mapped inner)Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yj inner ev 64)as[reg]eqn:R;destruct(Yj inner ev 192)as[spill]eqn:S;destruct(Yj inner ev 184)as[spent]eqn:P.
pose proof(YeI inner ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(YeI inner ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
pose proof(YahE inner fin ev rec empty err reg spill spent rv C Ev Cur Empty Gap Room Slot Left Debt P(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body)as Result.
pose proof(Yaxu inner fin ev rec empty err reg spill spent rv C Ev Cur Empty Gap Room Slot Left Debt P(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body)as Clear.
unfold YahD in Result;rewrite Mode in Result;destruct Result as[Zero _].
change(spendable(Yl t)ev=0);rewrite End,Out;change(spendable fin ev=0).
unfold spendable,Qba.Ybi;rewrite Zero,Clear;reflexivity.
Qed.
End QEm.

Module Q4W.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN Qaf QJ Qax Qdk QjD QZz QaKA QbH QmA QG.

Import finite_map.
Import ffi.
Import Ast.
Import Qbm QEm QaX QaJ Qb4 Qep Qak Qc4 QFh Qj8.
Open Scope N_scope.
Definition YfUh(f:funname):=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"execute_block";"main";"op_dispatch";"op_revert";"process_checked_system_transaction";
"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";
"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";"verify_stateless_new_payload"])).

Example revert_callers_closed:forallb(YaG YbQh YfUh)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Definition YfUi(i:nat):=let b:=N.of_nat i in(b=?253) ||
match Ygc(n2w b)dispatcher with Some(_,Some p)=>excludes_site YbQh YfUh p|_=>false end.

Example hard_fault_routes:forallb YfUi Yzz=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi dispatcher evaluate.
Theorem YfUj {F}(s t:state 64 F)(b:word 8):
code s=Yi ->evaluate(dispatcher,Ya0 s(w2w b))=(Some(Exception(strlit "EvmErr")(ValWord(n2w 1))),t) ->
w2n b=253.
Proof.
intros C Run;pose proof(w2n_lt b)as B;change(w2n b<256)in B.
pose proof hard_fault_routes as All;apply forallb_forall with(x:=N.to_nat(w2n b))in All;[|apply List.in_seq;lia].
unfold YfUi in All;rewrite N2Nat.id in All;apply orb_true_iff in All as[Eq|Leaf];[now apply N.eqb_eq|].
change(w2w b:word 64)with(n2w(w2n b):word 64)in Run.
destruct(Ygc(n2w(w2n b))dispatcher)as[[n[p|]]|]eqn:R in Leaf;try discriminate Leaf.
set(en:=Ya0 s(n2w(w2n b)))in*.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Route&_);rewrite Route in Run.
destruct(YcCr(strlit "EvmErr")(ValWord(n2w 1))(p,en)t Run)as(label&a&u&At& -> &Value).
pose proof(YaT YbQh YfUh revert_callers_closed p en(Raise(strlit "EvmErr")a)u C Leaf At)as Bad.
change((match a with Const w=>bool_decide(w=n2w 1)|_=>true end)=false)in Bad.
destruct a;try discriminate Bad;cbn[eval]in Value;injection Value as ->;discriminate Bad.
Qed.
End Q4W.

Module QbDd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Import QQ8 Qacr Qcg Qoy QVd QHT Qba Qii QxS Qgw Qgn QKL Qep QaX Qb4 Qdt.
Lemma YfUk {F}(s t:state 64 F)ev item rv:
mapped s ->YH ev ->YF s ev ->Ygq s ev ->Ya s(strlit "item")item ->
evaluate(Yh guestFn_op_swap,s)=(Some(panSem.Return rv),t) ->
spendable t ev+3=spendable s ev.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&Base&Height&_&Size&_&_&Fit&_)Item Run.
rewrite swap_shape in Run.
destruct(YaSy _ _ _ _ _ _ s t rv(proj1 M)(YaTF(n2w 3))Run)
as(v&x&Charge&Tail).
lazymatch type of Charge with evaluate(_,?st)=_=>set(en:=st)in Charge end.
pose proof(YfLj en x ev(n2w 3)v M Fr Ev eq_refl Charge)as Pay.
change(spendable x ev+3=spendable s ev)in Pay.
destruct(YJV en x ev v Ev Charge)as(G&W).
assert(Keep:forall off,off=8 \/off=16 ->Yj x ev off=Yj s ev off).
{ intros off[->| ->];apply W;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(paid:=set_locals(locals s)x)in Tail.
assert(Mx:mapped paid)by exact(YQ _ _ _ _ Charge(M:mapped en)).
assert(V:YF paid ev)by(unfold YF,paid;cbn[set_locals globals];rewrite G;exact Ev).
assert(H:Yj paid ev 16=panSem.Word sp)by exact(eq_trans(Keep 16(or_intror eq_refl))Height).
assert(B:Yj paid ev 8=panSem.Word base)by exact(eq_trans(Keep 8(or_introl eq_refl))Base).
destruct(YLZ _ _ _ _ _ _ _ Tail)as(Guard&Both).
assert(Sp:eval paid(Yba(strlit "ev")16)=Some(ValWord sp))by(apply(YeI paid ev _ _ V);[apply(Ycf _ _ _ Mx Fr);[lia|reflexivity]|exact H]).
assert(It:Ya paid(strlit "item")item)by exact Item.
change(match FLOOKUP(locals paid)(strlit "item")with Some(Val(panSem.Word a))=>match eval paid(Yba(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(ValWord(n2w 0)))in Guard.
rewrite It,Sp in Guard;cbn[ValWord word_cmp]in Guard;rewrite word_lo_w2n in Guard.
destruct(w2n item<?w2n sp)eqn:Less;[apply N.ltb_lt in Less|discriminate Guard].
destruct(Yql _ _ _ _ _ _ Both)as(vs&body&ls&sh&w&y&Args&Look&Swap&End).
cbn[swap_args extra.OPT_MMAP eval]in Args;rewrite It in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Swap with evaluate(_,?st)=_=>set(pos:=st)in Swap end.
destruct(Ye2X pos y ev(n2w 0)item sp base cap w Mx Fr V eq_refl eq_refl H B Fit Size ltac:(change(0<w2n sp);lia)Less Swap)as(Gy&Words).
assert(Same:spendable y ev=spendable x ev).
{ assert(Slots:forall i,i<280 ->Yj y ev i=Yj x ev i).
{ intros i Hi;apply Words;right;rewrite Yq by(destruct Fr as(_&Max&_);change(w2n ev+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia);lia. }
unfold spendable,Qba.Ybi;now rewrite !Slots by lia. }
assert(Cy:code y=Yi)by exact(proj1(YQ _ _ _ _ Swap(Mx:mapped pos))).
destruct(YaSy _ _ _ _ _ _(set_locals(locals paid)y)t rv Cy(proj2 YaT0)End)as(p&z&Advance&Done).
lazymatch type of Advance with evaluate(_,?st)=_=>set(adv:=st)in Advance end.
assert(Vy:YF adv ev)by(change(FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev));rewrite Gy;exact V).
pose proof(YfLk adv z ev p Vy Advance)as Eq.
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;destruct(_<=?_)in Done;[injection Done as _<-|discriminate Done].
change(spendable z ev+3=spendable s ev);change(spendable z ev=spendable y ev)in Eq;lia.
Qed.

Theorem YfUl {F}(s t:state 64 F)b price ev:
144<=w2n b<=159 ->mapped s ->YH ev ->YF s ev ->Ygq s ev ->
YsU s t(opcode_returned b price) ->spendable t ev+3=spendable s ev.
Proof.
intros Range M Fr Ev Stack(pc&z&rv&Pc&Fetch&Work&Run&End).
set(en:=Ya0(Ybm(Ya5 s)pc)(w2w b))in Run.
pose proof(YdCY _ Range)as Leaf;unfold QQ8.routed_leaf in Leaf.
destruct(Ygc _ _)as[[cost[p|]]|]eqn:R;try discriminate Leaf;injection Leaf as ->.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Route&_);rewrite Route in Run.
destruct(YdCc _ en z rv Range(proj1 M)eq_refl Run)as(v&u&Body&Eq).
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Item:Ya entry(strlit "item")(n2w(w2n b-143)))by(unfold entry,YdCa,Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YfUk entry u ev _ v M Fr Ev Stack Item Body)as Pay.
change(spendable(Yl t)ev+3=spendable s ev);rewrite End;change(spendable z ev+3=spendable s ev).
unfold spendable,Qba.Ybi,Yj;rewrite(f_equal fst Eq:memory z=memory u);exact Pay.
Qed.
End QbDd.

Module QQT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qeo QeF QRR Qkf Qj8.
Definition YfUm:=List.map N.of_nat
(List.filter(fun i=>negb(YpZ(N.of_nat i)))Yzz).
Example remaining_bank_bytes_checked:YfUm=
[4;5;6;7;8;9;32;49;53;55;57;59;60;62;63;64;71;74;81;82;83;84;85;86;87;92;93;94;
160;161;162;163;164;240;241;242;243;244;245;250;253;255].
Proof. vm_compute;reflexivity. Qed.
End QQT.

Module QbDe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qeo QeF QRR Qkf QQT.

 
Lemma YfUn(f:N->bool)(l:list nat)i:In i l ->
f(N.of_nat i)=negb(existsb(N.eqb(N.of_nat i)) (List.map N.of_nat(List.filter(fun j=>negb(f(N.of_nat j)))l))).
Proof.
intros Inside.
destruct(existsb _ _)eqn:E.
- apply existsb_exists in E as(x&X&Equal).
apply N.eqb_eq in Equal;subst x.
apply in_map_iff in X as(j&Same&J).
apply Nat2N.inj in Same;subst j.
apply filter_In in J as(_&No);now apply Bool.negb_true_iff in No.
- destruct(f _)eqn:B;[reflexivity|exfalso].
assert(Yes:existsb(N.eqb(N.of_nat i)) (List.map N.of_nat(List.filter(fun j=>negb(f(N.of_nat j)))l))=true).
{ apply existsb_exists;exists(N.of_nat i);split;[|apply N.eqb_refl].
apply in_map;apply filter_In;split;[exact Inside|now rewrite B]. }
rewrite Yes in E;discriminate E.
Qed.
Import Qj8.
Import lemmas.
Import QFh QCm QCp QaFg QFt.
Definition YfUo i:=let b:word 8:=n2w(N.of_nat i)in
negb(Yaxi b|| (N.of_nat i=?0) || (N.of_nat i=?91) ||YbtS b||Ybsj b||YbtA b) &&
YpZ(N.of_nat i).
Definition YfUp:=map N.of_nat(filter YfUo Yzz).
Example local_return_bytes_exact:YfUp=[10;73;128;129;130;131;132;133;134;135;136;137;138;139;140;141;142;143;144;145;146;147;148;149;150;151;152;153;154;155;156;157;158;159;230;231;232].
Proof.
unfold YfUp.
rewrite(filter_ext_in YfUo
(fun i=>let b:word 8:=n2w(N.of_nat i)in
negb(Yaxi b|| (N.of_nat i=?0) || (N.of_nat i=?91) ||YbtS b||Ybsj b||YbtA b) &&
negb(existsb(N.eqb(N.of_nat i))YfUm))Yzz).
- rewrite remaining_bank_bytes_checked;vm_compute;reflexivity.
- intros i Hit;unfold YfUo;exact(f_equal(andb _) (YfUn YpZ Yzz i Hit)).
Qed.

Lemma YfUq(f:nat->bool)(x:N):x<256 ->f(N.to_nat x)=true ->
In x(map N.of_nat(filter f Yzz)).
Proof.
intros B H;apply in_map_iff;exists(N.to_nat x);split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;lia|exact H].
Qed.

Theorem YfUr {F}(s t:state 64 F)b price k:
YsU s t(opcode_returned b price) ->YTl(opcode_returned b price) ->
YbtA b=false ->YbtS b=false ->~QFh.YfFp s t k ->
In(w2n b)YfUp.
Proof.
intros(pc&z&v&Pc&Fetch&_) (NoPay&Direct&NotStop&NotJump)NoPush NoImm Placed.
assert(B:w2n b<256)by exact(w2n_lt b).
assert(Ext:YpZ(w2n b)=true)by(destruct(YpZ(w2n b))eqn:C;[reflexivity|exfalso;apply Placed;right;exists pc,b;auto]).
assert(Ne:forall n,w2n b=n ->b=n2w n)by(intros n<-;symmetry;apply n2w_w2n).
assert(Z:(w2n b=?0)=false)by(apply N.eqb_neq;intro Eq;exact(NotStop(Ne _ Eq))).
assert(J:(w2n b=?91)=false)by(apply N.eqb_neq;intro Eq;exact(NotJump(Ne _ Eq))).
refine(YfUq YfUo(w2n b)B _).
unfold YfUo;rewrite N2Nat.id,n2w_w2n,Direct,Z,J,NoImm,NoPay,NoPush,Ext;reflexivity.
Qed.
End QbDe.

Module QbDf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qeo QeF QRR Qkf Qj8 QbDe.
Definition YfUs:=filter(fun b=>(b<?144)||(159<?b))YfUp.
Example unpaid_local_returns_checked:YfUs=
[10;73;128;129;130;131;132;133;134;135;136;137;138;139;140;141;142;143;230;231;232].
Proof. unfold YfUs;rewrite local_return_bytes_exact;reflexivity. Qed.
Lemma YfUt b:In b YfUp ->~(144<=b<=159) ->In b YfUs.
Proof. intros Member Other;apply filter_In;split;[exact Member|];apply orb_true_iff;destruct(N.lt_ge_cases b 144);[left|right];apply N.ltb_lt;lia. Qed.
End QbDf.

Module QbDg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qeo QeF QRR Qkf Qj8 QbDe QRi QbDf.
Definition YfUu b:=match YfLs 2(n2w b)with Some w=>w2n w=?0|None=>true end.
Definition YfUv:=filter YfUu YfUs.
Example remaining_local_debits_checked:YfUv=[10;73;231;232].
Proof. unfold YfUv;rewrite unpaid_local_returns_checked;vm_compute;reflexivity. Qed.
End QbDg.

Module QbDh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ.
Import Qoy QBl Qgl Qcg Qbu Qd4 ProtectedGlobal QbF.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y2M)YP5=true.
Proof. vm_compute;reflexivity. Qed.
Import QEo QbCP Qgn Qba QjR QeV Qkw Qak Qii Qap Qa6 Qgw QaFW QxS QaX Qb4 Qep Qdt.
Import Qaw LinRel QVd QCY.
Import lemmas.
Definition YfUw:=match Yh guestFn_op_exp with DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q)))=>q|_=>panLang.Skip end.
Example exp_suffix_neutral:Yef(effect_function Yzb 6)YfUw=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfUx {F}(s t:state 64 F)rv:
evaluate(Yh guestFn_u256_byte_length,s)=(Some(panSem.Return rv),t) ->
exists nb,rv=ValWord nb/\w2n nb<2305843009213693952.
Proof.
intros Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&body&ls&sh&v&u&z&_&_&_&Tail&_).
lazymatch type of Tail with evaluate(panLang.Return ?a,?st)=_=>set(last:=st)in Tail end.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
lazymatch type of Tail with context[eval last ?expr]=>destruct(eval last expr)eqn:Read in Tail end;[destruct(_<=?_)in Tail|];try discriminate Tail;injection Tail as ->_.
destruct(YeRS last _(n2w 3)_ ltac:(change(3<64);lia)Read)as(w&_& ->).
exists(word_lsr w 3);split;[reflexivity|rewrite w2n_lsr;change(w2n w/8<2305843009213693952);apply N.div_lt_upper_bound;[lia|exact(w2n_lt w)]].
Qed.
Lemma YfUy(nb:word 64):w2n nb<2305843009213693952 ->
0<w2n(n2w(10+50*w2n nb):word 64).
Proof.
intros Bound;rewrite w2n_n2w;change(0<(10+50*w2n nb)mod 18446744073709551616).
pose proof(N.div_mod(10+50*w2n nb)18446744073709551616 ltac:(discriminate))as Split.
set(k:=(10+50*w2n nb)/18446744073709551616)in*.
destruct(N.eq_dec((10+50*w2n nb)mod 18446744073709551616)0)as[Zero|Pos];[|lia].
rewrite Zero in Split;assert(k<=6)by lia.
assert(k=0 \/k=1 \/k=2 \/k=3 \/k=4 \/k=5 \/k=6)by lia;destruct H0 as[->|[->|[->|[->|[->|[->| ->]]]]]];lia.
Qed.
End QbDh.

Module QbDi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ.
Import Qoy QBl Qgl Qcg Qbu Qd4 ProtectedGlobal QbF.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y2M)YP5=true.
Proof. vm_compute;reflexivity. Qed.
Import QEo QbCP QVd Qgn Qba QjR QeV Qkw QCY Qak Qii Qap Qa6 Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD.
Import lemmas.
Import Qbg QbCR QbDh QcD.
Import asm.
Import extra.
Definition YfUz:exp 64:=Op Add[panLang.Const(n2w 10);Panop Mul[panLang.Const(n2w 50);Var Local(strlit "nb")]].
Lemma YfV0 {F}(s:state 64 F)nb:
Ya s(strlit "nb")nb ->eval s YfUz=Some(ValWord(n2w(10+50*w2n nb))).
Proof.
intros Nb;cbn[YfUz eval extra.OPT_MMAP];rewrite Nb.
change(Some(ValWord(n2w 10+((n2w 50*nb)+n2w 0))%w)=Some(ValWord(n2w(10+50*w2n nb)))).
rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n nb)at 1;rewrite word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma YfV1 {F}(s:state 64 F)a fee tail:
eval s a=Some(ValWord fee) ->
evaluate(Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[a])tail,s)=evaluate(YaTD(strlit "charge_gas")fee tail,s).
Proof.
intro A;unfold YaTD;rewrite !(evaluate_eqn(Seq _ _));cbn[evaluate_body].
rewrite !(evaluate_eqn(panLang.Call _ _ _));cbn[evaluate_body extra.OPT_MMAP eval];rewrite A;reflexivity.
Qed.
Theorem YfV2 {F}(s t:state 64 F)ev rec rv:
mapped s ->YH ev ->Ya3 s ev rec ->
evaluate(Yh guestFn_op_exp,s)=(Some(panSem.Return rv),t) ->
spendable t ev+1<=spendable s ev.
Proof.
intros M Fr Stack Run.
destruct(YfLz _ _ _ s t ev rec rv M Fr Stack Run)as(x&z&Mx&Sx&Before&After&Rest).
destruct(YfLz _ _ _ x z ev rec rv Mx Fr Sx Rest)as(y&u&My&Sy&By&Au&Code).
destruct(Ya8 _ _ _ _ _ _ _ _ Code)as(vs&body&ls&sh&v&mid&last&Args&Look&Length&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_byte_length,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 My)Fn Look)as ->.
set(en:=set_locals ls(dec_clock y))in Length.
destruct(YfUx en mid v Length)as(nb& -> &Small).
rewrite(proj1 My)in Look.
pose proof(YbQ 5(strlit "u256_byte_length")eq_refl vs _ ls sh Look en mid _(proj1 My)Length)as Eq.
set(paid:=set_var(strlit "nb")(ValWord nb)(set_locals(locals y)mid))in Tail.
assert(Nb:Ya paid(strlit "nb")nb)by apply Qbf.YaS.
assert(EqP:Yy paid=Yy y)by exact Eq.
assert(Sp:Ya3 paid ev rec)by exact(YhZ y paid ev rec EqP Sy).
assert(Mp:mapped paid)by exact(YQ _ en _ _ Length My).
change(evaluate(Seq(panLang.Call(Some(None,None))(strlit "charge_gas")[YfUz])YfUw,paid)=(Some(panSem.Return rv),last))in Tail.
rewrite(YfV1 paid YfUz _ YfUw(YfV0 paid nb Nb))in Tail.
pose proof(YfLw 6 _ YfUw paid last ev rec rv exp_suffix_neutral Mp Fr Sp Tail)as Pay.
assert(Same:spendable paid ev=spendable y ev)by(unfold spendable,Qba.Ybi,Yj;rewrite(f_equal fst EqP:memory paid=memory y);reflexivity).
change(spendable last ev=spendable z ev)in Au.
pose proof(YfUy nb Small);lia.
Qed.

Example exp_route:routed_leaf 10=Some(Yld(strlit "op_exp")) /\
lookup_code Yi(strlit "op_exp")(@nil(panSem.v 64))=Some(Yh guestFn_op_exp,(FEMPTY,One)).
Proof. split;[vm_compute;reflexivity|]. unfold lookup_code.
assert(Fn:FLOOKUP Yi(strlit "op_exp")=Some([],(Yh guestFn_op_exp,One)))by(vm_compute;reflexivity).
rewrite Fn;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem YfV3 {F}(s t:state 64 F)b price ev rec:
w2n b=10 ->mapped s ->YH ev ->Ya3 s ev rec ->YsU s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof. intros Byte;apply(YfM2(strlit "op_exp")(Yh guestFn_op_exp)b price s t 1 ev rec);
[rewrite Byte;exact(proj1 exp_route)|exact(proj2 exp_route)|intros;now apply(YfV2 _ _ _ rec rv)]. Qed.
End QbDi.

Module QbDj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qj7 Qd4 Qcg Qac Qag QQ QG Qbg Qaf QT QN Qap QZ QY QbF QaF QdL Qbq QaU QeF Qe2 Qeo Qb4 QU Qam QJ Qsg Qaql Qaqo Qaqn Qaqu Qaqq Qaqt Qaqs Qaqr Qaqp Qaqm Q5L QII Qbm Qfa QaJ QGQ Qacq Qdy Qak QiV QaD Qc0 Qao QFt QbD Qaqw Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgw QRi QCY QHT Qym QCs Qgn Qba QbCR QQ8 Qep QbCS QbDg QbDi.
Theorem YfV4 {F}(s t:state 64 F)b price ev rec:
In(w2n b)YfUv ->mapped s ->YH ev ->Ya3 s ev rec ->
YsU s t(opcode_returned b price) ->spendable t ev<spendable s ev.
Proof.
rewrite remaining_local_debits_checked;intros[A|[A|[A|[A|[]]]]]M Fr St E.
- pose proof(YfV3 s t b price ev rec(eq_sym A)M Fr St E);lia.
- pose proof(YfM3 s t b price ev rec(eq_sym A)M Fr St E);lia.
- pose proof(YfM8 false s t b price ev rec(eq_sym A)M Fr St E);lia.
- pose proof(YfM8 true s t b price ev rec(eq_sym A)M Fr St E);lia.
Qed.
End QbDj.

Module QbDk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq QadB QadC QadD QdP QUx Qbx Qax QaAD QbU Q6j QVC Qaqx QEo Qcg Qoy QtM Qqx Qj8 QgA Qro Qqm QXx Qbg Qde QRi QbCR QbCS QCY QtZ QQ8 QXS Qgw Qep Qgn QVd Qba QbCN.
Definition YfV5 c:=match jump_body c with DecCall _ _ _ _ q=>if c then match q with DecCall _ _ _ _ z=>z|_=>panLang.Skip end else q|_=>panLang.Skip end.
Definition YfV6 c:=match YfV5 c with Seq _ q=>q|_=>panLang.Skip end.
Definition YfV7(c:bool):word 64:=if c then n2w 10 else n2w 8.
Example jump_after_checked c:YeR(fun q=>jump_dest_write q||Yef(effect_function Yzb 2)q)
(arithmetic_reader 5)(YfV6 c)=true.
Proof. destruct c;vm_compute;reflexivity. Qed.

Lemma YfV8 {F} c(origin x u:state 64 F)ev rec v:
mapped origin ->reached(jump_body c)origin(YfV6 c)x ->YH ev ->Ya3 x ev rec ->
evaluate(YfV6 c,x)=(Some(panSem.Return v),u) ->spendable u ev=spendable x ev.
Proof.
intros M At Fr St Run.
set(P:=@YfM4 F ev rec(spendable x ev)).
assert(T:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t)by(intros s t Eq _ _;exact(YfM5 s t _ _ _ Eq)).
assert(L:forall q,jump_dest_write(q)||Yef(effect_function Yzb 2)q=true ->YdW(jump_body c)origin P q).
{ intros q Check s r t Visit Live E Flow;apply orb_true_iff in Check as[Ch|Neutral].
- pose proof(jump_mark_shape q Ch)as ->;destruct Live as((V&Cur&Empty&Stack) &Bal).
pose proof(YdDR jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body c)FEMPTY(jump_scoped_dest c)origin s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)Visit Ch)as Width.
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YLh _ _ s t r(ev+n2w 0)%w 8(Ydx s _ ev 0 V)ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros y Read;destruct(Width y Read)as(w& ->);cbn;lia)E)as(G&Keep).
assert(W:forall i,8<=i<=232 ->Yj t ev i=Yj s ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
split;[unfold Ya3,YF,Ybh in*;rewrite G|unfold spendable,Qba.Ybi;rewrite !W by lia;exact Bal].
split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !W by lia;now rewrite G.
- destruct Live as(S&B);destruct(YfLm q s t ev rec 2 r Neutral(path_mapped _ _ _ _ M Visit)Fr S E Flow)as(A&C);split;[exact A|congruence]. }
assert(R:forall site f args,arithmetic_reader 5 f=true ->YN site f args ->YcE(jump_body c)origin P site f args).
{ intros site f args Read Here s body ls rt r z Visit Live Enter E Flow.
destruct Enter as(vs&A&Look&_);pose proof(path_mapped _ _ _ _ M Visit)as Ms;rewrite(proj1 Ms)in Look.
exact(YfM5 s z _ _ _(YbQ 5 f Read vs body ls rt Look(set_locals ls(dec_clock s))z r(proj1 Ms)E)Live). }
exact(proj2(YdDT _ origin P T _ L _ R M _(jump_after_checked c)x _ u At(conj St eq_refl)Run I)).
Qed.

Lemma YfV9 {F} c(s t:state 64 F)ev rec rv:
mapped s ->YH ev ->Ya3 s ev rec ->
evaluate(jump_body c,s)=(Some(panSem.Return rv),t) ->spendable t ev+w2n(YfV7 c)=spendable s ev.
Proof.
intros M Fr St E;destruct c.
- set(fee:=YaTD(strlit "charge_gas")(YfV7 true)(YfV6 true)).
set(cond:=DecCall(strlit "cond")(Comb[One;One;One;One])(strlit "stack_pop")[]fee).
change(evaluate(DecCall(strlit "dest")(Comb[One;One;One;One])(strlit "stack_pop")[]cond,s)=(Some(panSem.Return rv),t))in E.
destruct(YfLy(jump_body true)s _ _ cond s t ev rec rv(reached_root _ _)M Fr St E)as(x&z&Mx&Sx&Bs&Bt&At&Body).
destruct(YfLy _ s _ _ fee x z ev rec rv At Mx Fr Sx Body)as(y&u&My&Sy&By&Bu&Ay&Run).
rewrite<-Bs,<-Bt,<-By,<-Bu;refine(YfLu(jump_body true)s(YfV7 true) (YfV6 true)y u ev rec rv _ Ay My Fr Sy Run).
intros before after v Reach _ Fm Stack End;exact(YfV8 true s before after ev rec v M Reach Fm Stack End).
- set(fee:=YaTD(strlit "charge_gas")(YfV7 false)(YfV6 false)).
change(evaluate(DecCall(strlit "dest")(Comb[One;One;One;One])(strlit "stack_pop")[]fee,s)=(Some(panSem.Return rv),t))in E.
destruct(YfLy(jump_body false)s _ _ fee s t ev rec rv(reached_root _ _)M Fr St E)as(x&z&Mx&Sx&Bs&Bt&At&Body).
rewrite<-Bs,<-Bt;refine(YfLu(jump_body false)s(YfV7 false) (YfV6 false)x z ev rec rv _ At Mx Fr Sx Body).
intros before after v Reach _ Fm Stack End;exact(YfV8 false s before after ev rec v M Reach Fm Stack End).
Qed.
Theorem YfVA {F} c(s t:state 64 F)(b:word 8)price ev rec:
w2n b=YFl c ->mapped s ->YH ev ->Ya3 s ev rec ->YsU s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros Byte;destruct(Ye3j c)as((cost&Route) &Fn).
apply(YfM2(Ye3i c)(jump_body c)b price s t 1 ev rec);[rewrite Byte;destruct c;vm_compute;reflexivity|exact Fn|].
intros x u rv M Fr S E;pose proof(YfV9 c x u ev rec rv M Fr S E)as Pay;destruct c;[change(w2n(YfV7 true))with 10 in Pay|change(w2n(YfV7 false))with 8 in Pay];lia.
Qed.
End QbDk.

Module Q2p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QHT QO6 QuA Q4T QAf Qkn QKL Qr7 Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj.
Definition YfVB {F}(s t:state 64 F)ev rec:=
YcBX(memory t)(ev,rec) <? YcBX(memory s)(ev,rec).

Lemma YfVC {F}(s:state 64 F)ev rec:
YcBX(memory s)(ev,rec)=YGA s(ev,rec).
Proof. unfold YcBX,YGA,Yhd;now rewrite !YcBZ. Qed.

Theorem YfVD {F}(s t:state 64 F)ev rec tail origin stack d n:
nested_frames origin stack((ev,rec)::tail) ->YaK s ev rec tail ->
YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
Yeb s t ev rec ->YfVB s t ev rec=true ->
Yze d s=Some n ->exists depth,YcBo depth t n=true.
Proof.
intros Nest(Es&Rs&Spill)Et Rt Obs Drop Input.
destruct(YaM _ _ _ Nest)as((_&Gap&_) &_).
assert(High:YVG tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>
destruct(YaM _ _ _ Old)as(G&_);exact(YbTx parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Ygz t tail=Ygz s tail).
{ apply(Y6o s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Ypy s t ev rec _ _ Spill(proj1(YpO _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Ygz s((ev,rec)::tail)).
{ apply(YJr s);[apply Y1N;exists d;exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(P:Yft t(Ygz t((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
destruct(proj1(Y1N _ _)P)as(depth&Value).
exists depth;unfold YcBo;rewrite Value,N;apply N.ltb_lt.
change(YGA t(ev,rec)+Ygz t tail<YGA s(ev,rec)+Ygz s tail).
unfold YfVB in Drop;rewrite !YfVC in Drop;apply N.ltb_lt in Drop;lia.
Qed.
Definition Y0Z {F}(s t:state 64 F)ev rec e:=
(spendable t ev<? spendable s ev) ||
((spendable t ev<=? spendable s ev) &&
match e with opcode_failed _ _ _=>true|_=>Yhd t ev rec=? 0 end).

Lemma YfVE {F}(t:state 64 F)ev rec:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
YRL t ->Yhd t ev rec=0.
Proof.
intros R D;unfold YRL,Yba in D;cbn[eval]in D;rewrite(Ydx t _ _ 32 R)in D.
cbn[ValWord mem_load mem_load_f is_wf_shape]in D;destruct(classical_dec _)in D;[|discriminate D].
destruct(memory t(rec+n2w 32)%w)as[w]eqn:W;injection D as ->;unfold Yhd,Ybi,Yj;rewrite W;reflexivity.
Qed.

Lemma YfVF {F}(s t:state 64 F)ev rec e:
Yhd s ev rec=1 ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
YsU s t e ->Y0Z s t ev rec e=true ->YfVB s t ev rec=true.
Proof.
intros On Cur Step Price.
assert(Bit:Yhd t ev rec<=1)by(unfold Yhd;destruct(_&&_)%bool;lia).
unfold YfVB;rewrite !YfVC;apply N.ltb_lt.
change(spendable t ev+1+Yhd t ev rec<spendable s ev+1+Yhd s ev rec);rewrite On.
apply orb_true_iff in Price as[Less|H];[apply N.ltb_lt in Less;lia|].
apply andb_true_iff in H as(Le&Flag);apply N.leb_le in Le;destruct e as[k|b j|b j h].
- apply N.eqb_eq in Flag;lia.
- apply N.eqb_eq in Flag;lia.
- destruct Step as(pc&z&ex&_&_&_&_&Stop&_);rewrite(YfVE t ev rec Cur Stop);lia.
Qed.
Import QSk QKI QbCW QLn Qj8 QxX QbDk QtZ.

Lemma YfVG {F}(s t:state 64 F)b q k:
YsU s t(opcode_returned b q) ->YfFp s t k ->~YfLf s t k ->
w2n b=86 \/w2n b=87.
Proof.
intros(pc&z&rv&P&B&_) [C|(p&byte&P2&B2&X)]Outside;[exfalso;apply Outside;now left|].
destruct(N.eq_dec(w2n b)86);auto;destruct(N.eq_dec(w2n b)87);auto.
exfalso;apply Outside;right;exists pc,b;rewrite<-(Ykv s p pc byte b P2 P B2 B)in*;auto.
Qed.




Theorem YfVH input ctxt s0 k s t e d n j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YL6 start ->YgD start ->reached QG.entry_call start Yca s ->
mapped s ->YlM s ->clock s<>0 ->
evaluate(YV,dec_clock s)=(None,t) ->YsU(dec_clock s)t e ->
YTl e ->YTw e=false ->YS7 e=false ->
Yze d s=Some n ->source_work YI YV(dec_clock s)=Some j ->
~YfUZ(dec_clock s)t j ->exists depth,YcBo depth t n=true.
Proof.
intros D start Banks Sites At M On Tick Run Event Need Push Immediate Input Work Outside.
assert(NC:~YbS(dec_clock s)t j)by(intro C;apply Outside;now left).
destruct(YfFz _ _(YfUe input ctxt s0 k D Banks Sites s At On Tick))
as(ev&rec&tail&origin&stack&Live&Nest&Spill&_).
pose proof Live as((Es&Rs&_) &_).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YgW start M0 Base(YgY _(proj1 M0)Sites))as(U&P).
pose proof(Ymq start s Yca 0 M0 Base U P eq_refl At(N.le_0_l _))as Arena.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Iter:reached QG.entry_call start YV(dec_clock s)).
{ destruct On as(w&Guard&Pos);exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard Pos Tick)). }
assert(Obs:Ydw(dec_clock s)t ev rec).
{ destruct(classic(YfUY(dec_clock s)))as[Fetch|Off].
{ destruct(YfUa input ctxt s0 k _ t ev rec j D Iter M Fr Gap Live Run Work Fetch)as[C|B];[contradiction|exact B]. }
assert(NoJumpRest:~YfLf(dec_clock s)t j)by(intro J;apply Outside;right;auto).
destruct(classic(YfFp(dec_clock s)t j))as[U0|U0].
- destruct(YfLg(dec_clock s)t ev rec j M Fr Gap Live Run Work U0);congruence.
- destruct(YfFq(dec_clock s)t ev rec j M Fr Gap Live Arena Run Work)as[Bad|Placed];[contradiction|exact Placed]. }
destruct Obs as(Next&Watch).
destruct Next as((Et&Rt&_) &_).
destruct(YHZ(dec_clock s)t j Run Work)as[Finish|Ready];[contradiction|].
assert(Em:Ybh s)by exact(YeE input ctxt s0 k _ _ s(strlit "evm_empty")D At ltac:(cbn;auto)).
assert(Pay:Y0Z(dec_clock s)t ev rec e=true).
{ destruct e as[q|b q|b q h].
- exfalso;apply NC;exact(YD3(dec_clock s)t j q(proj1 M)Run Work Event).
- destruct(classic(In(w2n b)YfUX))as[Member|No].
{ unfold Y0Z;apply orb_true_iff;left;apply N.ltb_lt;destruct Member as[Byte|[Byte|Member]].
- pose proof(YfUG input ctxt s0 k b q _ t j ev rec D Iter Run Work NC(eq_sym Byte)Fr(proj1 Live)Event);lia.
- pose proof(YfMe input ctxt s0 k b q _ t j ev rec D Iter Run Work NC(eq_sym Byte)Fr(proj1 Live)Event);lia.
- pose proof(YfMa input ctxt s0 k b q _ t j ev rec D Iter Run Work NC Member Fr(proj1 Live)Event);lia. }
assert(NoJumpRest:~YfLf(dec_clock s)t j).
{ intro J;apply Outside;right;split;[exact J|];intros(p&byte&P0&B0&Yes);apply No.
destruct Event as(pc&z&rv&Pc&B&_);rewrite(Ykv(dec_clock s)pc p b byte Pc P0 B B0);exact Yes. }
destruct(classic(YfFp(dec_clock s)t j))as[Unplaced|H].
{ destruct(YfVG _ _ _ _ _ Event Unplaced NoJumpRest)as[B|B];
unfold Y0Z;apply orb_true_iff;left;apply N.ltb_lt;
first[pose proof(YfVA false(dec_clock s)t b q ev rec B M Fr(proj1 Live)Event)as PayJump;lia|
pose proof(YfVA true(dec_clock s)t b q ev rec B M Fr(proj1 Live)Event)as PayJump;lia]. }
destruct(classic(144<=w2n b<=159))as[Range|OtherByte].
+pose proof(YfUl(dec_clock s)t b q ev Range M Fr Es(proj2(proj2(proj2(proj1 Live))))Event)as Debit.
unfold Y0Z;apply orb_true_iff;left;apply N.ltb_lt;lia.
+pose proof(YfUr(dec_clock s)t b q j Event Need Push Immediate H)as Member.
pose proof(YfUt _ Member OtherByte)as Unpaid.
destruct(YfUu(w2n b))eqn:Test.
*assert(InList:In(w2n b)YfUv)by(apply filter_In;split;[exact Unpaid|exact Test]).
unfold Y0Z;apply orb_true_iff;left;apply N.ltb_lt;exact(YfV4(dec_clock s)t b q ev rec InList M Fr(proj1 Live)Event).
*unfold YfUu in Test;rewrite n2w_w2n in Test;destruct(YfLs 2 b)as[fee|]eqn:Q;[|discriminate Test].
apply N.eqb_neq in Test;pose proof(YfLx 2 b q fee(dec_clock s)t ev rec Q M Fr(proj1 Live)Event)as Debit.
unfold Y0Z;apply orb_true_iff;left;apply N.ltb_lt;lia.
- destruct(YfUg(dec_clock s)t(opcode_failed b q h)j ev rec M Em Fr Gap Et Rt Run Work Event NC)as[Keep|Burn].
+exfalso;destruct Event as(pc&z&ex&Pc&Fetch&_);destruct Keep as(p&u&P0&Raise).
rewrite Pc in P0;injection P0 as<-;pose proof(YfUj(Ybm(Ya5(dec_clock s))pc)_ b(proj1 M)Raise)as Revert.
apply Outside;right;split.
*right;exists pc,b;split;[exact Pc|split;[exact Fetch|]];rewrite Revert;repeat split;discriminate||reflexivity.
*intros(p&byte&Pc0&B0&Yes);rewrite<-(Ykv(dec_clock s)pc p b byte Pc Pc0 Fetch B0),Revert in Yes;cbn in Yes;intuition discriminate.
+unfold Y0Z;apply orb_true_iff;right;apply andb_true_iff;split;[apply N.leb_le;rewrite Burn;lia|reflexivity]. }
pose proof(YfVF(dec_clock s)t ev rec e(Ready ev rec Es Rs)Rt Event Pay)as Drop.
exact(YfVD(dec_clock s)t ev rec tail origin stack d n Nest(conj Es(conj Rs Spill))Et Rt Watch Drop Input).
Qed.
End Q2p.

Module QbDl.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QG QN QQ QJ QaJ Qde Qcn Qcz Qav Qax Qiq QfM QbJ Qbl QT.
Open Scope N_scope.
Definition YfVI(p:prog 64):=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "op_dispatch")
|_=>false end.
Example dispatch_external:forallb(YaG YfVI YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_after_init:forallb(YaG YfVI Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbDl.

Module QUf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ.
Import Qoy QBl Qgl Qcg Qbu Qd4 ProtectedGlobal QbF.
Import QEo QbCP QVd Qgn Qba QjR Qkw Qak Qii Qap Qa6 Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg.

Import QbCb QbM Qav Qa8v QcA Qbz QCY QnL QZ QeV.

Import QbCe QbCM QadE QN3 QbCN QJs Qj8 Qb3 QgA QdP Qpm Qd8 QDx QGt QwH QtZ Qu5 QbCf.
Lemma YfVJ {F}(s t:state 64 F)ev rec r:
mapped s ->YH ev ->YiG s ev rec ->Y8 s ->
evaluate(Yh guestFn_op_mload,s)=(r,t) ->YaW r ->YiG t ev rec.
Proof.
intros M Fr Live Arena.
change(evaluate(DecCall(strlit "start")Yg9(strlit "stack_pop")[]YfN2,s)=(r,t) ->YaW r ->YiG t ev rec).
apply(YfLX(fun y=>YiG y ev rec)(fun a b=>Ysm a b ev rec)).
intros b ls rt Enter;destruct Enter as(vs&Args&Look&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YE2 Look)as ->.
set(en:=set_locals ls(dec_clock s)).
split.
- intros v u z o Pop End Flow.
destruct Live as((V&Cur&Empty&St) &Buf).
destruct(YCi en ev 16 M Fr V ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq en u ev sp v V Read Pop)as(G&_&Cells).
pose proof(YdAb en u ev(Some(panSem.Return v))M Fr V St Pop Logic.I)as Prev.
lazymatch type of End with evaluate(_,?x)=_=>set(mid:=x)in End end.
assert(Gm:globals mid=globals s)by exact G.
assert(Bm:YiG mid ev rec).
{ split;[unfold Ya3,YF,Ybh in*;rewrite Gm;auto|].
exact(Yddk en u ev _ M Fr V Pop Logic.I Buf). }
pose proof(YbJU s mid(eq_sym Gm)Arena)as Am.
assert(Mm:mapped mid)by exact(YQ _ en u _ Pop M).
change(evaluate(Seq QbCf.YfND YfN3,mid)=(o,z))in End.
rewrite(evaluate_eqn(Seq _ _))in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate in End.
assert(Charge:forall r1 y,evaluate(QbCf.YfND,mid)=(r1,y) ->YaW r1 ->YiG y ev rec).
{ intros r1 y;apply(YfLW(fun x=>YiG x ev rec)(fun a b=>Ysm a b ev rec)).
intros p locals2 sh result y2 Enter Body Good;exact(YfN1 mid y2 ev rec _ p locals2 sh result Mm Fr Bm Am Enter Body Good). }
destruct(evaluate(QbCf.YfND,mid))as[[res|]y]eqn:C in End.
+injection End as<- <-;exact(Charge _ y C Flow).
+exact(Ysl YfN3 y z ev rec 8 o ltac:(vm_compute;reflexivity)
(YQ _ mid y _ C Mm)Fr(Charge _ y C I)End Flow).
- intros ex u Pop;exact(Ysm s u ev rec(YOG en u _ ex(proj1 M)Pop)Live).
Qed.

Theorem YfVK {F}(s t:state 64 F):
mapped s ->Y8 s ->eval s Yaq=Some(ValWord(n2w 81)) ->
evaluate(YA,s)=(None,t) ->YFN s ->YFN t.
Proof.
intros M Arena Fetch Call(ev&rec&Fr&Gap&L);exists ev,rec;split;[exact Fr|split;[exact Gap|]].
apply(YdeJ s t ev rec(n2w 81)Fetch M Fr Gap L);[|exact Call].
set(en:=Ya0 s(n2w 81));intros z r Run Good.
assert(Route:exists c,Ygc(n2w 81)dispatcher=Some(c,Some(Yld(strlit "op_mload"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_mload")=Some([],(Yh guestFn_op_mload,One)))by(vm_compute;reflexivity).
apply(YyN en z _ _ _(fun x=>YiG x ev rec)r Route(Yxk _ _ Fn)eq_refl M(fun x y=>Ysm x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfVJ(set_locals FEMPTY(dec_clock en))y ev rec o M Fr L Arena Body);destruct o;exact Flow||contradiction.
Qed.
End QUf.

Module QVo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 QbB QDx Qpm QRR Qak QGt Q2u Q2I Qae QVk.

Import QcO Qcz Qai Qao Qav Qcm.

Import QdK Q0x QkA QkN QLn QmD Qxv QbP Qcy Qaj Qau QgA QCi QbT QaM Qh9.
Import SourceSemantics.
Import QbDl QUf.







Lemma YfVL {F}(s:state 64 F):YFN s ->YfUb s ->YfUc s.
Proof.
intros(ev&rec&_&_& (V&_) &Buf)Fetch;split;[exact Fetch|].
intros child E;unfold YF in V,E;rewrite V in E;injection E as<-;exact Buf.
Qed.
End QVo.

Module QU3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QHT QO6 QuA Q4T QAf Qkn QKL Qbe Qcy QkN Qxv QWo Qcz QbY Qep QBR Q9s QCm QyA Qju QUl Qdh Qgn QiN Qcn Qde QCp QbDc Qjv Qqi QFh Qi8 QEm Q4W QnY QbI QbDd QbDe QbDf QRi QbDg QbDj QLn QxX QtZ Qj8 Q2p QCi QN3 QbM.

Import QVo Qr7 QaM.
Definition after_mload_cases {F}(s t:state 64 F)k:=YfUZ s t k/\
(YbS s t k \/ ~YfUb s).
End QU3.

Module QCZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QSN QtZ Qj8 QSk QKI QxX QIi QwH QnH.

Import QLn QTL QN3 QbM QCi QU3 Qlx QE0 QDe.
Definition YfVM {F} wide(s:state 64 F):=exists pc,
eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(n2w(Y5z wide))).
Definition Y7R {F} wide(s:state 64 F):=YfVM wide s/\
forall ev,YF s ev ->Yad s ev/\YKj(memory s)ev=true.
Import QP7 Qff Qbz QcA.
Definition YfVN {F} wide(s:state 64 F):=YfVM wide s/\
forall ev,YF s ev ->Yad s ev/\ Ydy s ev/\
YfO2 wide s(Yaa(memory s)ev 32)(Yaa(memory s)ev 64).

Lemma YfVO {F} wide(s:state 64 F):
Y7R wide s ->YfVN wide s.
Proof.
intros(Fetch&Fields);split;[exact Fetch|];intros ev Active.
destruct(Fields ev Active)as(Buf&Check);apply andb_true_iff in Check as(Al&Low).
split;[exact Buf|split;[|left;now apply N.ltb_lt]].
exists(Yaa(memory s)ev 32);split;[apply Ybp|now apply N.eqb_eq].
Qed.

Lemma YfVP {F} wide(s:state 64 F)ev rec:
YH ev ->Ya3 s ev rec ->Yad s ev ->
Ydy s ev ->
YfO2 wide s(Yaa(memory s)ev 32)(Yaa(memory s)ev 64) ->
exists cur gas,Yj s ev 32=Word cur/\Yj s ev 64=Word gas/\YfO2 wide s cur gas/\
w2n cur mod 32=0/\w2n cur<=Parameters.scratchEnd.
Proof.
intros Fr(_&_&_&b&h&c&f&top&_&_&_&_&_&_&_&_&Fp&_&Ord&Below)
(fp&Fp' &Floor&Count&Fit) (cur&Len&Align)Safe.
rewrite Fp in Fp';injection Fp' as<-.
assert(Eq:Yaa(memory s)ev 32=cur)by(unfold Yaa;unfold Yj in Len;now rewrite Len).
rewrite Eq in Safe,Count;exists cur,(Yaa(memory s)ev 64).
split;[exact Len|split;[apply Ybp|split;[exact Safe|split;[exact Align|]]]].
pose proof(proj1(proj2 Fr))as Bound;change(w2n ev+280<=2965299200)in Bound;change(w2n cur<=2965299200).
lia.
Qed.
Lemma YfVQ {F} wide(s t:state 64 F)ev rec j:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YV,s)=(None,t) ->source_work YI YV s=Some j ->
~YbS s t j ->Y8 s ->YfVN wide s ->Ydw s t ev rec.
Proof.
intros M Fr Gap L Run Work NC Arena((pc&Pc&Fetch) &Prepare).
destruct(YnJ s t j(proj1 M)Run Work)as[Clean|(p&u&byte&h&P0&B0&Call&W&End&_)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(Prepare ev(proj1(proj1 L)))as(Buf&Al&Check).
destruct(YfVP wide s ev rec Fr(proj1 L)Buf Al Check)as(cur&gas&Len&Gas&Cap&Align&Roof).
destruct(YfOY wide(Ybm(Ya5 s)pc)u ev rec cur gas Fetch M Fr Gap L Buf Arena Len Gas Cap Align Roof Call)as(Seen&_).
exact(Yrf s u t ev rec(f_equal(@Yy _)End)Seen).
Qed.

Lemma YfVR {F} wide(s t:state 64 F)ev rec j:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YV,s)=(None,t) ->source_work YI YV s=Some j ->
~YbS s t j ->Y8 s ->Y7R wide s ->Ydw s t ev rec.
Proof.
intros M Fr Gap L Run Work NC Arena Mem.
exact(YfVQ wide s t ev rec j M Fr Gap L Run Work NC Arena(YfVO wide s Mem)).
Qed.


Definition YfVS {F}:=@Y7R F false.


Definition YfVT {F}(s t:state 64 F)j:=after_mload_cases s t j/\
(YbS s t j \/ ~YfVS s).



Definition YfVU {F}(s t:state 64 F)j:=YfVT s t j/\
(YbS s t j \/ ~Y7R true s).
End QCZ.

Module QbDm.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCK QbCG QbCJ QbCH Qcz Qbe Qcm Qr7 Qad Qon QdI Qe8 QqL Qo0 Qae Qaf QbCL Qbq Qd4 Qbu QaO QfF QQ9.
Example temporary_heap_effects:Yj3 YfLQ(effect_function YfLL 5)YPt=true.
Proof. vm_compute;reflexivity. Qed.
Section Scope.
Context {F:Type} (s:state 64 F) (ev rec hp:word 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH ev.
Definition YfVV(a:word 64):=w2n a+8<=w2n hp \/w2n ev<=w2n a.
Hypothesis Avoid:forall q args x,reached YPt s q x ->YfLQ q=true ->
YN q(strlit "memcpy")args ->YiG x ev rec ->
forall a,YfVV a ->YdOF x args a.


End Scope.
End QbDm.

Module QbDn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal QbX Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qbu QiV Qkf QpU Qda Que RunInvCont Qum Qh2 Qtb.
Import QmZ SiteEm QrI Qs0 Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox CoreSites3 QhP Qbc QhY Qsy Qss Qe8 QaU Qs8 Qav QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel Qady Qadz Qmd QaB QdU Qon QaZ QaD QaeD Qti QaK Qa3 Qae Qaw QbJ QqL QsE.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma eq_guard {F}(s:state 64 F)k c w(f d:word 64):eval s(Cmp asm.Equal(RField 0(Var Local k))(panLang.Const c))=Some(ValWord w) ->
FLOOKUP(locals s)k=Some(panSem.RStruct[ValWord f;ValWord d]) ->(w=n2w 0 ->f<>c) /\(w<>n2w 0 ->f=c).
Proof.
intros G L;cbn[eval]in G;rewrite L in G;cbn in G.
destruct(bool_decide(f=c))eqn:B;injection G as<-.
- apply bool_decide_spec in B;split;[intro W;apply(f_equal(@w2n 64))in W;vm_compute in W;discriminate W|intros _;exact B].
- split;[intros _ E;rewrite(proj2(bool_decide_spec _)E)in B;discriminate B|intro N;contradiction N;reflexivity].
Qed.
Lemma wadd40(x y:word 64):w2n x<1099511627776 ->w2n y<274877906944 ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros;apply wadd;change(dimword 64)with 18446744073709551616;lia. Qed.
 
Theorem YfVW {F}(e t:state 64 F)(ev cur a1 b1 c1 d1 h1 i1 j1 k1 a2 b2 c2 d2 h2 i2 j2 k2 fee dl:word 64):
mapped e ->YH ev ->YF e ev ->Yj e ev 32=panSem.Word cur ->w2n cur mod 32=0 ->w2n cur<1099511627776 ->
FLOOKUP(locals e)(strlit "s1")=Some(Yi6 a1 b1 c1 d1) ->FLOOKUP(locals e)(strlit "n1")=Some(Yi6 h1 i1 j1 k1) ->
FLOOKUP(locals e)(strlit "s2")=Some(Yi6 a2 b2 c2 d2) ->FLOOKUP(locals e)(strlit "n2")=Some(Yi6 h2 i2 j2 k2) ->
evaluate(Yh guestFn_extend_memory_cost2,e)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord dl])),t) ->
fee<>YjY ->
(Yhy h1 i1 j1 k1=n2w 0 \/w2n(Yhy a1 b1 c1 d1)+w2n(Yhy h1 i1 j1 k1)<=w2n cur+w2n dl) /\
(Yhy h2 i2 j2 k2=n2w 0 \/w2n(Yhy a2 b2 c2 d2)+w2n(Yhy h2 i2 j2 k2)<=w2n cur+w2n dl).
Proof.
intros M Fr Ev C32 Al Bc L1 L2 L3 L4 Run Fin.
assert(Dc1:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Yg9);(strlit "size",Yg9)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold Yh in Run;cbn[guestFn_extend_memory_cost2 body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite L1,L2 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Dc1 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in Body end.
assert(Ce1:code en1=Yi)by exact(proj1 M).
pose proof Body as Q1;apply YdHA in Q1;[|exact Ce1];destruct Q1 as(fa&da& -> &Bda).
destruct(YdI0 en1 z _ Ce1 Body)as(f' &d' &Eq&Ala);injection Eq as<- <-.
assert(Cov1:fa<>YjY ->Yhy h1 i1 j1 k1=n2w 0 \/
w2n(Yhy a1 b1 c1 d1)+w2n(Yhy h1 i1 j1 k1)<=w2n cur+w2n da).
{ apply(YdIu en1 z ev cur a1 b1 c1 d1 h1 i1 j1 k1 fa da(M:mapped en1)Fr Ev C32 Al);
[unfold en1;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|
unfold en1;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Body]. }
pose proof(Ydk _(YbQ 5)_ single_quote_read_only en1 z _ Ce1 Body)as MG1.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m1:=st)in Tail end.
assert(La:FLOOKUP(locals m1)(strlit "a")=Some(panSem.RStruct[ValWord fa;ValWord da]))by(unfold m1;exact(YsI _ _ _ _)).
lazymatch type of Tail with evaluate(Seq(If ?g ?ea panLang.Skip)?lb,?st)=(_,?tt)=>destruct(Y5f st tt g ea lb _ eq_refl Tail)as(gw&G&B)end.
destruct(eq_guard m1 _ _ gw fa da G La)as(G0&G1).
destruct(bool_decide(gw=n2w 0))eqn:Wz in B.
2:{ exfalso;apply YtR in B;cbn[eval]in B;rewrite La in B;injection B as -> ->.
apply Fin,G1;intro E0;rewrite(proj2(bool_decide_spec _)E0)in Wz;discriminate Wz. }
apply bool_decide_spec in Wz;specialize(Cov1(G0 Wz)).
assert(Mm1:memory m1=memory e)by(unfold m1;cbn[memory set_var set_locals];exact(f_equal fst MG1)).
assert(Gm1:globals m1=globals e)by(unfold m1;cbn[globals set_var set_locals];exact(f_equal snd MG1)).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Body);exact Ce1).
destruct(returned_decl _ _ _ _ _ _ _ B)as(sv&u2&Read&B2&_).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite Gm1;exact Ev).
pose proof(ev_load m1 ev 32 sv cur Ev1 Read ltac:(unfold Yj;rewrite Mm1;exact C32))as ->.
lazymatch type of B2 with evaluate(_,?st)=_=>set(en:=st)in B2 end.
assert(Gen:globals en=globals e)by(unfold en;cbn[globals set_var set_locals];exact Gm1).
assert(Cen:code en=Yi)by exact Cm1.
assert(Ven:FLOOKUP(locals en)(strlit "saved")=Some(ValWord cur))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Lan:FLOOKUP(locals en)(strlit "a")=Some(panSem.RStruct[ValWord fa;ValWord da]))by(unfold en;rewrite Ygt by discriminate;exact La).
lazymatch type of B2 with evaluate(Seq ?st _,_)=_=>destruct(YaD st _ _ _ _ eq_refl B2)as(v1&First&After)end.
lazymatch type of First with evaluate(panLang.Store _ ?ve,_)=_=>
destruct(YdJe _ _ _ _ _ First(Ydx en(strlit "ev")ev 32 ltac:(rewrite Gen;exact Ev))(fun v H=>YdAf en ve v eq_refl H))
as(Gv1&Lv1&Cv1&w1&Vw1&At1&_)end.
destruct(YIb _ _ _ _ Vw1)as(x1&y1&X1&Y1&Ew);injection Ew as ->.
cbn[eval]in X1;rewrite Ven in X1;injection X1 as<-.
cbn[eval]in Y1;rewrite Lan in Y1;cbn in Y1;injection Y1 as<-.
assert(Cv1':code v1=Yi)by(rewrite Cv1;exact Cen).
destruct(Ya8 _ _ _ _ _ _ _ _ After)as(vs2&pc2&ls2&rt2&val2&z2&u3&Args2&Look2&Body2&Tail2&_).
assert(Lv1s2:FLOOKUP(locals v1)(strlit "s2")=Some(Yi6 a2 b2 c2 d2)).
{ rewrite Lv1;unfold en;rewrite Ygt by discriminate;unfold m1;rewrite YlY by discriminate;exact L3. }
assert(Lv1n2:FLOOKUP(locals v1)(strlit "n2")=Some(Yi6 h2 i2 j2 k2)).
{ rewrite Lv1;unfold en;rewrite Ygt by discriminate;unfold m1;rewrite YlY by discriminate;exact L4. }
cbn[extra.OPT_MMAP eval]in Args2;rewrite Lv1s2,Lv1n2 in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite Cv1',Dc1 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in Body2 end.
assert(Ce2:code en2=Yi)by exact Cv1'.
pose proof Body2 as Q2;apply YdHA in Q2;[|exact Ce2];destruct Q2 as(fb&db& -> &Bdb).
destruct(YdI0 en2 z2 _ Ce2 Body2)as(f2' &d2' &Eq2&Alb);injection Eq2 as<- <-.
assert(Wcd:w2n(cur+da)%w=w2n cur+w2n da)by(apply wadd40;lia).
assert(Mv1:mapped v1)by(destruct M as(_&D);split;[exact Cv1'|destruct(evaluate_invariants _ _ _ _ First)as(Dm&_);
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_);rewrite Dm;change(memaddrs z=SourceSemantics.ordinaryDomain);rewrite Dz;exact D]).
assert(Cov2:fb<>YjY ->Yhy h2 i2 j2 k2=n2w 0 \/
w2n(Yhy a2 b2 c2 d2)+w2n(Yhy h2 i2 j2 k2)<=w2n(cur+da)%w+w2n db).
{ apply(YdIu en2 z2 ev(cur+da)%w a2 b2 c2 d2 h2 i2 j2 k2 fb db(Mv1:mapped en2)Fr);
[unfold YF;change(FLOOKUP(globals v1)(strlit "ev")=Some(ValWord ev));rewrite Gv1,Gen;exact Ev|exact At1|
rewrite Wcd,N.Div0.add_mod,Al,Ala;reflexivity|
unfold en2;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|
unfold en2;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Body2]. }
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(m2:=st)in Tail2 end.
assert(Lb2:FLOOKUP(locals m2)(strlit "b")=Some(panSem.RStruct[ValWord fb;ValWord db]))by(unfold m2;exact(YsI _ _ _ _)).
assert(La2:FLOOKUP(locals m2)(strlit "a")=Some(panSem.RStruct[ValWord fa;ValWord da])).
{ unfold m2;rewrite YlY by discriminate;rewrite Lv1;exact Lan. }
lazymatch type of Tail2 with evaluate(Seq ?st _,_)=_=>destruct(YaD st _ _ _ _ eq_refl Tail2)as(v2&Second&Last)end.
destruct(Ybj _ _ _ _ Second)as(Lv2&_).
lazymatch type of Last with evaluate(Seq(If ?g ?ea panLang.Skip)?lb,?st)=(_,?tt)=>destruct(Y5f st tt g ea lb _ eq_refl Last)as(gw2&G2&B3)end.
destruct(eq_guard v2 _ _ gw2 fb db G2 ltac:(rewrite Lv2;exact Lb2))as(H0&H1).
destruct(bool_decide(gw2=n2w 0))eqn:Wz2 in B3.
2:{ exfalso;apply YtR in B3;cbn[eval]in B3;rewrite Lv2,Lb2 in B3;injection B3 as -> ->.
apply Fin,H1;intro E0;rewrite(proj2(bool_decide_spec _)E0)in Wz2;discriminate Wz2. }
apply bool_decide_spec in Wz2;specialize(Cov2(H0 Wz2)).
apply YtR in B3;cbn[eval extra.OPT_MMAP]in B3;rewrite Lv2,La2,Lb2 in B3;cbn in B3.
injection B3 as Ef Ed.
assert(Wdl:w2n dl=w2n da+w2n db).
{ rewrite<-Ed;change(w2n(da+(db+n2w 0))%w=w2n da+w2n db);rewrite(proj1 WORD_ADD_0);apply wadd;change(dimword 64)with 18446744073709551616;lia. }
split;[destruct Cov1 as[Z|Le];[left;exact Z|right;lia]|destruct Cov2 as[Z|Le];[left;exact Z|right;rewrite Wcd in Le;lia]].
Qed.
Lemma W_mg {F} ev mem cur cap g(s:state 64 F)b ls k v z r:Wst ev mem cur cap g s ->
evaluate(b,set_locals ls(dec_clock s))=(r,z) ->memory z=memory s ->globals z=globals s ->Wst ev mem cur cap g(set_var k v(set_locals(locals s)z)).
Proof.
intros(C&M&G&C24&C32&C40)E Mz Gz.
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(YQ _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[cbn[globals set_var set_locals];rewrite Gz;exact G|].
unfold Yj;cbn[memory set_var set_locals];rewrite Mz;repeat split;assumption.
Qed.
Example mcopy_keys:preserves_key(strlit "heap_ptr")7(strlit "extend_memory")=true/\preserves_key(strlit "ev")7(strlit "memcpy")=true.
Proof. split;vm_compute;reflexivity. Qed.
End QbDn.

Module QbDo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal QbX Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qbu QiV Qkf QpU Qda Que RunInvCont Qum Qh2 Qtb.
Import QmZ SiteEm QrI Qs0 Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox CoreSites3 QhP Qbc QhY Qsy Qss Qe8 QaU Qs8 Qav QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel Qady Qadz Qmd QaB QdU Qon QaZ QaD QaeD Qti QaK Qa3 Qae Qaw QbJ QqL QsE QbDn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbCE QM7 Q7E Qbz.
Theorem YfVX {F}(e u:state 64 F)q args(ev mem cur cap gas sp0 hp:word 64):
mapped e ->YH ev ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->
Yj e ev 16=panSem.Word sp0 ->Yj e ev 24=panSem.Word mem ->Yj e ev 32=panSem.Word cur ->Yj e ev 40=panSem.Word cap ->
Yj e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->
FLOOKUP(globals e)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->
lreach(Yh guestFn_op_mcopy)e q u ->YN q(strlit "memcpy")args ->
exists dv nv,(forall d' s' n',extra.OPT_MMAP(eval u)args=Some[ValWord d';ValWord s';ValWord n'] ->d'=dv/\n'=nv) /\
FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\
((dv=hp/\ w2n dv+w2n nv<=scratchStart) \/
exists buf off len,dv=(buf+off)%w/\Yj u ev 24=panSem.Word buf/\Yj u ev 32=panSem.Word len/\w2n off+w2n nv<=w2n len).
Proof.
intros M Fr Ev S16 M24 M32 M40 M64 Gb Al Small Hp Hhp R Here.
destruct(Ytu ev Fr)as(Hi&Lo0);change scratchEnd with 2965299200 in Hi.
change(w2n cur<=2965299200)in Small.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
assert(Dsat:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yg9)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
unfold Yh in R;cbn[guestFn_op_mcopy body]in R.
 
destruct(YmY _ _ _ _ _ _ _ _ R)as[(-> &_)|(b1&ls1&rt1&v1&z1&En1&E1&Sh1&R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "dst")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1&S1&G1).
destruct(YIP v1 Sh1)as(a&b&c&d& ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
destruct(YmY _ _ _ _ _ _ _ _ R1)as[(-> &_)|(b2&ls2&rt2&v2&z2&En2&E2&Sh2&R2)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b2 ls2 rt2(strlit "src")v2 z2 _ W1 Fr Ev S1 En2 E2)as(W2&S2&G2).
destruct(YIP v2 Sh2)as(a' &b' &c' &d' & ->).
set(s2:=set_var _ _ _)in R2,W2,S2.
destruct(YmY _ _ _ _ _ _ _ _ R2)as[(-> &_)|(b3&ls3&rt3&v3&z3&En3&E3&Sh3&R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "len")v3 z3 _ W2 Fr Ev S2 En3 E3)as(W3&S3&G3).
destruct(YIP v3 Sh3)as(h&i&j&k& ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Ld3:FLOOKUP(locals s3)(strlit "dst")=Some(quad a b c d))by(unfold s3,s2;rewrite !YlY by discriminate;unfold s1;exact(YsI _ _ _ _)).
assert(Ls3:FLOOKUP(locals s3)(strlit "src")=Some(quad a' b' c' d'))by(unfold s3;rewrite YlY by discriminate;unfold s2;exact(YsI _ _ _ _)).
assert(Ll3:FLOOKUP(locals s3)(strlit "len")=Some(quad h i j k))by(unfold s3;exact(YsI _ _ _ _)).
 
destruct(YmY _ _ _ _ _ _ _ _ R3)as[(-> &_)|(b4&ls4&rt4&v4&z4&En4&E4&Sh4&R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4&Mz4).
destruct(YpX s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Ll3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",Yg9)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(Yi6 h i j k))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdIr _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
destruct(YmY _ _ _ _ _ _ _ _ R4)as[(-> &_)|(b5&ls5&rt5&v5&z5&En5&E5&Sh5&R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5&Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Ld5:FLOOKUP(locals s5)(strlit "dst")=Some(quad a b c d))by(unfold s5,s4;rewrite !YlY by discriminate;exact Ld3).
assert(Ls5:FLOOKUP(locals s5)(strlit "src")=Some(quad a' b' c' d'))by(unfold s5,s4;rewrite !YlY by discriminate;exact Ls3).
assert(Ll5:FLOOKUP(locals s5)(strlit "len")=Some(quad h i j k))by(unfold s5,s4;rewrite !YlY by discriminate;exact Ll3).
 
destruct(YmY _ _ _ _ _ _ _ _ R5)as[(-> &_)|(b6&ls6&rt6&v6&z6&En6&E6&Sh6&R6)];[notsite Here|].
assert(Dc2:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
destruct(YpX s5 _ _ b6 ls6 rt6 _ _ _[quad a' b' c' d';quad h i j k;quad a b c d;quad h i j k](proj1 W5)Dc2 En6
ltac:(cbn[extra.OPT_MMAP eval];rewrite Ls5,Ll5,Ld5;reflexivity))as(-> & ->).
lazymatch type of E6 with evaluate(_,?en)=_=>set(en6:=en)in E6 end.
destruct W5 as(C5&M5&G5&C24_5&C32_5&C40_5).
assert(Ev6:FLOOKUP(globals en6)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals s5)(strlit "ev")=Some(ValWord ev));rewrite G5;exact Ev).
destruct(YdI3 en6 z6 v6 C5 E6)as(fee&dl& -> &Bdl&Aldl).
destruct(YUm en6 z6 ev cur _ C5 Ev6 C32_5 E6)as(Mz6&Gz6).
assert(Cov:fee<>YjY ->Yhy h i j k=n2w 0 \/
w2n(Yhy a b c d)+w2n(Yhy h i j k)<=w2n cur+w2n dl).
{ intro Fn;refine(proj2(YfVW en6 z6 ev cur a' b' c' d' h i j k a b c d h i j k fee dl(M5:mapped en6)Fr Ev6 C32_5 Al ltac:(lia)_ _ _ _ E6 Fn));
unfold en6;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(W6:Wst ev mem cur cap(globals e)(set_var(strlit "x")(panSem.RStruct[ValWord fee;ValWord dl])(set_locals(locals s5)z6)))
by exact(W_mg ev mem cur cap _ s5 _ _ _ _ z6 _(conj C5(conj M5(conj G5(conj C24_5(conj C32_5 C40_5)))))E6 Mz6 Gz6).
set(s6:=set_var _ _ _)in R6,W6.
assert(Gas6:Yj s6 ev 64=panSem.Word gas).
{ unfold Yj,s6;cbn[memory set_var set_locals];rewrite Mz6;change(memory s5(ev+n2w 64)%w=Word gas);unfold s5;cbn[memory set_var set_locals];rewrite Mz5;
unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;
unfold s2;cbn[memory set_var set_locals];rewrite G2;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite YlY by discriminate;unfold s5;exact(YsI _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(YsI _ _ _ _)).
 
destruct(YmY _ _ _ _ _ _ _ _ R6)as[(-> &_)|(b7&ls7&rt7&v7&z7&En7&E7&Sh7&R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7&Mz7).
assert(Dadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7&A7&_&_).
cbn[extra.OPT_MMAP eval]in A7;rewrite Lw6,Lx6 in A7;cbn in A7.
destruct(YpX s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7)as(-> & ->).
injection A7 as<-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:Ya aen(strlit "b")fee)by(unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,Ya aen(strlit "a")xa)by(eexists;unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa&Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:Yj s7 ev 64=panSem.Word gas)by(unfold Yj,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
 
destruct(lreach_seq _ _ _ _ _ R7)as[(-> &_)|[Rl|(w8&E8&R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8&ls8&rt8&v8&z8&En8&Eb8& ->).
assert(Dcg:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(YpX s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite YsI;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7&M7&G7&C24_7&C32_7&C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(Yba(strlit "ev")64)=Some(ValWord gas)).
{ apply(YeI gen ev 64 gas EvG);[exact(Ycf gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(Y2w gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after&_&Debit).
assert(Fin:fee<>YjY).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord YjY))as[Eq|NE].
- injection Eq as ->;change(w2n YjY)with 18446744073709551615 in Debit;lia.
- destruct(Y9T aen z7 xa YjY(ValWord tot)Ha Hb E7 NE)as(sum&Es&Ex);injection Es as<-.
change(w2n YjY)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YJV gen z8 ev v8 EvG Eb8)as(Gz8&Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(YQ _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold Yj,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;clear;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite YlY by discriminate;exact Lx6).
 
destruct(lreach_seq _ _ _ _ _ R8)as[(-> &_)|[Rl|(w12&E12&R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12&ls12&rt12&v12&z12&En12&Eb12& ->).
assert(Dem:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
pose proof En12 as(vs12&_&Lk12&_).
destruct(YpX s8 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W8)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx8;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
assert(HPz:FLOOKUP(globals z12)(strlit "heap_ptr")=Some(ValWord hp)).
{ rewrite(proj1 W8)in Lk12;rewrite(Ybx(strlit "heap_ptr")7(strlit "extend_memory")(proj1 mcopy_keys)vs12 _ _ _ Lk12 een z12 _(proj1 W8)Eb12).
change(FLOOKUP(globals s8)(strlit "heap_ptr")=Some(ValWord hp));rewrite(proj1(proj2(proj2 W8)));exact Hp. }
change(evaluate(Yc9,een)=(Some(panSem.Return v12),z12))in Eb12;rewrite expand_is in Eb12.
destruct W8 as(C10&M10&G10&C24_10&C32_10&C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Act:YF een ev)by(unfold YF;rewrite Ge;exact Ev).
assert(L:Yj een ev 32=Word(n2w(w2n cur)))by(rewrite n2w_w2n;exact C32_10).
assert(Sz:Ya een(strlit "expand_by")(n2w(w2n dl)))by(rewrite n2w_w2n;unfold een,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(E12':evaluate(Yc9,een)=(Some(panSem.Return v12),z12))by(rewrite expand_is;exact Eb12).
pose proof(expansion_result_length een z12 ev(w2n cur)(w2n dl)v12(M10:mapped een)Fr Act L Sz E12')as T32.
rewrite<-word_add_n2w,!n2w_w2n in T32.
set(buf:=Yaa(memory z12)ev 24).
assert(T24:Yj z12 ev 24=Word buf)by(unfold Yj,buf,Yaa;apply loaded_word).
assert(Te:FLOOKUP(globals z12)(strlit "ev")=Some(ValWord ev)).
{ rewrite(YdGz een z12(strlit "ev")v12 ltac:(cbn;tauto)C10 E12');exact Act. }
set(s12:=set_locals(locals s8)z12)in R12.
assert(C12:code s12=Yi)by(unfold s12;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb12);exact C10).
assert(M12:mapped s12)by exact(YQ _ _ _ _ Eb12(M10:mapped een)).
assert(Ln12:FLOOKUP(locals s12)(strlit "n")=Some(ValWord(Yhy h i j k))).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];rewrite !YlY by discriminate;unfold s6,s5;rewrite !YlY by discriminate;unfold s4;exact(YsI _ _ _ _). }
assert(Ld12:FLOOKUP(locals s12)(strlit "dst")=Some(quad a b c d)).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];rewrite !YlY by discriminate;unfold s6;rewrite YlY by discriminate;exact Ld5. }
assert(Ls12:FLOOKUP(locals s12)(strlit "src")=Some(quad a' b' c' d')).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];rewrite !YlY by discriminate;unfold s6;rewrite YlY by discriminate;exact Ls5. }
assert(Ev12:FLOOKUP(globals s12)(strlit "ev")=Some(ValWord ev))by exact Te.
 
destruct(lreach_seq _ _ _ _ _ R12)as[(-> &_)|[Rl|(w13&E13&R13)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R13)as[(-> &_)|[Rl|(w14&_&Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply YMr in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YdOL _ _ _ _ _ _ Rl)as[(-> &_)|(gw&Gw&Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YMr in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
assert(NZ:Yhy h i j k<>n2w 0).
{ intro Z;cbn[eval]in Gw;rewrite Ln12,Z in Gw;vm_compute in Gw;injection Gw as<-;vm_compute in Nz;discriminate Nz. }
destruct(Cov Fin)as[Z|Win];[contradiction|].
 
destruct(YmY _ _ _ _ _ _ _ _ Rb)as[(-> &_)|(b14&ls14&rt14&v14&z14&En14&E14&Sh14&R14)];[notsite Here|].
destruct(YpX s12 _ _ b14 ls14 rt14 _ _ _[quad a b c d]C12 Dsat En14 ltac:(cbn[extra.OPT_MMAP eval];rewrite Ld12;reflexivity))as(-> & ->).
assert(FLd:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",Yg9)],[quad a b c d]))(dec_clock s12)))(strlit "v")=Some(Yi6 a b c d))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdIr _ z14 a b c d v14 FLd E14)as ->.
destruct(YBi s12 z14(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C12 En14 E14)as(Mz14&Gz14).
set(s14:=set_var _ _ _)in R14.
 
destruct(YmY _ _ _ _ _ _ _ _ R14)as[(-> &_)|(b15&ls15&rt15&v15&z15&En15&E15&Sh15&R15)];[notsite Here|].
assert(C14:code s14=Yi)by(unfold s14;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E14);exact C12).
destruct(YBi s14 z15(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C14 En15 E15)as(Mz15&Gz15).
set(s15:=set_var _ _ _)in R15.
 
destruct(YmY _ _ _ _ _ _ _ _ R15)as[(-> &_)|(b16&ls16&rt16&v16&z16&En16&E16&Sh16&R16)];[notsite Here|].
assert(C15:code s15=Yi)by(unfold s15;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E15);exact C14).
destruct(YBi s15 z16(strlit "heap_mark")_ _ _ _ _ ltac:(vm_compute;reflexivity)C15 En16 E16)as(Mz16&Gz16).
set(s16:=set_var _ _ _)in R16.
assert(C16:code s16=Yi)by(unfold s16;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E16);exact C15).
assert(Mem16:memory s16=memory s12)by(unfold s16;cbn[memory set_var set_locals];rewrite Mz16;unfold s15;cbn[memory set_var set_locals];rewrite Mz15;unfold s14;cbn[memory set_var set_locals];exact Mz14).
assert(Glb16:globals s16=globals s12)by(unfold s16;cbn[globals set_var set_locals];rewrite Gz16;unfold s15;cbn[globals set_var set_locals];rewrite Gz15;unfold s14;cbn[globals set_var set_locals];exact Gz14).
assert(Ln16:FLOOKUP(locals s16)(strlit "n")=Some(ValWord(Yhy h i j k)))by(unfold s16,s15,s14;rewrite !YlY by discriminate;exact Ln12).
 
destruct(YmY _ _ _ _ _ _ _ _ R16)as[(-> &_)|(b17&ls17&rt17&v17&z17&En17&E17&Sh17&R17)];[notsite Here|].
pose proof En17 as(vs17&A17&Lk17&_);rewrite C16 in Lk17.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Lk17)as(m& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in A17;rewrite Ln16 in A17;injection A17 as<-.
destruct(YdT(set_locals ls17(dec_clock s16))z17(Yhy h i j k)v17 C16 Arg E17)as(pp&Hp' &Room&Upper& -> &Mz17&Gz17).
assert(Epp:pp=hp).
{ change(FLOOKUP(globals s16)(strlit "heap_ptr")=Some(ValWord pp))in Hp';rewrite Glb16 in Hp';unfold s12 in Hp';cbn[globals set_locals]in Hp';rewrite HPz in Hp';injection Hp' as<-;reflexivity. }
subst pp.
assert(Bpp:w2n hp+w2n(Yhy h i j k)<=scratchStart).
{ change(w2n Yz)with 2952790016 in*;change scratchStart with 2952790016 in*;specialize(Room Hhp);lia. }
set(s17:=set_var _ _ _)in R17.
assert(C17:code s17=Yi)by(unfold s17;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E17);exact C16).
assert(Mem17:memory s17=memory s12)by(unfold s17;cbn[memory set_var set_locals];rewrite Mz17;exact Mem16).
assert(Ev17:FLOOKUP(globals s17)(strlit "ev")=Some(ValWord ev)).
{ unfold s17;cbn[globals set_var set_locals];rewrite Gz17;cbn[globals set_locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;
destruct(decide _)as[E0|_];[discriminate E0|rewrite Glb16;exact Ev12]. }
assert(Lt17:FLOOKUP(locals s17)(strlit "tmp")=Some(ValWord hp))by(unfold s17;exact(YsI _ _ _ _)).
assert(Ln17:FLOOKUP(locals s17)(strlit "n")=Some(ValWord(Yhy h i j k)))by(unfold s17;rewrite YlY by discriminate;exact Ln16).
assert(Ld17:FLOOKUP(locals s17)(strlit "d")=Some(ValWord(Yhy a b c d)))by(unfold s17,s16,s15;rewrite !YlY by discriminate;unfold s14;exact(YsI _ _ _ _)).
 
destruct(lreach_seq _ _ _ _ _ R17)as[(-> &_)|[RM1|(w18&E18&R18)]];[notsite Here| |].
{ apply YGK in RM1;destruct RM1 as(-> & ->).
exists hp,(Yhy h i j k);split;[|split;[exact Ev17|left;exact(conj eq_refl Bpp)]].
cbn[YN]in Here;destruct Here as[_ Ea];subst args.
intros dd ss nn A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
cbn[eval]in A1,A3;rewrite Lt17 in A1;rewrite Ln17 in A3;injection A1 as ->;injection A3 as ->;split;reflexivity. }
destruct(call_none _ _ _ _ E18)as(b18&ls18&rt18&v18&z18&En18&Eb18& ->).
assert(Keep18:forall o,o=24 \/o=32 ->memory z18(ev+n2w o)%w=memory s17(ev+n2w o)%w).
{ intros o Ho.
assert(Av:YdOF s17[Var Local(strlit "tmp");Op asm.Add[panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 24)]);Var Local(strlit "s")];Var Local(strlit "n")](ev+n2w o)%w).
{ intros dd ss nn A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
cbn[eval]in A1,A3;rewrite Lt17 in A1;rewrite Ln17 in A3;injection A1 as<-;injection A3 as<-.
rewrite Yq by(change(dimword 64)with 18446744073709551616;clear -Hi Ho;destruct Ho as[-> | ->];lia).
clear -Bpp Lo0 Hi Ho;change scratchStart with 2952790016 in*;split;[change(dimword 64)with 18446744073709551616;lia|split;[change(dimword 64)with 18446744073709551616;lia|right;destruct Ho as[-> | ->];lia]]. }
exact(YgR b18(set_locals ls18(dec_clock s17))_ C17(YdOG s17 _ b18 ls18 rt18 _ C17 En18 Av)(b18,set_locals ls18(dec_clock s17))(reached_root _ _)(Qbu.checked_callee _ _ _ _ _ _ C17 En18)_ z18 Eb18). }
assert(Ev18:FLOOKUP(globals z18)(strlit "ev")=Some(ValWord ev)).
{ pose proof En18 as(vs18&_&Lk18&_);rewrite C17 in Lk18.
rewrite(Ybx(strlit "ev")7(strlit "memcpy")(proj2 mcopy_keys)vs18 _ _ _ Lk18(set_locals ls18(dec_clock s17))z18 _ C17 Eb18);exact Ev17. }
destruct(lreach_seq _ _ _ _ _ R18)as[(-> &_)|[RM2|(w19&_&R19)]];[notsite Here| |].
2:{ apply lreach_plain in R19;subst q;notsite Here. }
apply YGK in RM2;destruct RM2 as(-> & ->).
assert(G24:Yj(set_locals(locals s17)z18)ev 24=panSem.Word buf).
{ unfold Yj;cbn[memory set_locals];rewrite(Keep18 24(or_introl eq_refl));rewrite Mem17;unfold s12;cbn[memory set_locals];exact T24. }
assert(G32:Yj(set_locals(locals s17)z18)ev 32=panSem.Word(cur+dl)%w).
{ unfold Yj;cbn[memory set_locals];rewrite(Keep18 32(or_intror eq_refl));rewrite Mem17;unfold s12;cbn[memory set_locals];exact T32. }
exists(buf+Yhy a b c d)%w,(Yhy h i j k);split;[|split;[exact Ev18|right]].
- cbn[YN]in Here;destruct Here as[_ Ea];subst args.
intros dd ss nn A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
destruct(YIb _ _ _ _ A1)as(aa1&bb1&L1&B1&Ed);injection Ed as ->.
pose proof(ev_load _ ev 24 _ buf Ev18 L1 G24)as Ha1;injection Ha1 as ->.
cbn[eval locals set_locals]in B1;rewrite Ld17 in B1;injection B1 as ->.
cbn[eval locals set_locals]in A3;rewrite Ln17 in A3;injection A3 as ->.
split;reflexivity.
- exists buf,(Yhy a b c d),(cur+dl)%w;split;[reflexivity|split;[exact G24|split;[exact G32|]]].
rewrite wadd by(change(dimword 64)with 18446744073709551616;clear -Small Bdl;lia);exact Win.
Qed.
End QbDo.

Module QbDp.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCG Qr7 QbCH Qcz Qbe Qcm QbCJ QbCK.

Import QbCL QRl Qa0 Qfo Qa1 QdZ Qdy QlJ Qad Qae QbJ Qaw QdI.
Theorem YfVY {F}(s t:state 64 F)mark:
code s=Yi ->Yo s mark ->evaluate(YPt,s)=(None,t) ->Yo t mark/\ forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Hp E;unfold YPt in E.
destruct(YbUI _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&z&_&Look&Run&Tail& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YOn Look)as ->.
destruct(YlZ(set_locals ls(dec_clock s))u(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YbUI _ _ _ _ _ _ _ Tail)as(av&body&ps&sh&tmp&fin&last&_&Lalloc&Alloc&Copies& ->).
lazymatch type of Copies with evaluate(_,?st)=_=>set(head:=st)in*end.
assert(Mk:Ya head(strlit "mark")mark)by(unfold head,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(seq_none _ _ _ _ Copies)as(mid&First&Rest).
destruct(seq_none _ _ _ _ Rest)as(after&Second&Release).
assert(Ma:Ya after(strlit "mark")mark)by(unfold Ya;rewrite(YhE _ _ _ _ Second),(YhE _ _ _ _ First);exact Mk).
assert(Ca:code after=Yi).
{ rewrite(evaluate_code_invariant _ _ _ _ Second),(evaluate_code_invariant _ _ _ _ First).
change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ Alloc);exact C. }
assert(Ce:code en=Yi)by exact C.
rewrite Ce in Lalloc.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Lalloc)as(bytes&_&Arg& ->).
destruct(YdT(set_locals ps(dec_clock en))fin bytes tmp Ce Arg Alloc)as(h&Orig&Room&Limit&Tmp&Mem&G).
assert(CopyGlobals:forall(x y:state 64 F)args,code x=Yi ->evaluate(Call(Some(None,None))(strlit "memcpy")args,x)=(None,y) ->globals y=globals x).
{ intros x y args Cx Ecopy;destruct(YbC _ _ _ _ _ Ecopy Logic.I)as(vals&pc2&ls2&rt2&rv2&z2&_&Look2&Run2&_& ->).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Sig Look2)as ->;exact(YNx(set_locals ls2(dec_clock x))z2 _ Cx Run2). }
assert(Chead:code head=Yi)by(change(code fin=Yi);rewrite(evaluate_code_invariant _ _ _ _ Alloc);exact Ce).
pose proof(CopyGlobals _ _ _ Chead First)as Ga.
pose proof(CopyGlobals _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ First)Chead)Second)as Gb.
destruct(YbVK after last mark Ca Ma Release)as(_&_&Gr).
split.
- change(Yo last mark);unfold Yo;rewrite Gr,FLOOKUP_UPDATE;reflexivity.
- intros key Ne;change(FLOOKUP(globals last)key=FLOOKUP(globals s)key).
rewrite Gr,Gb,Ga;change(FLOOKUP(globals fin|+ (strlit "heap_ptr",ValWord mark))key=FLOOKUP(globals s)key).
rewrite G,!FLOOKUP_UPDATE;destruct(decide(strlit "heap_ptr"=key));congruence||reflexivity.
Qed.


Import Qds Qo2 Qbq.
Lemma YfVZ {F}(s t:state 64 F)r:
code s=Yi ->evaluate(YPt,s)=(r,t) ->YaW r ->r=None.
Proof.
intros C Run Flow;pose proof(YfQ YPt eq_refl s t r Run)as Ordinary.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yke _(YjP 6)YPt ltac:(vm_compute;reflexivity)s t ex C Run).
Qed.
End QbDp.

Module QbDq.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCK QbCG QbCJ QbCH Qcz Qbe Qcm Qr7 Qad Qon QdI Qe8 QqL Qo0 Qae Qaf.
Section Dispatch.
Context {input:InputBlob} {ctxt:list(stcname*struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:YgD start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start YA s.
Variables ev rec:word 64.
Hypothesis Fr:YH ev.
Let P:=fun x:state 64 HostMemory.HostMemory=>YiG x ev rec.
Let transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=
fun x y Eq _ _=>Ysm x y ev rec Eq.
Hypothesis Funds:w2n(Yaa(memory s)ev 64)<=200000000.
Hypothesis Aligned:Ydy s ev.





End Dispatch.
End QbDq.

Module QbDr.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCK QbCG QbCJ QbCH Qcz Qbe Qcm Qr7 Qad Qon QdI Qe8 QqL Qo0 Qae Qaf QbDm QbCL Qa3.
Section Dispatch.
Context {input:InputBlob} {ctxt:list(stcname*struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:YgD start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start YA s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qar.builder_region.
Variables a b:Qas.table_instance.
Hypothesis Fr:YH ev.
Let P:=fun(x:state 64 HostMemory.HostMemory)=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yad x ev.
Let transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=
YfKn ev rec bs pl rows n bo arr tx log msg fence first builder a b.
Let calls:forall st g argv,YfKm g=true ->YN st g argv ->YcE YA s P st g argv:=
@YfKp input ctxt s0 k D M Pairs s At ev rec bs pl rows n bo arr tx log msg fence first builder a b Fr.
Hypothesis Funds:w2n(Yaa(memory s)ev 64)<=200000000.
Hypothesis Aligned:Ydy s ev.




End Dispatch.
End QbDr.

Module QpA.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCK QbCJ QbCH Qcz Qbe Qcm Qr7 Qad Qon QdI Qe8 QqL Qo0 Qae Qaf QbCL Qbq Qd4 Qbu QaO QfF QQ9.

Import QbDm QbDo QbCG Qa3.

 
Theorem mcopy_record_word {F}(en u:state 64 F)q args(ev rec mem cur cap gas height hp addr tp:word 64):
mapped en ->YH ev ->YF en ev ->Yj en ev 16=Word height ->
Yj en ev 24=Word mem ->Yj en ev 32=Word cur ->Yj en ev 40=Word cap ->
Yj en ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
Yo en hp ->w2n hp<=scratchStart ->
lreach(Yh guestFn_op_mcopy)en q u ->YN q(strlit "memcpy")args ->
Yad u ev ->Ygq u ev ->
FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord tp) ->w2n tp<=w2n rec ->scratchStart<=w2n rec ->
(w2n addr+8<=w2n hp \/w2n rec<=w2n addr) ->YdOF u args addr.
Proof.
intros M Fr Ev H B L C G Gas Al Lim Hp High At Site
(fp&Fp&Lo&Size&End)
(base&sp&capacity&f&top&_&_&_&_&_&_&_&T&Fp' &_&Order&Upper)Tp Tr Rlo Side.
rewrite Tp in T;injection T as<-.
rewrite Fp in Fp';injection Fp' as<-.
destruct(YfVX en u q args ev mem cur cap gas height hp M Fr Ev H B L C G Gas Al Lim Hp High At Site)
as(dst&sz&A&_& [ (-> &Ext) |(buf&off&len& -> &Pb&Pl&Paid)]).
- intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchStart with 2952790016 in*;change scratchEnd with 2965299200 in*.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
- unfold Yaa in Lo,Size,End;unfold Yj in Pb,Pl;rewrite Pb in Lo,End;rewrite Pl in Size.
cbn[theWord]in Lo,End,Size;intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchEnd with 2965299200 in Room.
assert(Add:w2n(buf+off)%w=w2n buf+w2n off).
{ rewrite<-(n2w_w2n off)at 1;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
rewrite Add.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
Qed.

 
Section RecordScope.
Context {F:Type} (s:state 64 F) (ev rec hp tp:word 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Tp:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord tp).
Definition mcopy_record_addr(a:word 64):=w2n a+8<=w2n hp \/w2n rec<=w2n a.
Hypothesis Avoid:forall q args x,reached YPt s q x ->YfLQ q=true ->
YN q(strlit "memcpy")args ->YiG x ev rec ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) ->
forall a,mcopy_record_addr a ->YdOF x args a.
Theorem temporary_record_cell t r addr:
evaluate(YPt,s)=(r,t) ->YaW r ->YiG s ev rec ->
mcopy_record_addr addr ->memory t addr=memory s addr.
Proof.
intros Run Flow Live Protect.
set(P:=fun x:state 64 F=>YiG x ev rec/\(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) /\memory x addr=memory s addr)).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _(Bx&Sx&Ax);split;[exact(Ysm x y ev rec Eq Bx)|split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|rewrite(f_equal fst Eq:memory y=memory x);exact Ax]]. }
assert(C:forall st g argv,YfLL g=true ->YN st g argv ->YcE YPt s P st g argv).
{ intros st g argv Built Here x b ls rt o y At(Bx&Sx&Ax)En Body Good.
pose proof(YP _ _(proj1 M)_ _ At)as Cx;destruct En as(vs&_&Found&_);rewrite Cx in Found.
split;[exact(YfLN(set_locals ls(dec_clock x))y g vs b ls rt o ev rec Built Cx Found Body Good(Ysm x _ ev rec eq_refl Bx))|].
destruct(YfLM _ Built)as(Read&Noerr&Keys).
split;[rewrite(Ybx(strlit "scratch_ptr")7 g((proj1(forallb_forall _ _))Keys(strlit "scratch_ptr")ltac:(cbn;tauto))vs b ls rt Found(set_locals ls(dec_clock x))y o Cx Body);exact Sx|].
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- transitivity(memory x addr);[|exact Ax];exact(YdXn b(set_locals ls(dec_clock x)) (YiB addr(memory x addr))6 Cx g vs b ls rt Read Found _ y rv(reached_root _ _)Body eq_refl).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(YjP 6 g Noerr vs b ls rt Found(set_locals ls(dec_clock x))y ex Cx Body). }
assert(Special:forall q,YfLQ q=true ->YdW YPt s P q).
{ intros q Check x o y At(Bx&Sx&Ax)Body Good;destruct(YfLR q Check)as(args&Eq);subst q.
pose proof(YP _ _(proj1 M)_ _ At)as Cx.
assert(Normal:normal_or_return o).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yke _(YjP 6) (panLang.Call(Some(None,None))(strlit "memcpy")args)ltac:(vm_compute;reflexivity)x y _ Cx Body). }
destruct(YbC _ _ _ _ _ Body Normal)as(_&_&_&_&_&_&_&_&_& -> &_).
destruct(call_none _ _ _ _ Body)as(b&ls&rt&rv&out&En&Copy& ->).
assert(Keep:forall a,mcopy_record_addr a ->memory out a=memory x a).
{ intros a Region;exact(Qbu.YgR b(set_locals ls(dec_clock x))a Cx
(YdOG x args b ls rt a Cx En(Avoid _ args x At Check(conj eq_refl eq_refl)Bx Sx a Region))
(_,set_locals ls(dec_clock x))(reached_root _ _)(Qbu.checked_callee _ _ _ _ _ _ Cx En)_ out Copy). }
assert(Gm:globals out=globals x).
{ destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;exact(YNx(set_locals ls(dec_clock x))out _ Cx Copy). }
split;[|split;[change(FLOOKUP(globals out)(strlit "scratch_ptr")=Some(ValWord tp));rewrite Gm;exact Sx|exact(eq_trans(Keep addr Protect)Ax)]].
apply(YfLK x _ ev rec);[| |exact Bx].
- intros key _;destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;change(FLOOKUP(globals out)key=FLOOKUP(globals x)key);rewrite(YNx(set_locals ls(dec_clock x))out _ Cx Copy);reflexivity.
- intros off Fit;apply Keep;right;rewrite Yq by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
exact(proj2(proj2(YAa YPt s P T _(YoW _ _ P T YfLL C M 5)M YfLQ Special YPt temporary_heap_effects s r t(reached_root _ _) (conj Live(conj Tp eq_refl))Run Flow))).
Qed.
End RecordScope.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbM QbC0 Qav Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCK QbCG QbCJ QbCH Qcz Qbe Qcm Qr7 Qad QdI Qe8 QqL Qo0 Qae Qaf QbDm Qng Qi7 Qnz Qnt QbDp QbCL QbDq QbDr Qx6 QUX QDe QlH Qb3 Qj8 QgA Qh7 QgF QPb QbCg Qon QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F QdJ Qjp Qrs QCY QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QRi QbCR QdP QadE QeF Qe2 QbCV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QwH QbCW Qgw Qu5 QDS Qgn Qbw QJs QKI QbCO QgF QkM QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp Qah QbX Qad Qae Qaa QdB Qf4 Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU QhL QeY Qeo Qkf QeZ QaJ Qlu QaE Qat Qbq Qag Qj7 QkW QiV Qnr QlJ.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QyK QlH QbBs Qd8 QbC6 QbC3.
Import QbC7 QbCI QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.
Import Parameters.
Import QT QN QJ Qap QZ QbC9 QU QdX QdI Qo0 QhP QqB QbM QdH QaF QQ Qbz QcA.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV.


Import QbBn QTS QbBq QbBr QbBs Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbM QbC0 Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qel Qa2 QjD Qi7 Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m.
Import SourceSemantics.
Import Qi7 QbCr QqB QbCs QbCt QbCu QTj.
Import list.
Import alist.
Import extra.
Local Opaque Yi guestAst evaluate dispatcher.

Definition YfVa f:=YVL f||bool_decide(f=strlit "extend_memory_cost2").
Example mcopy_rule_checked:Yj3 YfLU(effect_function YfVa 5)Yvx=true.
Proof. vm_compute;destruct excluded_middle_informative;[reflexivity|exfalso;apply n;reflexivity]. Qed.

 
Lemma YfVb {F}(start e y:state 64 F)(ev rec hp0 cur gas:word 64)(P:state 64 F->Prop)o:
panSem.code start=Yi ->reached QG.entry_call start Yvx e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcE Yvx e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yay u ev rec ->Yad u ev ->Y8 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yc9,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,globals z=globals x ->(forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a) ->
Yay x ev rec ->Yay z ev rec ->P x ->P z) ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
Yo e hp0 ->w2n hp0<=scratchStart ->
P e ->Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yvx,e)=(o,y) ->YaW o ->P y.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT L G G2 Al Lim He High Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjm e x ev rec/\Yo x hp0).
assert(T2:forall x z,Yy z=Yy x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx);split;[exact(Same x z D Px)|split;[exact(YDl e x z ev rec D Bx)|unfold Yo in*;rewrite(f_equal snd D:globals z=globals x);exact Hx]]. }
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine(proj1(YAa Yvx e Q T _(YoW _ _ Q T YfVa _ M 5)M YfLU _ Yvx mcopy_rule_checked e o y(reached_root _ _)
(conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))He))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfVa,YVL in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Cost].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yj7 Yvx e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 Look)as ->.
exact(Y3x(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
*unfold Yo in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yj7 Yvx e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
*unfold Yo in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yj7 Yvx e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
*unfold Yo in*;rewrite K by(cbn;tauto);exact Hx.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YMR Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YOS _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yke _(YjP 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yo in*;rewrite Kz by(vm_compute;tauto);exact Hx.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Vx(Ybp _ _ _)Body)as(Mf&Gf).
apply(T2 x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact(conj Px(conj(conj Bk(conj Bf Ba))Hx))].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
- intros q Check x r z At(Px&Bx&Hx)Body Fl;apply YfLV in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
pose proof(YfVZ x z r Cx Body Fl)as ->.
destruct(YfVY x z hp0 Cx Hx Body)as(Hz&Ko).
assert(Gz:globals z=globals x).
{ apply fmap_eq_flookup;intro key;destruct(decide(key=strlit "heap_ptr"))as[->|Nk];[|exact(Ko key Nk)].
unfold Yo in Hz,Hx;rewrite Hz,Hx;reflexivity. }
pose proof Bx as(Bk&Bf&Ba).
pose proof(proj1(proj2(proj1 Bk)))as(bb&cc&tp&_&_&Tp&Tr&_).
assert(Keep:forall a,(w2n a+8<=w2n hp0 \/w2n rec<=w2n a) ->memory z a=memory x a).
{ intros a Prot.
refine(temporary_record_cell x ev rec hp0 tp Mx Fr Gap Tp _ z None a Body Fl(conj(proj1(proj1 Bk))Bf)Prot).
intros q args x' AtQ Mark Here' Stack Spx a' Prot'.
destruct mcopy_scope as(Outside&Closed&RootS).
pose proof(YMG _ _ _ _ _ _ Outside Closed RootS(proj1 M)(Yn _ _ _ _ _ _ At AtQ)Mark)as Lex.
exact(mcopy_record_word e x' q args ev rec _ cur _ gas _ hp0 a' tp M Fr(proj1(proj1 Se))(Ybp _ _ _)(Ybp _ _ _)L(Ybp _ _ _)
G G2 Al Lim He High Lex Here'(proj2 Stack)(proj2(proj2(proj2(proj1 Stack))))Spx Tr Rlo Prot'). }
assert(Bz:Yjm e z ev rec)by(apply(Y5g e x z ev rec Fr Gap Gz);[intros a A;apply Keep;right;exact A|exact Bx]).
split;[exact(HT x z Gz Keep(proj1 Bk)(proj1(proj1 Bz))Px)|split;[exact Bz|exact Hz]].
Qed.

 
Definition YfVc {F}(origin x:state 64 F)ev rec(hp0:word 64):=
Ya3 x ev rec/\(forall k,List.In k YfNj ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=w2n hp0 ->memory x a=memory origin a.
Lemma YfVd {F}(origin x y:state 64 F)ev rec hp0:
Yy y=Yy x ->YfVc origin x ev rec hp0 ->YfVc origin y ev rec hp0.
Proof.
intros D(St&Kx&W);split;[exact(YhZ x y ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals y=globals x);exact(Kx k In).
- intros a A;rewrite(f_equal fst D:memory y=memory x);exact(W a A).
Qed.
Lemma YfVe {F} root(st origin:state 64 F)ev rec hp0:
mapped st ->YH ev ->w2n hp0<=scratchStart ->forall site f args,YcH f=true ->YN site f args ->
YcE root st(fun x=>YfVc origin x ev rec hp0)site f args.
Proof.
intros M Fr High site f args Ch Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
destruct(YDi root st x ev rec M Fr site f args Ch Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(YfNl k I))(Kx k I))(fun a A=>eq_trans(Wu a(N.le_trans _ _ _ A High))(Wx a A)))).
Qed.

Lemma YfVf {F}(start e y:state 64 F)ev rec a v cur gas o:
panSem.code start=Yi ->reached QG.entry_call start Yvx e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YlN ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yad e ev ->Y8 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
cellP e ev rec a v ->evaluate(Yvx,e)=(o,y) ->YaW o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Rlo Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YfVb start e y ev rec hp0 cur gas _ o Cs Root M Fr Gap Rlo(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Lc Gc Gc2 Alc Rfc Ptr High Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YB6 _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros x z Gz Keep Sx Sz(W&Ba&Old).
assert(Fk:forall q,q<=232 ->Yj z ev q=Yj x ev q)by(intros q Q;unfold Yj;apply Keep;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Ba b0 c0 B0 C0)|rewrite Keep by(right;exact Ra);exact Old]].
Qed.
Lemma YfVg {F}(start e y:state 64 F)ev rec l cur gas o:
panSem.code start=Yi ->reached QG.entry_call start Yvx e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad e ev ->Y8 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
placeP e ev rec l ->evaluate(Yvx,e)=(o,y) ->YaW o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Rlo Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YfVb start e y ev rec hp0 cur gas _ o Cs Root M Fr Gap Rlo(fun x z E=>placeP_data x z ev rec l E)_ _ _ Lc Gc Gc2 Alc Rfc Ptr High Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Y3w _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W&Pl&L88)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros x z Gz Keep Sx Sz(W&Pl&L88).
assert(Fk:forall q,q<=232 ->Yj z ev q=Yj x ev q)by(intros q Q;unfold Yj;apply Keep;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Pl b0 c0 B0 C0)|rewrite Fk by lia;exact L88]].
Qed.
Lemma YfVh {F}(start origin e y:state 64 F)ev rec hp0 cur gas o:
panSem.code start=Yi ->reached QG.entry_call start Yvx e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yay e ev rec ->Yad e ev ->Y8 e ->
Yo e hp0 ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
YfVc origin e ev rec hp0 ->evaluate(Yvx,e)=(o,y) ->YaW o ->YfVc origin y ev rec hp0.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena Ptr Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Arena as(hp1&fp0&sp0& (Ptr1&_&_) & (_&High&_)).
unfold Yo in Ptr;rewrite Ptr in Ptr1;injection Ptr1 as<-.
refine(YfVb start e y ev rec hp0 cur gas _ o Cs Root M Fr Gap Rlo(fun x z E=>YfVd origin x z ev rec hp0 E)_ _ _ Lc Gc Gc2 Alc Rfc Ptr High Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(YfVe _ e origin ev rec hp0 M Fr High site f args Sf Here).
- intros u z amount rv Mu(Su0&Ku0&Wu0)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&Kz&_&Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(YfNm k I))(Ku0 k I))(fun a A=>eq_trans(Lz a(N.le_trans _ _ _ A High))(Wu0 a A)))).
- intros x z Gz Keep Sx Sz(S0&K0&W0).
split;[exact(proj1 Sz)|split;[intros k I;rewrite Gz;exact(K0 k I)|intros a A;rewrite Keep by(left;exact A);exact(W0 a A)]].
Qed.
Lemma YfVi {F}(start origin e y:state 64 F)ev rec cur gas o:
panSem.code start=Yi ->reached QG.entry_call start Yvx e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad e ev ->Y8 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
Ydw origin e ev rec ->evaluate(Yvx,e)=(o,y) ->YaW o ->Ydw origin y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YfVb start e y ev rec hp0 cur gas _ o Cs Root M Fr Gap Rlo(fun x z E=>Yrf origin x z ev rec E)_ _ _ Lc Gc Gc2 Alc Rfc Ptr High Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Yj7 _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0&Ob)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros x z Gz Keep Sx Sz(S0&Ob).
split;[exact Sz|intros a A;rewrite Keep;[exact(Ob a A)|right]].
destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.


Example mcopy_nullary:exists c,Ygc(n2w 94)dispatcher=Some(c,Some(Yld(strlit "op_mcopy"))).
Proof. vm_compute;eexists;reflexivity. Qed.

Theorem YfVj input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 94)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YlN ev rec a ->YeC ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yad s ev ->Y8 s ->cellP s ev rec a(memory s a) ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Rlo Cls Hand Ra N32 N40 Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfPF input ctxt s0 k s t ev rec(n2w 94)(strlit "op_mcopy")Yvx a D mcopy_nullary mcopy_lookup);
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfVf start _ y ev rec a(memory s a)cur gas o Cs Inside M Fr Gap Rlo Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.

Theorem YfVk input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 94)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad s ev ->Y8 s ->placeP s ev rec l ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Rlo Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfPG input ctxt s0 k s t ev rec l(n2w 94)(strlit "op_mcopy")Yvx D mcopy_nullary mcopy_lookup);
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfVg start _ y ev rec l cur gas o Cs Inside M Fr Gap Rlo Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.

Theorem YfVl input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec hp0 cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 94)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->Yo s hp0 ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp0 ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Ptr Lc Gc Gc2 Alc Rfc Call;pose proof(proj1 Sx)as St;set(en:=Ya0 s(n2w 94))in*.
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YfVc s z ev rec hp0).
{ intros z r Run Good;destruct mcopy_nullary as(cost&R);pose proof mcopy_lookup as Fn.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_mcopy")[]Yvx FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Yvx(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>YfVc s x ev rec hp0)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YfVd s x y ev rec hp0));[|exact Run|exact Good].
intros y o Body Flow;apply(YfVh start s(set_locals FEMPTY(dec_clock en))y ev rec hp0 cur gas o Cs Inside M Fr Gap Low Sx Buf Arena Ptr Lc Gc Gc2 Alc Rfc(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfNj)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yiy)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YhZ z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YhZ u t ev rec(f_equal(@Yy HostMemory.HostMemory)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
pose proof Arena as(hp1&fp1&sp1& (Ptr1&_&_) & (_&High&_));unfold Yo in Ptr;rewrite Ptr in Ptr1;injection Ptr1 as<-.
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

Theorem YfVm input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 94)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yay s ev rec ->Yad s ev ->Y8 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Lc Gc Gc2 Alc Rfc Call;set(en:=Ya0 s(n2w 94)).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Y5a s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct mcopy_nullary as(cost&R);pose proof mcopy_lookup as Fn.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_mcopy")[]Yvx FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Yvx(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>Ydw s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Yrf s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfVi start s(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Rlo Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(fun _ _=>eq_refl))Body);destruct o;exact Flow||contradiction.
Qed.

Import QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m.
Import SourceSemantics.
Import Qi7.
 
Theorem YfVn input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 94)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Yad a ev ->Y8 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(YA,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfVk input ctxt s0 k a out ev rec l cur gas D Root Fetch M Fe Gap Low Buf Arena(conj Sx(conj Pl L88))Lc Gc Gc2 Alc Rfc Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfVl input ctxt s0 k a out ev rec hp cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Hp Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
pose proof(proj2(YfVm input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Gap Low Sx Buf Arena Lc Gc Gc2 Alc Rfc Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->
w2n bs+72<=w2n x/\w2n x+8<=w2n hp).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBF a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeK a ev rec Act)|exact(YeK a p r(Tl p r I))]).
destruct(YGR a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
apply(YR5 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJo a ev rec hp x(YeK a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S2).
+pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNZ ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YQi ->Ylw(w2n ev+i)8 x).
{ intros i I;unfold Ylw;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfVj input ctxt s0 k a out ev rec x cur gas D Root Fetch M Fe Gap Low Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Lc Gc Gc2 Alc Rfc Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S2).
Qed.

Theorem YfVo input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 94)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yad a ev ->Y8 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(YA,a)=(None,out) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfVl input ctxt s0 k a out ev rec hp0 cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Hp0 Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yz)as Hl;change(w2n Yz)with scratchStart in Hl;lia).
apply(YfNt a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfNu a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yiz 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(X8:w2n x+8<=w2n hp0)by lia.
exact(Wint x X8).
+intros hp Hp addr A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yz)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(X8:w2n addr+8<=w2n hp0)by(unfold Yo in Hp0;rewrite H in Hp0;injection Hp0 as E;rewrite<-E;lia).
exact(Wint addr X8).
- exact(proj2(YfVm input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Gap Low Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i YQi ->Ylw(w2n ev+i)8 x).
{ intros i I;unfold Ylw;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfVj input ctxt s0 k a out ev rec x cur gas D Root Fetch M Fe Gap Low Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj Ba eq_refl))Lc Gc Gc2 Alc Rfc Call).
- exact C.
Qed.
End QpA.

Module QbDs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qxu QgC QCc QDt QbU Q5Q Qay8 Q4A Qax Qox QAD Qos QiA.
Open Scope N_scope.
 
Definition YfVp(f:funname):bool:=bool_decide(f=strlit "charge_gas") ||YeSw f.


Local Example scratch_room:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Example charge_decl:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YfVq {F}(s:state 64 F)args bd ls rt ev c:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
QJ.entry_call s(strlit "charge_gas")args bd ls rt ->YH ev ->(w2n c<w2n ev \/w2n ev+280<=w2n c) ->
YeW bd(set_locals ls(dec_clock s))c.
Proof.
intros C Ev En Fr Out;pose proof En as(vs&_&L&_).
pose proof(Yai _ _ _ _ _ _ _ _ _ C charge_decl L)as ->.
apply(YBA(Yh guestFn_charge_gas)(set_locals ls(dec_clock s))ev(Ydr[])[64;184]c C Ev
(YyU[]0 eq_refl)(Ywf[]_ eq_refl)eq_refl).
intros i I E;destruct(Ytu ev Fr)as(Hi&_).
assert(Ii:i<280)by(destruct I as[<-|[<-|[]]];lia).
pose proof(Yq ev i ltac:(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia))as O.
subst c;rewrite O in Out;lia.
Qed.




 


Fixpoint hc_callees(p:prog 64):list funname:=match p with
|Dec _ _ _ b|While _ b=>hc_callees b|Seq a b|If _ a b=>hc_callees a++hc_callees b|DecCall _ _ g _ b=>g::hc_callees b
|panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>hc_callees h|_=>[]end|_=>[]end.
Definition YfVr(f:funname)(l:list funname):=existsb(fun g=>bool_decide(g=f))l.
Definition YfVs:=map(fun it=>(fst it,hc_callees(fst(snd(snd it)))))(functions guestAst).
Fixpoint hc_grow(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_grow n(bad++map fst(filter(fun it=>negb(YfVr(fst it)bad) &&existsb(fun g=>YfVr g bad)(snd it))YfVs))end.









 
End QbDs.

Module QbDt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qxu QgC QCc QDt QiA Q4A Qay8 Q5Q Qox Qax QAD Qnf QbDs Qm6 QAO Qwz.
Open Scope N_scope.
 
Definition sbW(f:funname):bool:=false.
Definition sbreq(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=None.
Definition sbspec(f:funname):list(nat*N):=if bool_decide(f=strlit "st_be32")then[(0%nat,4)]else if bool_decide(f=strlit "st_be64")then[(0%nat,8)]else[].
Definition sbL:=callees(bodyof(strlit "st_be64")).
Definition sbS(f:funname):bool:=existsb(fun g=>bool_decide(g=f))sbL.
Definition sb_mark(p:prog 64):bool:=match p with
|panLang.Store de _=>match Yjn de with Some _=>true|None=>false end
|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "alloc") |_=>false end.
Local Example sb_ok:chk sbW sbreq sbspec sbS[] [] [(strlit "p",8)] [] (bodyof(strlit "st_be64"))=true/\
forallb(fcheck sbW sbreq sbspec sbS[])sbL=true/\
forallb(YaG sb_mark sbS)(functions guestAst)=true/\excludes_site sb_mark sbS(bodyof(strlit "st_be64"))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example helper_decls:
FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(bodyof(strlit "st_be64"),One)) /\
FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)) /\
FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example scratch_room2:scratchStart+32<dimword 64.
Proof. vm_compute;reflexivity. Qed.

Definition sbL32:=callees(bodyof(strlit "st_be32")).
Definition sbS32(f:funname):bool:=existsb(fun g=>bool_decide(g=f))sbL32.
Local Example sb32_ok:chk sbW sbreq sbspec sbS32[] [] [(strlit "p",4)] [] (bodyof(strlit "st_be32"))=true/\
forallb(fcheck sbW sbreq sbspec sbS32[])sbL32=true/\
forallb(YaG sb_mark sbS32)(functions guestAst)=true/\excludes_site sb_mark sbS32(bodyof(strlit "st_be32"))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example sb32_decl:FLOOKUP Yi(strlit "st_be32")=Some([(strlit "p",One);(strlit "v",One)],(bodyof(strlit "st_be32"),One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem st_be64_writes {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "st_be64")args bd ls rt ->
forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+8<=scratchStart ->scratchStart<=w2n c ->
YeW bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct sb_ok as(Root&Fl&Cl&X);destruct helper_decls as(Ds&_).
destruct(Ydh s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yi)by exact C.
pose proof scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be64"))en(DecCall y sh(strlit "alloc")args' tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(YaT sb_mark sbS Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be64"))en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart[(strlit "p",8)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room. }
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS f=true ->fcheck sbW sbreq sbspec sbS[]f=true).
{ intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(YfLD sbW(bodyof(strlit "st_be64"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(Yjn de)as[k|]eqn:K.
+exfalso;pose proof(YaT sb_mark sbS Cl _ _ _ _ Ce X(YjR _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+pose proof(Y8O sbW sbreq sbspec sbS[]scratchStart _ en[] [(strlit "p",8)]Ce Hd(N.le_refl _)HAall Root HG Ro Rs Fall b0 e1 de dv u dst v A K D V)as Le.
rewrite LENGTH_length in Le.
apply YdJI;[unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|lia].
- intros b0 e1 de dv u dst A D E.
pose proof(YdjP sbW sbreq sbspec sbS[]scratchStart _ en[] [(strlit "p",8)]Ce Hd(N.le_refl _)HAall Root HG Ro Rs Fall b0 e1 de dv u dst A D)as Le.
pose proof(YeQR dst)as Al;subst c;lia.
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.

Theorem st_be32_writes {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "st_be32")args bd ls rt ->
forall d e0,nth_error args 0=Some d ->eval s d=Some(ValWord e0) ->w2n e0+4<=scratchStart ->scratchStart<=w2n c ->
YeW bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct sb32_ok as(Root&Fl&Cl&X);pose proof sb32_decl as Ds.
destruct(Ydh s _ args bd ls rt _ _ _ 0%nat(strlit "p")d C En Ds eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yi)by exact C.
pose proof scratch_room2 as Hd0.
assert(Hd:scratchStart<dimword 64)by lia.
assert(HAall:forall y sh args' tl(u:state 64 F),reached(bodyof(strlit "st_be32"))en(DecCall y sh(strlit "alloc")args' tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args' tl u R;exfalso;pose proof(YaT sb_mark sbS32 Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M. }
assert(HG:forall q(u:state 64 F),reached(bodyof(strlit "st_be32"))en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(Ro:okH scratchStart[(strlit "p",4)]en).
{ intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room. }
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
assert(Fall:forall f,sbS32 f=true ->fcheck sbW sbreq sbspec sbS32[]f=true).
{ intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I). }
apply(YfLD sbW(bodyof(strlit "st_be32"))en c).
- intros b0 e1 de dv u dst v A D V.
destruct(Yjn de)as[k|]eqn:K.
+exfalso;pose proof(YaT sb_mark sbS32 Cl _ _ _ _ Ce X(YjR _ _ _ _ _ _ _ A))as M;cbn[sb_mark]in M;rewrite K in M;discriminate M.
+pose proof(Y8O sbW sbreq sbspec sbS32[]scratchStart _ en[] [(strlit "p",4)]Ce Hd(N.le_refl _)HAall Root HG Ro Rs Fall b0 e1 de dv u dst v A K D V)as Le.
rewrite LENGTH_length in Le.
apply YdJI;[unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|lia].
- intros b0 e1 de dv u dst A D E.
pose proof(YdjP sbW sbreq sbspec sbS32[]scratchStart _ en[] [(strlit "p",4)]Ce Hd(N.le_refl _)HAall Root HG Ro Rs Fall b0 e1 de dv u dst A D)as Le.
pose proof(YeQR dst)as Al;subst c;lia.
- intros b0 e1 p s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
Qed.


Lemma YfVt args rs:wreq1(strlit "memzero")args=Some rs ->exists d n w,args=[d;n] /\cval n=Some w/\rs=[(d,w2n w)].
Proof.
unfold wreq1;rewrite(proj2(bool_decide_spec _)eq_refl);destruct args as[|d[|n[|x l]]];try discriminate.
unfold cn;destruct(cval n)as[w|]eqn:Cv;cbn;[intros[= <-];exists d,n,w;auto|discriminate].
Qed.
Lemma YfVu args rs:wreq1(strlit "memcpy")args=Some rs ->exists d sr n w,args=[d;sr;n] /\cval n=Some w/\rs=[(d,w2n w)].
Proof.
assert(B1:bool_decide(strlit "memcpy"=strlit "memzero")=false)by(vm_compute;reflexivity).
unfold wreq1;rewrite B1,(proj2(bool_decide_spec _)eq_refl);destruct args as[|d[|sr[|n[|x l]]]];try discriminate.
unfold cn;destruct(cval n)as[w|]eqn:Cv;cbn;[intros[= <-];exists d,sr,n,w;auto|discriminate].
Qed.
Lemma YfVv args rs:wreq1(strlit "st_be64")args=Some rs ->exists d v,args=[d;v] /\rs=[(d,8)].
Proof.
assert(B1:bool_decide(strlit "st_be64"=strlit "memzero")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "st_be64"=strlit "memcpy")=false)by(vm_compute;reflexivity).
unfold wreq1;rewrite B1,B2,(proj2(bool_decide_spec _)eq_refl);destruct args as[|d[|v[|x l]]];try discriminate.
intros[= <-];exists d,v;auto.
Qed.

Lemma YfVw args rs:wreq1(strlit "st_be32")args=Some rs ->exists d v,args=[d;v] /\rs=[(d,4)].
Proof.
assert(B1:bool_decide(strlit "st_be32"=strlit "memzero")=false)by(vm_compute;reflexivity).
assert(B2:bool_decide(strlit "st_be32"=strlit "memcpy")=false)by(vm_compute;reflexivity).
assert(B3:bool_decide(strlit "st_be32"=strlit "st_be64")=false)by(vm_compute;reflexivity).
unfold wreq1;rewrite B1,B2,B3,(proj2(bool_decide_spec _)eq_refl);destruct args as[|d[|v[|x l]]];try discriminate.
intros[= <-];exists d,v;auto.
Qed.






 
Definition YfVx(f:funname):bool:=YfVp f||bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "st_be64") ||bool_decide(f=strlit "st_be32").
Definition YfVy(p:prog 64):bool:=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>isW1 f&&negb(YfVx f) |_=>false end.
Definition YfVz:=filter(fun it=>negb(YfVx(fst it)))YfVs.
Fixpoint hc_grow2(n:nat)(bad:list funname):=match n with O=>bad
|S n=>hc_grow2 n(bad++map fst(filter(fun it=>negb(YfVr(fst it)bad) &&existsb(fun g=>YfVr g bad)(snd it))YfVz))end.
Definition YfW0:=Eval vm_compute in hc_grow2 40(filter(fun f=>isW1 f&&negb(YfVx f))(map fst(functions guestAst))).
Definition YfW1 f:=negb(YfVr f YfW0).
Local Example hard2_closed:forallb(YaG YfVy YfW1)(functions guestAst)=true/\
forallb(fun r=>excludes_site YfVy YfW1(bodyof r))closed=true.
Proof. vm_compute;split;reflexivity. Qed.

 
End QbDt.

Module QbDu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qxu QgC QCc QDt QiA Q4A Qay8 Q5Q Qox Qax QAD Qnf QbDs Qm6 QAO Qwz QbDt.
Open Scope N_scope.
 
Definition isWu f:=bool_decide(f=strlit "st_be64").
Definition SuL:=[strlit "bswap64"].
Definition inSu f:=existsb(fun g=>bool_decide(g=f))SuL.
Definition YfW2 f:=existsb(fun g=>bool_decide(g=f))[strlit "bswap64";strlit "st_be64";strlit "st_be32"].
Local Example u_ok:chk isWu wreq1(fun _=>[])inSu[] [] [(strlit "out",32)] [] (bodyof(strlit "u256_to_be32"))=true/\
forallb(fcheck isWu wreq1(fun _=>[])inSu[])SuL=true/\
forallb(YaG sb_mark YfW2)(functions guestAst)=true/\excludes_site sb_mark YfW2(bodyof(strlit "u256_to_be32"))=true/\
FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(bodyof(strlit "u256_to_be32"),One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst evaluate dispatcher.

 
Theorem YfW3 {F} isW wreq spec inS(rb:prog 64)(en:state 64 F)en0 c:
code en=Yi ->chk isW wreq spec inS[] []en0[]rb=true ->(forall f,inS f=true ->fcheck isW wreq spec inS[]f=true) ->
okH scratchStart en0 en ->
(forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
(forall de dv(u:state 64 F),reached rb en(panLang.Store de dv)u ->Yjn de=None) ->
(forall b0 e0 p s f args bd ls rt,act isW rb en b0 e0 p s ->YN p f args ->isW f=true ->QJ.entry_call s f args bd ls rt ->
(exists rs,wreq f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=scratchStart) ->
YeW bd(set_locals ls(dec_clock s))c) ->
scratchStart<=w2n c ->YeW rb en c.
Proof.
intros Ce Root Fall Ro HAall NoEv Calls Hc.
pose proof QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall q(u:state 64 F),reached rb en q u ->okG scratchStart[]u)by(intros q u _ g c0 p0[]).
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
apply(YfLD isW rb en c).
- intros b0 e1 de dv u dst v A D V.
pose proof(NoEv de dv u(YjR _ _ _ _ _ _ _ A))as K.
pose proof(Y8O isW wreq spec inS[]scratchStart rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG Ro Rs Fall b0 e1 de dv u dst v A K D V)as Le.
rewrite LENGTH_length in Le.
apply YdJI;[unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|lia].
- intros b0 e1 de dv u dst A D E.
pose proof(YdjP isW wreq spec inS[]scratchStart rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG Ro Rs Fall b0 e1 de dv u dst A D)as Le.
pose proof(YeQR dst)as Al;subst c;lia.
- intros b0 e1 p s f args bd ls rt A Here Wf En.
exact(Calls b0 e1 p s f args bd ls rt A Here Wf En
(YdjQ isW wreq spec inS[]scratchStart rb en[]en0 Ce Hd(N.le_refl _)HAall Root HG Ro Rs Fall b0 e1 p s f args A Here Wf)).
Qed.

Theorem YfW4 {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "u256_to_be32")args bd ls rt ->
forall d e0,nth_error args 1=Some d ->eval s d=Some(ValWord e0) ->w2n e0+32<=scratchStart ->scratchStart<=w2n c ->
YeW bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d e0 Nd Ed Room Hc;destruct u_ok as(Root&Fl&Cl&X&Du).
destruct(Ydh s _ args bd ls rt _ _ _ 1%nat(strlit "out")d C En Du eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yi)by exact C.
apply(YfW3 isWu wreq1(fun _=>[])inSu _ en[(strlit "out",32)]c Ce Root).
- intros f M;apply existsb_exists in M as(g&I&E);apply bool_decide_spec in E;subst g;exact(proj1(forallb_forall _ _)Fl f I).
- intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room.
- intros y sh args' tl u R;exfalso;pose proof(YaT sb_mark YfW2 Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M.
- intros de dv u R;pose proof(YaT sb_mark YfW2 Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;
destruct(Yjn de);[discriminate M|reflexivity].
- intros b0 e1 p0 s0 f args' bd' ls' rt' A Here Wf En'(rs&Wq&Rg).
unfold isWu in Wf;apply bool_decide_spec in Wf;subst f.
pose proof(YP _ _ Ce _ _(YjR _ _ _ _ _ _ _ A))as Cs.
destruct(YfVv args' rs Wq)as(d' &v& -> & ->).
destruct(Ydh s0 _[d';v]bd' ls' rt' _ _ _ 0%nat(strlit "p")d' Cs En'(proj1 QbDt.helper_decls)eq_refl eq_refl)as(w&_&Ew&_).
exact(st_be64_writes s0 _ bd' ls' rt' c Cs En' d' w eq_refl Ew(Rg d' 8 w(or_introl eq_refl)Ew)Hc).
- exact Hc.
Qed.
End QbDu.

Module QbDv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QEO QiA QoL Qah QCw.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QiA Qt9 QBe QDH QET LinDom LinRel Qab QaD QE2 Qa0 QsE QdZ.
Local Opaque Yi guestAst evaluate.
 
Import QEc.
Open Scope N_scope.
 
Definition is_one(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition WMAX:N:=18446744073709551615.
Definition iassignW(sh:shape)(ie:ienv)(R:list lin)(y:varname)(e:exp 64):ienv:=
match iget(iassignR ie R y e)y with Some _=>iassignR ie R y e|None=>if is_one sh then iset ie y(0,WMAX)else iassignR ie R y e end.
Lemma one_word(v:panSem.v 64)sh:is_one sh=true ->sh=shape_of v ->exists w,v=ValWord w.
Proof. intros O S;destruct sh;try discriminate O;destruct v as[[w]|xs|nm xs];[exists w;reflexivity|discriminate S|discriminate S]. Qed.
Lemma YfW5(w:word 64):0<=w2n w<=WMAX.
Proof. pose proof(w2n_lt w)as L;change(dimword 64)with 18446744073709551616 in L;unfold WMAX;lia. Qed.
Section ProvRn.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Fixpoint chkRn(se:senv)(env:renv)(lr:lrE)(ix:renv)(ie:ienv)(p:prog 64):bool:=match p with
|Seq a b=>chkRn se env lr ix ie a&&(exitsS ie a||
chkRn se(ck(fun k=>keeps_local k a)env)(postR ie a lr)(ck(fun k=>keeps_local k a)ix)(postS ie a)b)
|If g a b=>match gdec ie g with Some true=>chkRn se env(gaddR true ie g lr)ix(refT[]g ie)a|Some false=>chkRn se env(gaddR false ie g lr)ix(refFS g ie)b
|None=>chkRn se env(gaddR true ie g lr)ix(refT[]g ie)a&&chkRn se env(gaddR false ie g lr)ix(refFS g ie)b end
|While g b=>match ifix(fun J0=>post[]b(refT[]g J0))8 ie with
|Some J=>chkRn se(ck(fun k=>keeps_local k b)env)(gaddR true J g(ckR(fun k=>keeps_local k b)lr))(ixadd g(ck(fun k=>keeps_local k b)ix))(refT[]g J)b|None=>false end
|Dec y sh e b=>chkRn((y,sh)::se)(decI stat y e env ie)(decR y e env ie lr)(ck(neqv y)ix)(iassignW sh ie(snd lr)y e)b
|DecCall y sh f args b=>cokR isW alts inS stat prel prr env lr ix ie f args&&chkRn((y,sh)::se)(cbdcA y f args env ie)(cbdcR rrel y f args env ie lr)(ck(neqv y)ix)
(match rets f args ie with Some bd=>iset ie y bd|None=>if is_one sh then iset ie y(0,WMAX)else ikill y ie end)b
|panLang.Call o f args=>cokR isW alts inS stat prel prr env lr ix ie f args&&match o with Some(_,Some(_,(key,h)))=>chkRn(srem key se)(ck(neqv key)env)(ckR(neqv key)lr)(ck(neqv key)ix)(ikill key ie)h|_=>true end
|panLang.Store _ _=>true
|StoreByte _ _=>true
|_=>true end.
End ProvRn.
Section ProvRn2.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Lemma cokRn_of se env lr ix ie q f args:chkRn isW alts inS stat rets prel prr rrel se env lr ix ie q=true ->YN q f args ->cokR isW alts inS stat prel prr env lr ix ie f args=true.
Proof. intros A Here;destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[chkRn]in A;apply andb_true_iff in A;tauto. Qed.
End ProvRn2.
Section ActRn.
Variable isW:funname->bool.
Variable alts:funname->list(list(nat*N)*list(nat*(N*N))).
Variable inS:funname->bool.
Variable stat:renv.
Variable rets:funname->list(exp 64)->ienv->option(N*N).
Variable prel:funname->list(nat*plin).
Variable prr:funname->list plin.
Variable rrel:funname->list(plin*Z).
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis HR:forall(s:state 64 F)f args body ls rt val u ie lo hi,code s=Yi ->iok ie s ->rets f args ie=Some(lo,hi) ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Hypothesis HRR:forall(s:state 64 F)f args vs body ls rt val u,code s=Yi ->extra.OPT_MMAP(eval s)args=Some vs ->entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
forall pb,In pb(rrel f) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z.
Lemma chkRn_step se env lr ix ie p(s:state 64 F)q u:lreach b e p s ->chkRn isW alts inS stat rets prel prr rrel se env lr ix ie p=true ->
okH H env s ->okR H lr s ->okIx ix s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' lr' ix' ie',chkRn isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\okH H env' u/\okR H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros At A O OR Oi Ii So L;pose proof(Yc2 b e p s C At)as Cs.
destruct L;cbn[chkRn]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decI stat x e0 env ie),(decR x e0 env ie lr),(ck(neqv x)ix),(iassignW sh ie(snd lr)x e0);split;[exact A|split;[|split;[|split;[|split]]]].
+exact(decI_ok isW(fun _ _=>None)(fun _=>[])inS stat H env ie s x e0 val Hd O(HG _ _ At)Ii H0).
+exact(decR_ok H env ie lr s x e0 val Hd O Ii OR H0).
+apply(okIx_keep ix _ s _ Oi);intros k K;apply Ygt;exact(YrS x k K).
+unfold iassignW;destruct(iget(iassignR ie(snd lr)x e0)x);[exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0)|].
destruct(is_one sh)eqn:O1;[|exact(iassignR_ok s x e0 val ie(snd lr)Ii(proj2 OR)H0)].
destruct(one_word val sh O1 H1)as(w& ->);exact(YdjV x(0,WMAX)ie s w Ii(YfW5 w)).
+exact(YEp se s x sh val So(eq_sym H1)).
- exists se,env,lr,ix,ie;split;[tauto|split;[|split;[|split;[|split]]];assumption].
- destruct A as(_&A);apply orb_true_iff in A as[X|A];[exfalso;exact(exitsS_sound p ie s u X Ii H0)|].
exists se,(ck(fun k=>keeps_local k p)env),(postR ie p lr),(ck(fun k=>keeps_local k p)ix),(postS ie p);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(okH_keep H env _ s u O);intros k K;exact(YeG k(p,s)K None u H0(or_introl eq_refl)).
+exact(postR_ok H ie lr p s u Ii OR H0).
+apply(okIx_keep ix _ s u Oi);intros k K;exact(YeG k(p,s)K None u H0(or_introl eq_refl)).
+exact(postS_sound ie p s u Ii H0).
+exact(sok_SP se s u So(YEW(p,s)None u H0(or_introl eq_refl))).
- destruct(gdec ie g)as[[|]|]eqn:Gd.
+pose proof(YeR8 ie g s w true Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- exact(refT_ok[]g ie s w Ii(YsA s)H0 Gs).
*exfalso;apply negb_false_iff in Z;apply bool_decide_spec in Z;exact(Gs Z).
+pose proof(YeR8 ie g s w false Gd Ii H0)as Gs;cbn in Gs.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exfalso;apply negb_true_iff in Z;rewrite(proj2(bool_decide_spec _)Gs)in Z;discriminate Z.
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[exact A|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- subst w;exact(refFS_ok g ie s Ii H0).
+apply andb_true_iff in A.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
*exists se,env,(gaddR true ie g lr),ix,(refT[]g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s true g w Ii OR H0(eq_sym Z)).
-- apply negb_true_iff in Z;exact(refT_ok[]g ie s w Ii(YsA s)H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
*exists se,env,(gaddR false ie g lr),ix,(refFS g ie);split;[tauto|split;[exact O|split;[|split;[exact Oi|split;[|exact So]]]]].
-- exact(gaddR_ok H ie lr s false g w Ii OR H0(eq_sym Z)).
-- apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refFS_ok g ie s Ii H0).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydja(F:=F)_ _ _ _ Fx)as(Cl&Mono).
assert(Pw:true=negb(bool_decide(w=n2w 0)))by(destruct(bool_decide(w=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
exists se,(ck(fun k=>keeps_local k p)env),(gaddR true J g(ckR(fun k=>keeps_local k p)lr)),(ixadd g(ck(fun k=>keeps_local k p)ix)),(refT[]g J);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+exact(okR_same H _ s(dec_clock s)eq_refl(gaddR_ok H J _ s true g w(Mono s Ii)(okR_keep H lr _ s s OR(fun k _=>eq_refl))H0 Pw)).
+exact(Ydj8 g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+exact(refT_ok[]g J s w(Mono s Ii)(YsA s)H0 H1:iok _(dec_clock s)).
+intros x sh G;exact(So x sh G).
- destruct(ifix(fun J0=>post[]p(refT[]g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(Ydja(F:=F)_ _ _ _ Fx)as(Cl&Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0|- _=>
assert(NE:Y7F r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),(ckR(fun k=>keeps_local k p)lr),(ck(fun k=>keeps_local k p)ix),J;
split;[cbn[chkRn];rewrite(Ydjb _ 7 J Cl),!YdP9,ckR_idem;exact A|split;[|split;[|split;[|split]]]];
[apply(okH_keep H env _ s u O);intros k K;exact(YeG k(p,dec_clock s)K r u Ev NE)
|apply(okR_keep H lr _ s u OR);intros k K;exact(YeG k(p,dec_clock s)K r u Ev NE)
|apply(okIx_keep ix _ s u Oi);intros k K;exact(YeG k(p,dec_clock s)K r u Ev NE)
|refine(YdjY _ _ u Cl(Ydjf[](p,dec_clock s)(refT[]g J)r u eq_refl _(YsA _)Ev NE));exact(refT_ok[]g J s w(Mono s Ii)(YsA s)G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(YEW(p,dec_clock s)r u Ev NE))]end.
- destruct A as(_&A);exists(srem key se),(ck(neqv key)env),(ckR(neqv key)lr),(ck(neqv key)ix),(ikill key ie);split;[exact A|split;[|split;[|split;[|split]]]].
+apply(okH_keep H env _ s _ O);intros k K;rewrite Ygt by exact(YrS key k K);reflexivity.
+apply(okR_keep H lr _ s _ OR);intros k K;rewrite Ygt by exact(YrS key k K);reflexivity.
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Ygt by exact(YrS key k K);reflexivity.
+apply(Y23 key ie s _ Ii);intros k Nk;rewrite Ygt by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+apply(Y8m se s _ key So);intros x N;rewrite Ygt by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_&A);exists((key,sh)::se),(cbdcA key f args env ie),(cbdcR rrel key f args env ie lr),(ck(neqv key)ix),(match rets f args ie with Some bd=>iset ie key bd|None=>if is_one sh then iset ie key(0,WMAX)else ikill key ie end);split;[exact A|split;[|split;[|split;[|split]]]].
+assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite Ygt by exact(YrS key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdcA;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdcA;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(aconst ie a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w]).
{ lazymatch goal with En:entry_call s _ _ _ _ _|- _=>destruct En as(vs0&Av0&_)end.
cbn[extra.OPT_MMAP]in Av0|-*;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av0].
rewrite(YeR7 ie s a0 w v0 Ii Cw Ev0);reflexivity. }
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(YdOI s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as<- <-;rewrite YnF;intro Q;injection Q as<-;lia.
+assert(Kk:forall k,k<>key ->FLOOKUP(locals(set_var key val(set_locals(locals s)u)))k=FLOOKUP(locals s)k)
by(intros k Nk;rewrite Ygt by(intro Q;exact(Nk(eq_sym Q)));reflexivity).
destruct(okR_keep H lr(neqv key)s _ OR(fun k K=>Kk k(fun Q=>YrS key k K(eq_sym Q))))as(Om' &Rk').
destruct OR as(Om&Rk).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
pose proof En as En0;destruct En0 as(vs&Av&_);pose proof(HRR s f args vs body ls rt val u Cs Av En Ev)as Hr end.
unfold cbdcR;cbn[fst snd];split.
*apply okRm_app;[|exact Om'].
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|intros ? ? ? []].
apply bool_decide_spec in Fa;subst f.
destruct args as[|a0[|a1 rest]];try(intros ? ? ? []).
destruct(lb ie(snd lr)a0)as[[La Ua]|]eqn:Lb;[|intros ? ? ? []];destruct(memv key La)eqn:M;[intros ? ? ? []|].
cbn in Av;destruct(eval s a0)as[v0|]eqn:Ev0;[|discriminate Av];injection Av as<-.
destruct(YeRa ie(snd lr)s Ii Rk a0 _ _ Lb Ev0)as(nv& -> &l0&h0&El&_&Bl);cbn[fst]in El.
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return _),u)|- _=>
destruct(YdOI s u _ body ls rt nv val Cs En ltac:(cbn;rewrite Ev0;reflexivity)(HA key sh _ q s At)Ev)as(pp& -> &Bd)end.
intros x L px[Eq|[]];injection Eq as<- <-;rewrite YnF;intro Q;injection Q as<-.
exists l0;split;[rewrite(YeRg s _ La(fun k I=>Kk k(fun Q=>YeRh key La k M I(eq_sym Q))));exact El|lia].
*apply YeRx;[|exact Rk'].
refine(YeRw ie(snd lr)s args vs key(rrel f)_ Ii Rk Av _ Kk).
intros pb I;destruct(Hr pb I)as(w&pv& -> &Pv&B);exists w,pv;split;[apply YnF|split;assumption].
+apply(okIx_keep ix _ s _ Oi);intros k K;rewrite Ygt by exact(YrS key k K);reflexivity.
+destruct(rets f args ie)as[[lo hi]|]eqn:Rt.
*lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(HR s f args body ls rt val u ie lo hi Cs Ii Rt En Ev)as(w& -> &Bw)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(YdjV key(lo,hi)ie _ w Ii' Bw).
*destruct(is_one sh)eqn:O1;[|apply(Y23 key ie s _ Ii);intros k Nk;rewrite Ygt by(intro Q;exact(Nk(eq_sym Q)));reflexivity].
lazymatch goal with Hs:shape_of val=sh|- _=>destruct(one_word val sh O1(eq_sym Hs))as(w& ->)end.
assert(Ii':iok ie(set_locals(locals s)u))by(intros y lo' hi' I;exact(Ii y lo' hi' I)).
exact(YdjV key(0,WMAX)ie _ w Ii'(YfW5 w)).
+assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh|- _=>exact(YEp se _ key sh val So' Hs)end.
Qed.
Theorem chkRn_sound se env lr ix ie q(u:state 64 F):chkRn isW alts inS stat rets prel prr rrel se env lr ix ie b=true ->okH H env e ->okR H lr e ->okIx ix e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' lr' ix' ie',chkRn isW alts inS stat rets prel prr rrel se' env' lr' ix' ie' q=true/\okH H env' u/\okR H lr' u/\okIx ix' u/\iok ie' u/\sok se' u.
Proof.
intros A O OR Oi Ii So R;induction R as[|p s q u R IH L];[exists se,env,lr,ix,ie;exact(conj A(conj O(conj OR(conj Oi(conj Ii So)))))|].
destruct IH as(se' &env' &lr' &ix' &ie' &A' &O' &OR' &Oi' &Ii' &S');exact(chkRn_step se' env' lr' ix' ie' p s q u R A' O' OR' Oi' Ii' S' L).
Qed.
End ActRn.
End QbDv.

Module QbDw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qox QAD Qnf QbDs Qm6 QAO Qwz QbDt QbDu QvP QYD QqO QQ Qos QCc QDt QiA Q4A Qay8 Q5Q Qax Qxu QgC.
Import QA8 QEc QbDv LinRel Qt9 QBe QDH QET LinDom.
Open Scope N_scope.
 
Definition YfW6 {F}(s:state 64 F)(f:funname)(args:list(exp 64)):=
(f=strlit "memzero" ->forall d n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=scratchStart) /\
(f=strlit "memcpy" ->forall d src n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+w2n n<=scratchStart).
Definition prelB(f:funname):list(nat*plin):=
if bool_decide(f=strlit "memzero")then[(0%nat,(0%Z,[(1%nat,1%Z)]))]
else if bool_decide(f=strlit "memcpy")then[(0%nat,(0%Z,[(2%nat,1%Z)]))]else[].
Definition chkB(b:prog 64):bool:=chkRn(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelB(fun _=>[])(fun _=>[]) [] [] ([],[]) [] []b.
Local Example prelB_eq:prelB(strlit "memzero")=[(0%nat,(0%Z,[(1%nat,1%Z)]))] /\prelB(strlit "memcpy")=[(0%nat,(0%Z,[(2%nat,1%Z)]))].
Proof. vm_compute;split;reflexivity. Qed.
Theorem chkB_bulk {F}(e:state 64 F)b q s f args:chkB b=true ->code e=Yi ->
(forall y sh a tl(u:state 64 F),lreach b e(DecCall y sh(strlit "alloc")a tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach b e q s ->YN q f args ->YfW6 s f args.
Proof.
intros Ck Ce HA R Here.
pose proof QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall p(u:state 64 F),lreach b e p u ->okG scratchStart[]u)by(intros p u _ g c p0[]).
assert(HR:forall(u:state 64 F)g a body ls rt val z ie lo hi,code u=Yi ->iok ie u ->(fun _ _ _=>None)g a ie=Some(lo,hi) ->
entry_call u g a body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->exists w,val=ValWord w/\lo<=w2n w<=hi)
by(intros u g a body ls rt val z ie lo hi _ _ Q;discriminate Q).
assert(HRR:forall(u:state 64 F)g a vs body ls rt val z,code u=Yi ->extra.OPT_MMAP(eval u)a=Some vs ->entry_call u g a body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->
forall pb,In pb((fun _=>[]:list(plin*Z))g) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z)
by(intros u g a vs body ls rt val z _ _ _ _ pb[]).
destruct(chkRn_sound(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelB(fun _=>[])(fun _=>[])scratchStart b e Ce Hd(N.le_refl _)HA HG HR HRR
[] [] ([],[]) [] []q s Ck(fun x c p I=>match I with end)(okR_nil _ e)(okIx_nil _)(YeR3 _)(fun x sh G=>ltac:(discriminate G))R)
as(se&env&lr&ix&ie&A&O&OR&Oi&Ii&So).
pose proof(cokRn_of(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelB(fun _=>[])(fun _=>[])se env lr ix ie q f args A Here)as Cok.
assert(Og:okG scratchStart[]s)by(intros g c p0[]).
destruct prelB_eq as(Pz&Pc).
split.
- intros ->d n Av.
destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelB(fun _=>[])scratchStart env lr ix ie s _ args _ Hd O OR Oi Ii Og Cok Av)as(Pr&_).
rewrite Pz in Pr;destruct(Pr _(or_introl eq_refl)d eq_refl)as(pv&Pv&Bp);cbn in Pv;injection Pv as<-;rewrite ?zm1 in Bp;lia.
- intros ->d src n Av.
destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelB(fun _=>[])scratchStart env lr ix ie s _ args _ Hd O OR Oi Ii Og Cok Av)as(Pr&_).
rewrite Pc in Pr;destruct(Pr _(or_introl eq_refl)d eq_refl)as(pv&Pv&Bp);cbn in Pv;injection Pv as<-;rewrite ?zm1 in Bp;lia.
Qed.
Definition bulkF1:=map strlit["create_finish";"calculate_delegation_cost";"decode_witness_to_mpt";"emit_transfer_log";"prepare_dispatch";
"recover_authority";"set_delegation";"jset";"jdel"].
Local Example bf_ok:forallb(fun g=>chkB(bodyof g))bulkF1=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem YfW7 {F} g(e:state 64 F)q s f args:In g bulkF1 ->code e=Yi ->
(forall y sh a tl(u:state 64 F),lreach(bodyof g)e(DecCall y sh(strlit "alloc")a tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach(bodyof g)e q s ->YN q f args ->YfW6 s f args.
Proof. intros Ig;exact(chkB_bulk e _ q s f args(proj1(forallb_forall _ _)bf_ok g Ig)). Qed.
End QbDw.

Module QbDx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qox QAD Qnf QbDs Qm6 QAO Qwz QbDt QbDu QvP QYD QqO QQ Qos QCc QDt QiA Q4A Qay8 Q5Q Qax Qxu QgC.
Import QA8 QEc QbDv LinRel Qt9 QBe QDH QET LinDom.
Open Scope N_scope.
Import QbDw.
 
Definition f5_req {F}(s:state 64 F)(f:funname)(args:list(exp 64)):=
(f=strlit "keccak256" ->forall a n o,extra.OPT_MMAP(eval s)args=Some[ValWord a;ValWord n;ValWord o] ->w2n o+32<=scratchStart) /\
(f=strlit "buffer_read" ->forall b l off sz o,extra.OPT_MMAP(eval s)args=Some[ValWord b;ValWord l;ValWord off;ValWord sz;ValWord o] ->
w2n o+w2n sz<=scratchStart) /\
(f=strlit "rlp_encode_bytes" ->forall d src n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+9+w2n n<=scratchStart).
Definition prelK(f:funname):list(nat*plin):=
if bool_decide(f=strlit "memzero")then[(0%nat,(0%Z,[(1%nat,1%Z)]))]
else if bool_decide(f=strlit "memcpy")then[(0%nat,(0%Z,[(2%nat,1%Z)]))]
else if bool_decide(f=strlit "keccak256")then[(2%nat,(32%Z,[]))]
else if bool_decide(f=strlit "buffer_read")then[(4%nat,(0%Z,[(3%nat,1%Z)]))]
else if bool_decide(f=strlit "rlp_encode_bytes")then[(0%nat,(9%Z,[(2%nat,1%Z)]))]else[].
Definition chkK(b:prog 64):bool:=chkRn(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelK(fun _=>[])(fun _=>[]) [] [] ([],[]) [] []b.
Local Example prelK_eq:prelK(strlit "memzero")=[(0%nat,(0%Z,[(1%nat,1%Z)]))] /\prelK(strlit "memcpy")=[(0%nat,(0%Z,[(2%nat,1%Z)]))] /\
prelK(strlit "keccak256")=[(2%nat,(32%Z,[]))] /\prelK(strlit "buffer_read")=[(4%nat,(0%Z,[(3%nat,1%Z)]))] /\
prelK(strlit "rlp_encode_bytes")=[(0%nat,(9%Z,[(2%nat,1%Z)]))].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem chkK_sites {F}(e:state 64 F)b q s f args:chkK b=true ->code e=Yi ->
(forall y sh a tl(u:state 64 F),lreach b e(DecCall y sh(strlit "alloc")a tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach b e q s ->YN q f args ->YfW6 s f args/\f5_req s f args.
Proof.
intros Ck Ce HA R Here.
pose proof QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall p(u:state 64 F),lreach b e p u ->okG scratchStart[]u)by(intros p u _ g c p0[]).
assert(HR:forall(u:state 64 F)g a body ls rt val z ie lo hi,code u=Yi ->iok ie u ->(fun _ _ _=>None)g a ie=Some(lo,hi) ->
entry_call u g a body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->exists w,val=ValWord w/\lo<=w2n w<=hi)
by(intros u g a body ls rt val z ie lo hi _ _ Q;discriminate Q).
assert(HRR:forall(u:state 64 F)g a vs body ls rt val z,code u=Yi ->extra.OPT_MMAP(eval u)a=Some vs ->entry_call u g a body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->
forall pb,In pb((fun _=>[]:list(plin*Z))g) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z)
by(intros u g a vs body ls rt val z _ _ _ _ pb[]).
destruct(chkRn_sound(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelK(fun _=>[])(fun _=>[])scratchStart b e Ce Hd(N.le_refl _)HA HG HR HRR
[] [] ([],[]) [] []q s Ck(fun x c p I=>match I with end)(okR_nil _ e)(okIx_nil _)(YeR3 _)(fun x sh G=>ltac:(discriminate G))R)
as(se&env&lr&ix&ie&A&O&OR&Oi&Ii&So).
pose proof(cokRn_of(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelK(fun _=>[])(fun _=>[])se env lr ix ie q f args A Here)as Cok.
assert(Og:okG scratchStart[]s)by(intros g c p0[]).
destruct prelK_eq as(Pz&Pc&Pk&Pb&Pr).
Ltac req_case Cok O OR Oi Ii Og Hd P k v Av:=
let Q:=fresh in
destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelK(fun _=>[])scratchStart _ _ _ _ _ _ _ _ Hd O OR Oi Ii Og Cok Av)as(Q&_);
rewrite P in Q;let pv:=fresh in let Pv:=fresh in let Bp:=fresh in
destruct(Q _(or_introl eq_refl)v eq_refl)as(pv&Pv&Bp);cbn in Pv;injection Pv as<-;rewrite ?zm1 in Bp;lia.
split;[split|split;[|split]].
- intros ->d n Av;req_case Cok O OR Oi Ii Og Hd Pz 0%nat d Av.
- intros ->d src n Av;req_case Cok O OR Oi Ii Og Hd Pc 0%nat d Av.
- intros ->a n o Av;req_case Cok O OR Oi Ii Og Hd Pk 2%nat o Av.
- intros ->b0 l off sz o Av;req_case Cok O OR Oi Ii Og Hd Pb 4%nat o Av.
- intros ->d src n Av.
destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelK(fun _=>[])scratchStart _ _ _ _ _ _ _ _ Hd O OR Oi Ii Og Cok Av)as(Q&_).
rewrite Pr in Q;destruct(Q _(or_introl eq_refl)d eq_refl)as(pv&Pv&Bp).
assert(E:pval(9%Z,[(2%nat,1%Z)])[ValWord d;ValWord src;ValWord n]=Some(9+(1*Z.of_N(w2n n)+0))%Z)by reflexivity.
pose proof(f_equal(fun o=>match o with Some z=>z|None=>0%Z end)(eq_trans(eq_sym Pv)E))as Pq;cbv beta iota in Pq;subst pv;lia.
Qed.




 
End QbDx.

Module QbDy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qox QAD Qnf QbDs Qm6 QAO Qwz QbDt QbDu QvP QYD QqO QQ Qos QCc QDt QiA Q4A Qay8 Q5Q Qax Qxu QgC.
Import QA8 QEc QbDv LinRel Qt9 QBe QDH QET LinDom.
Open Scope N_scope.
Import QbDw QbDx.
 
Definition YfW8 {F}(s:state 64 F)(f:funname)(args:list(exp 64)):=
(f=strlit "compute_contract_address" ->forall a n o,extra.OPT_MMAP(eval s)args=Some[ValWord a;ValWord n;ValWord o] ->w2n o+20<=scratchStart) /\
(f=strlit "compute_create2_contract_address" ->forall a sl c n o,extra.OPT_MMAP(eval s)args=Some[ValWord a;ValWord sl;ValWord c;ValWord n;ValWord o] ->
w2n o+20<=scratchStart).
Definition prelA(f:funname):list(nat*plin):=
if bool_decide(f=strlit "compute_contract_address")then[(2%nat,(20%Z,[]))]
else if bool_decide(f=strlit "compute_create2_contract_address")then[(4%nat,(20%Z,[]))]else prelK f.
Definition chkA(se:senv)(env:renv)(b:prog 64):bool:=chkRn(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelA(fun _=>[])(fun _=>[])se env([],[]) [] []b.
Local Example prelA_eq:prelA(strlit "memzero")=[(0%nat,(0%Z,[(1%nat,1%Z)]))] /\prelA(strlit "memcpy")=[(0%nat,(0%Z,[(2%nat,1%Z)]))] /\
prelA(strlit "keccak256")=[(2%nat,(32%Z,[]))] /\prelA(strlit "buffer_read")=[(4%nat,(0%Z,[(3%nat,1%Z)]))] /\
prelA(strlit "rlp_encode_bytes")=[(0%nat,(9%Z,[(2%nat,1%Z)]))] /\prelA(strlit "compute_contract_address")=[(2%nat,(20%Z,[]))] /\
prelA(strlit "compute_create2_contract_address")=[(4%nat,(20%Z,[]))].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem chkA_sites {F}(e:state 64 F)se env b q s f args:chkA se env b=true ->code e=Yi ->
okH scratchStart env e ->sok se e ->
(forall y sh a tl(u:state 64 F),lreach b e(DecCall y sh(strlit "alloc")a tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach b e q s ->YN q f args ->YfW6 s f args/\f5_req s f args/\YfW8 s f args.
Proof.
intros Ck Ce Oh Os HA R Here.
pose proof QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall p(u:state 64 F),lreach b e p u ->okG scratchStart[]u)by(intros p u _ g c p0[]).
assert(HR:forall(u:state 64 F)g a body ls rt val z ie lo hi,code u=Yi ->iok ie u ->(fun _ _ _=>None)g a ie=Some(lo,hi) ->
entry_call u g a body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->exists w,val=ValWord w/\lo<=w2n w<=hi)
by(intros u g a body ls rt val z ie lo hi _ _ Q;discriminate Q).
assert(HRR:forall(u:state 64 F)g a vs body ls rt val z,code u=Yi ->extra.OPT_MMAP(eval u)a=Some vs ->entry_call u g a body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->
forall pb,In pb((fun _=>[]:list(plin*Z))g) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z)
by(intros u g a vs body ls rt val z _ _ _ _ pb[]).
destruct(chkRn_sound(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelA(fun _=>[])(fun _=>[])scratchStart b e Ce Hd(N.le_refl _)HA HG HR HRR
se env([],[]) [] []q s Ck Oh(okR_nil _ e)(okIx_nil _)(YeR3 _)Os R)
as(se' &env' &lr&ix&ie&A&O&OR&Oi&Ii&So).
pose proof(cokRn_of(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelA(fun _=>[])(fun _=>[])se' env' lr ix ie q f args A Here)as Cok.
assert(Og:okG scratchStart[]s)by(intros g c p0[]).
destruct prelA_eq as(Pz&Pc&Pk&Pb&Pr&Pa&Pa2).
Ltac reqA_case Cok O OR Oi Ii Og Hd P v Av:=
let Q:=fresh in
destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelA(fun _=>[])scratchStart _ _ _ _ _ _ _ _ Hd O OR Oi Ii Og Cok Av)as(Q&_);
rewrite P in Q;let pv:=fresh in let Pv:=fresh in let Bp:=fresh in
destruct(Q _(or_introl eq_refl)v eq_refl)as(pv&Pv&Bp);cbn in Pv;injection Pv as<-;rewrite ?zm1 in Bp;lia.
split;[split|split;[split;[|split]|split]].
- intros ->d n Av;reqA_case Cok O OR Oi Ii Og Hd Pz d Av.
- intros ->d src n Av;reqA_case Cok O OR Oi Ii Og Hd Pc d Av.
- intros ->a n o Av;reqA_case Cok O OR Oi Ii Og Hd Pk o Av.
- intros ->b0 l off sz o Av;reqA_case Cok O OR Oi Ii Og Hd Pb o Av.
- intros ->d src n Av.
destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelA(fun _=>[])scratchStart _ _ _ _ _ _ _ _ Hd O OR Oi Ii Og Cok Av)as(Q&_).
rewrite Pr in Q;destruct(Q _(or_introl eq_refl)d eq_refl)as(pv&Pv&Bp).
assert(E:pval(9%Z,[(2%nat,1%Z)])[ValWord d;ValWord src;ValWord n]=Some(9+(1*Z.of_N(w2n n)+0))%Z)by reflexivity.
pose proof(f_equal(fun o=>match o with Some z=>z|None=>0%Z end)(eq_trans(eq_sym Pv)E))as Pq;cbv beta iota in Pq;subst pv;lia.
- intros ->a n o Av.
destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelA(fun _=>[])scratchStart _ _ _ _ _ _ _ _ Hd O OR Oi Ii Og Cok Av)as(Q&_).
rewrite Pa in Q;destruct(Q _(or_introl eq_refl)o eq_refl)as(pv&Pv&Bp).
assert(E:pval(20%Z,[])[ValWord a;ValWord n;ValWord o]=Some(20+0)%Z)by reflexivity.
pose proof(f_equal(fun o=>match o with Some z=>z|None=>0%Z end)(eq_trans(eq_sym Pv)E))as Pq;cbv beta iota in Pq;subst pv;lia.
- intros ->a sl c n o Av.
destruct(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[](fun _ _ _=>None)prelA(fun _=>[])scratchStart _ _ _ _ _ _ _ _ Hd O OR Oi Ii Og Cok Av)as(Q&_).
rewrite Pa2 in Q;destruct(Q _(or_introl eq_refl)o eq_refl)as(pv&Pv&Bp).
assert(E:pval(20%Z,[])[ValWord a;ValWord sl;ValWord c;ValWord n;ValWord o]=Some(20+0)%Z)by reflexivity.
pose proof(f_equal(fun o=>match o with Some z=>z|None=>0%Z end)(eq_trans(eq_sym Pv)E))as Pq;cbv beta iota in Pq;subst pv;lia.
Qed.




 






 
End QbDy.

Module QbDz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qxu QgC QCc QDt QiA Q4A Qay8 Q5Q Qox Qax QAD Qnf QbDs Qm6 QAO Qwz QbDt Qci QdZ Qhw Qa2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition brI2:prog 64:=If(Cmp asm.Lower(Var Local(strlit "size"))(Var Local(strlit "avail")))(Assign Local(strlit "avail")(Var Local(strlit "size")))panLang.Skip.
Definition brMc:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[Var Local(strlit "out");Op asm.Add[Var Local(strlit "buf");Var Local(strlit "start")];Var Local(strlit "avail")].
Definition brA1:prog 64:=Assign Local(strlit "avail")(Op asm.Sub[Var Local(strlit "buf_len");Var Local(strlit "start")]).
Definition brI1:prog 64:=If(Cmp asm.Lower(Var Local(strlit "start"))(Var Local(strlit "buf_len")))(Seq brA1(Seq brI2 brMc))panLang.Skip.
Definition brMz:prog 64:=panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add[Var Local(strlit "out");Var Local(strlit "avail")];Op asm.Sub[Var Local(strlit "size");Var Local(strlit "avail")]].
Definition brB:prog 64:=Dec(strlit "avail")One(panLang.Const(n2w 0))(Seq brI1(Seq brMz(panLang.Return(panLang.Const(n2w 0))))).
Lemma brB_eq:Yh guestFn_buffer_read=brB.
Proof. reflexivity. Qed.
Definition brW(f:funname):bool:=bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "memzero").
Definition YfW9(q:prog 64):bool:=match q with panLang.Call _ _ _=>true|DecCall _ _ _ _ _=>true|Seq(panLang.Call _ _ _)_=>true|Seq(If _ _ _)(Seq _ _)=>true|_=>false end.
Definition YfWA {F}(u:state 64 F)(sz:word 64):=exists av,FLOOKUP(locals u)(strlit "avail")=Some(ValWord av) /\w2n av<=w2n sz.
Lemma cmp_words {F}(s:state 64 F)c x y g:eval s(Cmp c(Var Local x)(Var Local y))=Some(ValWord g) ->
exists a b,FLOOKUP(locals s)x=Some(ValWord a) /\FLOOKUP(locals s)y=Some(ValWord b).
Proof.
cbn[eval];destruct(FLOOKUP(locals s)x)as[[[a]|?|? ?]|];destruct(FLOOKUP(locals s)y)as[[[b]|?|? ?]|];intro E;try discriminate E;exists a,b;split;reflexivity.
Qed.
Lemma br_step_I2 {F}(s u:state 64 F)sz:FLOOKUP(locals s)(strlit "size")=Some(ValWord sz) ->evaluate(brI2,s)=(None,u) ->YfWA u sz.
Proof.
intros Ls E;destruct(YdPQ _ _ _ _ E)as(g&G& [(Nz&Eb)|(Z& ->)]);
destruct(cmp_words _ _ _ _ _ G)as(a&b&La&Lb);rewrite Ls in La;injection La as<-;
rewrite(cmp_eval _ _ _ _ sz b Ls Lb)in G;injection G as G.
- destruct(YHx _ _ _ _ Eb)as(v&Ev& ->);cbn[eval]in Ev;rewrite Ls in Ev;injection Ev as<-.
exists sz;split;[exact(YnF _ _ _)|lia].
- pose proof(YdPS asm.Lower sz b g G Z)as Fl;cbn[asm.word_cmp]in Fl.
exists b;split;[exact Lb|].
destruct(N.le_gt_cases(w2n b)(w2n sz))as[Le|Lt];[exact Le|apply(proj2(WORD_LO sz b))in Lt;rewrite Lt in Fl;discriminate Fl].
Qed.
Lemma br_step_I1 {F}(s u:state 64 F)sz:YfWA s sz ->FLOOKUP(locals s)(strlit "size")=Some(ValWord sz) ->evaluate(brI1,s)=(None,u) ->YfWA u sz.
Proof.
intros Av Ls E;destruct(YdPQ _ _ _ _ E)as(g&_& [(_&Et)|(_& ->)]);[|exact Av].
destruct(seq_none _ _ _ _ Et)as(m1&Ea&Er).
destruct(YHx _ _ _ _ Ea)as(v1&_& ->).
destruct(seq_none _ _ _ _ Er)as(m2&Ei&Em).
assert(Ls1:FLOOKUP(locals(set_var(strlit "avail")v1 s))(strlit "size")=Some(ValWord sz))by(rewrite Ys4 by discriminate;exact Ls).
destruct(br_step_I2 _ _ sz Ls1 Ei)as(av&La&Le).
destruct(call_none _ _ _ _ Em)as(bm&lsm&rtm&vm&zm&_&_& ->).
exists av;split;[exact La|exact Le].
Qed.
Lemma YfWB {F} k(en:state 64 F)q u:keeps_local k brB&&nobind k brB=true ->lreach brB en q u ->FLOOKUP(locals u)k=FLOOKUP(locals en)k.
Proof. intros A R;exact(YiH k brB en q u A R). Qed.
Lemma br_inv {F}(en:state 64 F)sz q u:FLOOKUP(locals en)(strlit "size")=Some(ValWord sz) ->lreach brB en q u ->YfW9 q=true ->YfWA u sz.
Proof.
intros Ls R;induction R as[|p s q u R IH L];[intro N;discriminate N|intro N].
pose proof(YfWB(strlit "size")en p s ltac:(vm_compute;reflexivity)R)as Lss;rewrite Ls in Lss.
pose proof(lreach_sub _ _ _ _ R)as I;cbv[brB brI1 brI2 brA1 brMc brMz Qci.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst;cbn[YfW9]in N;try discriminate N;
try(destruct(negb _);cbn[YfW9]in N;discriminate N)|]);[..|destruct I].
all:first[
(match goal with Hx:eval _(panLang.Const _)=Some _|- _=>cbn[eval]in Hx;injection Hx as<- end;
exists(n2w 0);split;[exact(YnF _ _ _)|change(w2n(n2w 0:word 64))with 0;lia])
|exact(IH eq_refl)
|(match goal with Hx:evaluate _=(None,_) |- _=>first[exact(br_step_I1 _ _ sz(IH eq_refl)Lss Hx)|exact(br_step_I2 _ _ sz Lss Hx)]end)].
Qed.
 
Lemma YfWC:Qci.callees brB=[strlit "memcpy";strlit "memzero"].
Proof. reflexivity. Qed.
Lemma br_act {F}(en:state 64 F)b0 e0 q u:act brW brB en b0 e0 q u ->lreach brB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YJU _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic;rewrite YfWC in Ic.
destruct Ic as[<-|[<-|[]]];vm_compute in Wf;discriminate Wf.
Qed.
Example br_decl:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],
(Yh guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.


 


Lemma YfWD args rs:wreq1(strlit "buffer_read")args=Some rs ->exists b l st n d w,args=[b;l;st;n;d] /\cval n=Some w/\rs=[(d,w2n w)].
Proof.
unfold wreq1;rewrite !(proj2(bool_decide_spec _)eq_refl).
assert(B:forall g,In g[strlit "memzero";strlit "memcpy";strlit "st_be64";strlit "st_be32";strlit "u256_to_be32"] ->bool_decide(strlit "buffer_read"=g)=false)
by(intros g I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I).
rewrite !B by(cbn;tauto).
destruct args as[|b[|l[|st[|n[|d[|x r]]]]]];try discriminate.
unfold cn;destruct(cval n)as[w|]eqn:Cv;cbn;[intros[= <-];exists b,l,st,n,d,w;auto|discriminate].
Qed.
End QbDz.

Module QbE0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qox QAD Qnf QbDs Qm6 QAO Qwz QbDt QvP QYD QBe QqO QQ Qos QCc QDt QiA Q4A Qay8 Q5Q Qax Qxu QgC.
Import QA8 QEc LinRel QbDz QbDu Qci QdZ Qhw Qa2 QoL Qa3 QFe.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
 
Theorem checked_helper_writesR {F} isW alts inS stat(rb:prog 64)(en:state 64 F)en0 c:
code en=Yi ->chkR isW alts inS stat retsR prelR prrR rrelR[]en0([],[]) [] []rb=true ->
(forall f,inS f=true ->fcheckR isW alts inS stat retsR prelR prrR rrelR f=true) ->
okH scratchStart en0 en ->(forall q(u:state 64 F),reached rb en q u ->okG scratchStart stat u) ->
(forall y sh args tl(u:state 64 F),reached rb en(DecCall y sh(strlit "alloc")args tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
(forall de dv(u:state 64 F),reached rb en(panLang.Store de dv)u ->Yjn de=None) ->
(forall b0 e0 p s f args bd ls rt,act isW rb en b0 e0 p s ->YN p f args ->isW f=true ->QJ.entry_call s f args bd ls rt ->
YeW bd(set_locals ls(dec_clock s))c) ->
scratchStart<=w2n c ->YeW rb en c.
Proof.
intros Ce Root Fall Ro HG HAall NoEv Calls Hc.
pose proof QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(Rs:sok[]en)by(intros x sh G;discriminate G).
apply(YfLD isW rb en c).
- intros b0 e1 de dv u dst v A D V.
pose proof(NoEv de dv u(YjR _ _ _ _ _ _ _ A))as K.
pose proof(actR_store isW alts inS stat retsR prelR prrR rrelR scratchStart rb en[]en0([],[])Ce Hd(N.le_refl _)HAall Root HG Ro(okR_nil _ en)Rs Fall
(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e1 de dv u dst v A K D V)as Le.
rewrite LENGTH_length in Le.
apply YdJI;[unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|lia].
- intros b0 e1 de dv u dst A D E.
pose proof(actR_byte isW alts inS stat retsR prelR prrR rrelR scratchStart rb en[]en0([],[])Ce Hd(N.le_refl _)HAall Root HG Ro(okR_nil _ en)Rs Fall
(retsR_sound(F:=F))(rrelR_sound(F:=F))b0 e1 de dv u dst A D)as Le.
pose proof(YeQR dst)as Al;subst c;lia.
- exact Calls.
Qed.
Definition kS:=[strlit "keccak_f1600"].
Definition kal(f:funname):list(list(nat*N)*list(nat*(N*N))):=[([(0%nat,200)],[])].
Definition YfWE f:=existsb(fun g=>bool_decide(g=f))[strlit "keccak_absorb_block";strlit "keccak_f1600"].
Local Example kab_ok:chkR(fun _=>false)kal(fun g=>memb g kS)[]retsR prelR prrR rrelR[] [(strlit "stp",200)]([],[]) [] [] (bodyof(strlit "keccak_absorb_block"))=true/\
forallb(fcheckR(fun _=>false)kal(fun g=>memb g kS)[]retsR prelR prrR rrelR)kS=true/\
forallb(YaG sb_mark YfWE)(functions guestAst)=true/\excludes_site sb_mark YfWE(bodyof(strlit "keccak_absorb_block"))=true/\
FLOOKUP Yi(strlit "keccak_absorb_block")=Some([(strlit "stp",One);(strlit "blk",One)],(bodyof(strlit "keccak_absorb_block"),One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Theorem YfWF {F}(s:state 64 F)args bd ls rt c:code s=Yi ->QJ.entry_call s(strlit "keccak_absorb_block")args bd ls rt ->
forall d a,nth_error args 0=Some d ->eval s d=Some(ValWord a) ->w2n a+200<=scratchStart ->scratchStart<=w2n c ->
YeW bd(set_locals ls(dec_clock s))c.
Proof.
intros C En d a Nd Ed Room Hc;destruct kab_ok as(Root&Fl&Cl&X&Du).
destruct(Ydh s _ args bd ls rt _ _ _ 0%nat(strlit "stp")d C En Du eq_refl Nd)as(p& -> &Ep&Hp).
rewrite Ed in Ep;injection Ep as<-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ce:code en=Yi)by exact C.
apply(checked_helper_writesR(fun _=>false)kal(fun g=>memb g kS)[]_ en[(strlit "stp",200)]c Ce Root).
- intros f M;exact(proj1(forallb_forall _ _)Fl f(Yri f _ M)).
- intros x c0 p0[Eq|[]]L;injection Eq as<- <-;unfold Ya in Hp;rewrite Hp in L;injection L as<-;exact Room.
- intros q u _ g c0 p0[].
- intros y sh args' tl u R;exfalso;pose proof(YaT sb_mark YfWE Cl _ _ _ _ Ce X R)as M;
cbn[sb_mark]in M;rewrite(proj2(bool_decide_spec _)eq_refl)in M;discriminate M.
- intros de dv u R;pose proof(YaT sb_mark YfWE Cl _ _ _ _ Ce X R)as M;cbn[sb_mark]in M;
destruct(Yjn de);[discriminate M|reflexivity].
- intros b0 e1 p0 s0 f args' bd' ls' rt' _ _ Wf;discriminate Wf.
- exact Hc.
Qed.
 
Definition kv(x:string):exp 64:=Var Local(strlit x).
Definition kg:exp 64:=Cmp asm.NotLower(kv "n")(Op asm.Add[kv "i";panLang.Const(n2w 136)]).
Definition kLb:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "keccak_absorb_block")[kv "stp";Op asm.Add[kv "p";kv "i"]])
(Assign Local(strlit "i")(Op asm.Add[kv "i";panLang.Const(n2w 136)])).
Definition kW:prog 64:=While kg kLb.
Definition kpad:exp 64:=Var Global(strlit "keccak_pad").
Definition kO:prog 64:=If(Cmp asm.Equal(Op asm.And[kv "out";panLang.Const(n2w 7)])(panLang.Const(n2w 0)))
(Seq(panLang.Store(kv "out")(panLang.Load One(kv "stp")))
(Seq(panLang.Store(Op asm.Add[kv "out";panLang.Const(n2w 8)])(panLang.Load One(Op asm.Add[kv "stp";panLang.Const(n2w 8)])))
(Seq(panLang.Store(Op asm.Add[kv "out";panLang.Const(n2w 16)])(panLang.Load One(Op asm.Add[kv "stp";panLang.Const(n2w 16)])))
(panLang.Store(Op asm.Add[kv "out";panLang.Const(n2w 24)])(panLang.Load One(Op asm.Add[kv "stp";panLang.Const(n2w 24)]))))))
(panLang.Call(Some(None,None))(strlit "memcpy")[kv "out";kv "stp";panLang.Const(n2w 32)]).
Definition kR:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "memzero")[kpad;panLang.Const(n2w 136)])
(Seq(panLang.Call(Some(None,None))(strlit "memcpy")[kpad;Op asm.Add[kv "p";kv "i"];kv "rem"])
(Seq(StoreByte(Op asm.Add[kpad;kv "rem"])(panLang.Const(n2w 1)))
(Seq(StoreByte(Op asm.Add[kpad;panLang.Const(n2w 135)])(Op asm.Or[LoadByte(Op asm.Add[kpad;panLang.Const(n2w 135)]);panLang.Const(n2w 128)]))
(Seq(panLang.Call(Some(None,None))(strlit "keccak_absorb_block")[kv "stp";kpad])
(Seq kO(panLang.Return(panLang.Const(n2w 0)))))))).
Definition kB:prog 64:=Dec(strlit "stp")One(Var Global(strlit "keccak_st"))
(Seq(panLang.Call(Some(None,None))(strlit "memzero")[kv "stp";panLang.Const(n2w 200)])
(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq kW(Dec(strlit "rem")One(Op asm.Sub[kv "n";kv "i"])kR)))).
Lemma kB_eq:Yh guestFn_keccak256=kB.
Proof. reflexivity. Qed.
Lemma YfWG {F} f args(s t:state 64 F)r:evaluate(panLang.Call(Some(None,None))f args,s)=(Some r,t) ->r<>Break/\r<>Continue.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- _;split;discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|injection E as<- _;split;discriminate].
destruct(clock s=?0);[injection E as<- _;split;discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z].
destruct o as[[| | | |v|tag exn|ev']|];try(injection E as<- _;split;discriminate);try discriminate E.
destruct(negb _)in E;[injection E as<- _;split;discriminate|discriminate E].
Qed.
Lemma YfWH {F} k ex(s t:state 64 F)r:evaluate(Assign Local k ex,s)=(Some r,t) ->r<>Break/\r<>Continue.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex);[|injection E as<- _;split;discriminate].
destruct(is_valid_value _ _ _ _);[discriminate E|injection E as<- _;split;discriminate].
Qed.
Lemma kLb_run {F}(s u:state 64 F)r:evaluate(kLb,s)=(r,u) ->r=None \/r=Some Continue \/r=Some Break ->
r=None/\exists iw,FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) /\locals u=locals(set_var(strlit "i")(ValWord(iw+n2w 136)%w)s).
Proof.
intros E Rr;unfold kLb in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(panLang.Call _ _ _,s))as[[r1|]m]eqn:Ec.
- injection E as<- <-;destruct(YfWG _ _ _ _ _ Ec)as(N1&N2);exfalso;destruct Rr as[Q|[Q|Q]];[discriminate Q|injection Q as ->;tauto|injection Q as ->;tauto].
- destruct(call_none _ _ _ _ Ec)as(bm&lsm&rtm&vm&zm&_&_& ->).
destruct r as[r|].
+destruct(YfWH _ _ _ _ _ E)as(N1&N2);exfalso;destruct Rr as[Q|[Q|Q]];[discriminate Q|injection Q as ->;tauto|injection Q as ->;tauto].
+destruct(YHx _ _ _ _ E)as(v&Ev& ->);split;[reflexivity|].
unfold kv in Ev;cbn[eval extra.OPT_MMAP]in Ev;cbn[locals set_locals]in Ev.
destruct(FLOOKUP(locals s)(strlit "i"))as[[[iw]| |]|]eqn:Li;cbn in Ev;try discriminate Ev.
injection Ev as<-;exists iw;split;[reflexivity|].
cbn[set_var set_locals locals];rewrite ?(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma YfWI {F}(s:state 64 F)nw w:FLOOKUP(locals s)(strlit "n")=Some(ValWord nw) ->eval s kg=Some(ValWord w) ->
exists iw,FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) /\w=(if asm.word_cmp asm.NotLower nw(iw+n2w 136)%w then n2w 1 else n2w 0).
Proof.
intros Ln E;unfold kg,kv in E;cbn[eval extra.OPT_MMAP]in E;rewrite Ln in E.
destruct(FLOOKUP(locals s)(strlit "i"))as[[[iw]| |]|]eqn:Li;cbn in E;try discriminate E.
exists iw;split;[reflexivity|];rewrite ?(proj1 WORD_ADD_0)in E;injection E as<-;reflexivity.
Qed.
Definition KP {F}(st nw:word 64)(u:state 64 F):=
(forall v,FLOOKUP(locals u)(strlit "stp")=Some v ->v=ValWord st) /\
(forall v,FLOOKUP(locals u)(strlit "i")=Some v ->exists w,v=ValWord w/\w2n w<=w2n nw) /\
(forall v,FLOOKUP(locals u)(strlit "rem")=Some v ->exists w,v=ValWord w/\w2n w<136) /\
FLOOKUP(locals u)(strlit "n")=Some(ValWord nw).
Lemma KP_locals {F} st nw(s u:state 64 F):locals u=locals s ->KP st nw s ->KP st nw u.
Proof. intros L;unfold KP;rewrite L;exact(fun x=>x). Qed.
Lemma KP_set_i {F} st nw(s:state 64 F)w:w2n w<=w2n nw ->KP st nw s ->KP st nw(set_var(strlit "i")(ValWord w)s).
Proof.
intros B(P1&P2&P3&Ln);split;[|split;[|split]].
- rewrite Ys4 by discriminate;exact P1.
- rewrite YnF;intros v Q;injection Q as<-;exists w;auto.
- rewrite Ys4 by discriminate;exact P3.
- rewrite Ys4 by discriminate;exact Ln.
Qed.
Lemma wadd136(iw nw:word 64):w2n iw<=w2n nw ->w2n nw+136<dimword 64 ->w2n(iw+n2w 136)%w=w2n iw+136.
Proof. intros B Fit;rewrite wadd;[reflexivity|change(w2n(n2w 136:word 64))with 136;lia]. Qed.
Lemma kW_exit {F} st nw:w2n nw+136<dimword 64 ->forall(s u:state 64 F),KP st nw s ->evaluate(kW,s)=(None,u) ->
KP st nw u/\exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+136.
Proof.
intros Fit.
assert(G:forall k(s u:state 64 F),clock s=k ->KP st nw s ->evaluate(kW,s)=(None,u) ->
KP st nw u/\exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+136).
{ intro k;induction k as[k IH]using(well_founded_induction N.lt_wf_0);intros s u Ck Kp E.
destruct(while_step _ _ _ _ _ E)as[(w&Gv&W0&_& ->)|[(w&Gv&Nz&Cl&r1&u1&B&Rest)|(Nn&_)]].
- split;[exact Kp|];pose proof Kp as(_&P2&_&Ln).
destruct(YfWI s nw w Ln Gv)as(iw&Li&Ew).
destruct(P2 _ Li)as(iw' &Q&Bi);injection Q as<-.
pose proof(YdPS asm.NotLower nw(iw+n2w 136)%w w(eq_sym Ew)W0)as Fl;cbn[asm.word_cmp]in Fl.
apply negb_false_iff in Fl;apply WORD_LO in Fl;rewrite(wadd136 iw nw Bi Fit)in Fl.
exists iw;split;[exact Li|exact Fl].
- pose proof Kp as(_&P2&_&Ln).
destruct(YfWI s nw w Ln Gv)as(iw&Li&Ew).
destruct(P2 _ Li)as(iw' &Q&Bi);injection Q as<-.
pose proof(YdPR asm.NotLower nw(iw+n2w 136)%w w(eq_sym Ew)Nz)as Tr;cbn[asm.word_cmp]in Tr.
apply negb_true_iff in Tr.
assert(Le:w2n(iw+n2w 136)%w<=w2n nw).
{ destruct(N.le_gt_cases(w2n(iw+n2w 136)%w)(w2n nw))as[L|L];[exact L|apply(proj2(WORD_LO nw _))in L;rewrite L in Tr;discriminate Tr]. }
destruct Rest as[(Rn&E1)|[(Rb&_& ->)|(N1&_&_&Rr&_)]].
+destruct(kLb_run _ _ _ B(ltac:(destruct Rn;[left|right;left];assumption)))as(-> &iw2&Li2&Lu).
change(locals(dec_clock s))with(locals s)in Li2;rewrite Li in Li2;injection Li2 as<-.
assert(K1:KP st nw u1).
{ apply(KP_locals st nw(set_var(strlit "i")(ValWord(iw+n2w 136)%w)(dec_clock s))u1 Lu).
apply KP_set_i;[exact Le|exact(KP_locals st nw s(dec_clock s)eq_refl Kp)]. }
assert(Lt:clock u1<k).
{ pose proof(panSem.evaluate_clock _ _ _ _ B)as Cb;change(clock(dec_clock s))with(clock s-1)in Cb;lia. }
exact(IH(clock u1)Lt u1 u eq_refl K1 E1).
+destruct(kLb_run _ _ _ B(or_intror(or_intror Rb)))as(Q&_);rewrite Rb in Q;discriminate Q.
+exfalso;exact(N1(eq_sym Rr)).
- exfalso;exact(Nn eq_refl). }
intros s u;exact(G(clock s)s u eq_refl).
Qed.
Lemma kLb_step {F} st nw(s u:state 64 F)w r:w2n nw+136<dimword 64 ->KP st nw s ->eval s kg=Some(ValWord w) ->w<>n2w 0 ->
evaluate(kLb,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->KP st nw u.
Proof.
intros Fit Kp Gv Nz B Rn;pose proof Kp as(_&P2&_&Ln).
destruct(YfWI s nw w Ln Gv)as(iw&Li&Ew).
destruct(P2 _ Li)as(iw' &Q&Bi);injection Q as<-.
pose proof(YdPR asm.NotLower nw(iw+n2w 136)%w w(eq_sym Ew)Nz)as Tr;cbn[asm.word_cmp]in Tr;apply negb_true_iff in Tr.
assert(Le:w2n(iw+n2w 136)%w<=w2n nw).
{ destruct(N.le_gt_cases(w2n(iw+n2w 136)%w)(w2n nw))as[L|L];[exact L|apply(proj2(WORD_LO nw _))in L;rewrite L in Tr;discriminate Tr]. }
destruct(kLb_run _ _ _ B(ltac:(destruct Rn;[left|right;left];assumption)))as(_&iw2&Li2&Lu).
change(locals(dec_clock s))with(locals s)in Li2;rewrite Li in Li2;injection Li2 as<-.
apply(KP_locals st nw(set_var(strlit "i")(ValWord(iw+n2w 136)%w)(dec_clock s))u Lu).
apply KP_set_i;[exact Le|exact(KP_locals st nw s(dec_clock s)eq_refl Kp)].
Qed.
Lemma KP_set_stp {F} st nw(s:state 64 F):KP st nw s ->KP st nw(set_var(strlit "stp")(ValWord st)s).
Proof.
intros(P1&P2&P3&Ln);split;[|split;[|split]].
- rewrite YnF;intros v Q;injection Q as<-;reflexivity.
- rewrite Ys4 by discriminate;exact P2.
- rewrite Ys4 by discriminate;exact P3.
- rewrite Ys4 by discriminate;exact Ln.
Qed.
Lemma YfWJ {F} st nw(s:state 64 F)val:KP st nw s ->(exists iw,FLOOKUP(locals s)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+136) ->
eval s(Op asm.Sub[Var Local(strlit "n");Var Local(strlit "i")])=Some val ->KP st nw(set_var(strlit "rem")val s).
Proof.
intros Kp(iw&Li&Lt)E;pose proof Kp as(P1&P2&P3&Ln).
destruct(P2 _ Li)as(iw' &Q&Bi);injection Q as<-.
cbn[eval extra.OPT_MMAP]in E;rewrite Ln,Li in E;cbn in E;injection E as<-.
assert(Sub:w2n(nw-iw)%w=w2n nw-w2n iw)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;exact Bi]).
split;[|split;[|split]].
- rewrite Ys4 by discriminate;exact P1.
- rewrite Ys4 by discriminate;exact P2.
- rewrite YnF;intros v Q;injection Q as<-;eexists;split;[reflexivity|rewrite Sub;lia].
- rewrite Ys4 by discriminate;exact Ln.
Qed.
Lemma KP_keep {F} st nw a(s u:state 64 F):forallb(fun k=>keeps_local k a)[strlit "stp";strlit "i";strlit "rem";strlit "n"]=true ->
evaluate(a,s)=(None,u) ->KP st nw s ->KP st nw u.
Proof.
intros A E(P1&P2&P3&Ln);rewrite forallb_forall in A.
assert(K:forall k,In k[strlit "stp";strlit "i";strlit "rem";strlit "n"] ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)
by(intros k I;exact(YeG k(a,s)(A k I)None u E(or_introl eq_refl))).
split;[|split;[|split]];(rewrite K by(cbn;tauto);assumption).
Qed.
Definition is_rem(q:prog 64):bool:=match q with Dec x _ _ _=>bool_decide(x=strlit "rem") |_=>false end.
Definition KI {F} st nw(q:prog 64)(u:state 64 F):=KP st nw u/\(is_rem q=true ->exists iw,FLOOKUP(locals u)(strlit "i")=Some(ValWord iw) /\w2n nw<w2n iw+136).
Lemma k_inv {F}(en:state 64 F)st nw q u:code en=Yi ->FLOOKUP(globals en)(strlit "keccak_st")=Some(ValWord st) ->w2n nw+136<dimword 64 ->
KP st nw en ->lreach kB en q u ->KI st nw q u.
Proof.
intros Ce Gs Fit K0 R;induction R as[|p s q u R IH L];[split;[exact K0|intro N;discriminate N]|].
pose proof(YdPL(strlit "keccak_st")12 kB en p s Ce ltac:(vm_compute;reflexivity)R)as Gss;rewrite Gs in Gss.
destruct IH as(Kp&Ex).
pose proof(lreach_sub _ _ _ _ R)as I;cbv[kB kR kO kW kLb kg kpad kv Qci.subs app]in I.
repeat(destruct I as[<-|I];[inversion L;subst|]);[..|destruct I].
all:first[
match goal with Hx:eval _(Var Global _)=Some _|- _=>cbn[eval]in Hx;rewrite Gss in Hx;injection Hx as<-;
split;[exact(KP_set_stp st nw _ Kp)|intro N;vm_compute in N;discriminate N]end
|match goal with Hx:eval _(panLang.Const _)=Some _|- _=>cbn[eval]in Hx;injection Hx as<-;
split;[apply KP_set_i;[change(w2n(n2w 0:word 64))with 0;lia|exact Kp]|intro N;vm_compute in N;discriminate N]end
|match goal with Hx:eval _(Op asm.Sub _)=Some _|- _=>split;[exact(YfWJ st nw _ _ Kp(Ex eq_refl)Hx)|intro N;vm_compute in N;discriminate N]end
|match goal with Hx:evaluate(While _ _,_)=(None,_) |- _=>destruct(kW_exit st nw Fit _ _ Kp Hx)as(K1&X1);split;[exact K1|intros _;exact X1]end
|match goal with Hx:evaluate(_,dec_clock _)=(_,_),Gx:eval _ _=Some(ValWord _),Nx:_<>n2w 0,Rx:_=None \/_=Some Continue|- _=>
split;[exact(kLb_step st nw _ _ _ _ Fit Kp Gx Nx Hx Rx)|intro N;vm_compute in N;discriminate N]end
|match goal with Hx:evaluate(_,_)=(None,_) |- _=>split;[refine(KP_keep st nw _ _ _ _ Hx Kp);vm_compute;reflexivity|intro N;vm_compute in N;discriminate N]end
|split;[exact Kp|intro N;first[vm_compute in N;discriminate N|destruct(negb _);vm_compute in N;discriminate N]]
|split;[exact(KP_locals st nw _ _ eq_refl Kp)|intro N;vm_compute in N;discriminate N]].
Qed.
Definition isWK(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy") ||bool_decide(f=strlit "keccak_absorb_block").
Lemma k_act {F}(en:state 64 F)b0 e0 q u:act isWK kB en b0 e0 q u ->lreach kB en q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R];[exact R|exfalso].
pose proof(YJU _ _ _ _(lreach_sub _ _ _ _ IH)Here)as Ic.
assert(Cl:forallb isWK(Qci.callees kB)=true)by(vm_compute;reflexivity).
rewrite forallb_forall in Cl;rewrite(Cl f Ic)in Wf;discriminate Wf.
Qed.
Lemma YfWK {F}(s:state 64 F)e v:eval s(panLang.Load One e)=Some v ->length(flatten v)=1%nat.
Proof.
cbn[eval];destruct(is_wf_shape _ _);[|discriminate];destruct(eval s e)as[[[w]| |]|];try discriminate.
unfold mem_load;cbn;destruct(classical_dec _);[intros[= <-];reflexivity|discriminate].
Qed.
Example k_decls:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_keccak256,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YfWL {F}(en:state 64 F)(st pad o nw c:word 64):code en=Yi ->
FLOOKUP(globals en)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals en)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(locals en)(strlit "out")=Some(ValWord o) ->KP st nw en ->w2n nw+136<dimword 64 ->
w2n st+200<=scratchStart ->w2n pad+136<=scratchStart ->w2n o+32<=scratchStart ->scratchStart<=w2n c ->
YeW(Yh guestFn_keccak256)en c.
Proof.
intros Ce Gst Gpd Lo K0 Fit Rst Rpd Ro Hc;rewrite kB_eq.
pose proof QbDt.scratch_room2 as Hd0.
assert(Site:forall p(s:state 64 F),lreach kB en p s ->code s=Yi/\FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\FLOOKUP(locals s)(strlit "out")=Some(ValWord o) /\KI st nw p s).
{ intros p s R;split;[exact(Yc2 _ _ _ _ Ce R)|split;[|split;[|split]]].
- rewrite(YdPL(strlit "keccak_st")12 kB en p s Ce ltac:(vm_compute;reflexivity)R);exact Gst.
- rewrite(YdPL(strlit "keccak_pad")12 kB en p s Ce ltac:(vm_compute;reflexivity)R);exact Gpd.
- rewrite(YiH(strlit "out")kB en p s ltac:(vm_compute;reflexivity)R);exact Lo.
- exact(k_inv en st nw p s Ce Gst Fit K0 R). }
apply(YfLD isWK kB en c).
- intros b0 e0 de dv s dst v A D V;pose proof(k_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs&Gs&Gp&Los&_).
pose proof(lreach_sub _ _ _ _ R)as I;cbv[kB kR kO kW kLb kg kpad kv Qci.subs app]in I.
assert(W:forall k,k<=24 ->w2n dst=w2n o+k ->length(flatten v)=1%nat ->misses_words c dst(flatten v)).
{ intros k Bk Ed Lv;apply YdJI;rewrite Lv;cbn;[unfold scratchStart in*;change(dimword 64)with 18446744073709551616;lia|right;lia]. }
repeat(destruct I as[E|I];[first[discriminate E|injection E as<- <-]|]);[..|destruct I].
all:pose proof(YfWK _ _ _ V)as Lv;cbn[eval extra.OPT_MMAP]in D;rewrite Los in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
+exact(W 0 ltac:(lia)ltac:(lia)Lv).
+refine(W 8 ltac:(lia)_ Lv);rewrite wadd;[reflexivity|change(w2n(n2w 8:word 64))with 8;lia].
+refine(W 16 ltac:(lia)_ Lv);rewrite wadd;[reflexivity|change(w2n(n2w 16:word 64))with 16;lia].
+refine(W 24 ltac:(lia)_ Lv);rewrite wadd;[reflexivity|change(w2n(n2w 24:word 64))with 24;lia].
- intros b0 e0 de dv s dst A D;pose proof(k_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs&Gs&Gp&Los& (P1&P2&P3&Ln) &_).
pose proof(lreach_sub _ _ _ _ R)as I;cbv[kB kR kO kW kLb kg kpad kv Qci.subs app]in I.
assert(W:w2n dst<w2n c ->c<>byte_align dst)by(intros Lt E;pose proof(YeQR dst);subst c;lia).
repeat(destruct I as[E|I];[first[discriminate E|injection E as<- <-]|]);[..|destruct I].
+cbn[eval extra.OPT_MMAP]in D;rewrite Gp in D.
destruct(FLOOKUP(locals s)(strlit "rem"))as[vr|]eqn:Lr;[|cbn in D;discriminate D].
destruct(P3 _ eq_refl)as(r& -> &Br).
cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
apply W;rewrite wadd;lia.
+cbn[eval extra.OPT_MMAP]in D;rewrite Gp in D;cbn in D;rewrite ?(proj1 WORD_ADD_0)in D;injection D as<-.
apply W;rewrite wadd;change(w2n(n2w 135:word 64))with 135;lia.
- intros b0 e0 p s f args bd ls rt A Here Wf En;pose proof(k_act en _ _ _ _ A)as R.
destruct(Site _ _ R)as(Cs&Gs&Gp&Los& (P1&P2&P3&Ln) &_).
pose proof(lreach_sub _ _ _ _ R)as I;cbv[kB kR kO kW kLb kg kpad kv Qci.subs app]in I.
destruct(QbDt.helper_decls)as(_&Dz&Dc);destruct kab_ok as(_&_&_&_&Dk).
repeat(destruct I as[<-|I];[cbn[YN]in Here;try contradiction|]);[..|destruct I];destruct Here as[<- <-].
+destruct(Ydh s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ Cs En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;pose proof(P1 _ Eb)as Q;injection Q as ->.
destruct(Ydh s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ Cs En Dz eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
exact(YcNt _ st 200 c Hb Hl ltac:(lia)ltac:(lia)).
+destruct(Ydh s _ _ bd ls rt _ _ _ 0%nat(strlit "stp")_ Cs En Dk eq_refl eq_refl)as(base&_&Eb&_).
pose proof Eb as Eb';cbn[eval]in Eb';pose proof(P1 _ Eb')as Q;injection Q as ->.
exact(YfWF s _ bd ls rt c Cs En _ st eq_refl Eb ltac:(lia)Hc).
+destruct(Ydh s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ Cs En Dz eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Gp in Eb;injection Eb as<-.
destruct(Ydh s _ _ _ ls rt _ _ _ 1%nat(strlit "n")_ Cs En Dz eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
exact(YcNt _ pad 136 c Hb Hl ltac:(lia)ltac:(lia)).
+destruct(Ydh s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ Cs En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Gp in Eb;injection Eb as<-.
destruct(Ydh s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ Cs En Dc eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;destruct(P3 _ El)as(r&Q&Br);injection Q as<-.
refine(YbeK _ pad(w2n len)c Hb _ _ _);[rewrite n2w_w2n;exact Hl|lia|lia].
+destruct(Ydh s _ _ bd ls rt _ _ _ 0%nat(strlit "stp")_ Cs En Dk eq_refl eq_refl)as(base&_&Eb&_).
pose proof Eb as Eb';cbn[eval]in Eb';pose proof(P1 _ Eb')as Q;injection Q as ->.
exact(YfWF s _ bd ls rt c Cs En _ st eq_refl Eb ltac:(lia)Hc).
+destruct(Ydh s _ _ bd ls rt _ _ _ 0%nat(strlit "dst")_ Cs En Dc eq_refl eq_refl)as(base& -> &Eb&Hb).
cbn[eval]in Eb;rewrite Los in Eb;injection Eb as<-.
destruct(Ydh s _ _ _ ls rt _ _ _ 2%nat(strlit "n")_ Cs En Dc eq_refl eq_refl)as(len&_&El&Hl).
cbn[eval]in El;injection El as<-.
exact(YbeK _ o 32 c Hb Hl ltac:(lia)ltac:(lia)).
Qed.
Lemma entry3 {F}(s:state 64 F)f x y z b0 args vs body ls rt:code s=Yi ->FLOOKUP Yi f=Some([(x,One);(y,One);(z,One)],(b0,One)) ->
extra.OPT_MMAP(eval s)args=Some vs ->QJ.entry_call s f args body ls rt ->
exists wa wb wc,vs=[ValWord wa;ValWord wb;ValWord wc] /\body=b0/\ls=(FEMPTY|++list.ZIP([x;y;z],[ValWord wa;ValWord wb;ValWord wc])).
Proof.
intros C D Av(vs' &Av' &L&_);rewrite Av in Av';injection Av' as<-;unfold lookup_code in L;rewrite C,D in L.
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Rel);apply bool_decide_spec in Rel.
pose proof(YOK _ _ Rel)as RL;destruct vs as[|va[|vb[|vc[|vd r]]]];cbn in RL;try discriminate RL.
pose proof(YdjL _ _ 0 _ _ Rel eq_refl eq_refl)as Sa;pose proof(YdjL _ _ 1 _ _ Rel eq_refl eq_refl)as Sb;
pose proof(YdjL _ _ 2 _ _ Rel eq_refl eq_refl)as Sc;cbn in Sa,Sb,Sc.
destruct(YeST va(eq_sym Sa))as(wa& ->);destruct(YeST vb(eq_sym Sb))as(wb& ->);destruct(YeST vc(eq_sym Sc))as(wc& ->).
exists wa,wb,wc;split;[reflexivity|split;reflexivity].
Qed.
 
Theorem YfWM {F}(s:state 64 F)args bd ls rt c st pad:code s=Yi ->QJ.entry_call s(strlit "keccak256")args bd ls rt ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
w2n st+200<=scratchStart ->w2n pad+136<=scratchStart ->
forall vs nw o,extra.OPT_MMAP(eval s)args=Some vs ->nth_error vs 1=Some(ValWord nw) ->nth_error vs 2=Some(ValWord o) ->
w2n nw+136<dimword 64 ->w2n o+32<=scratchStart ->scratchStart<=w2n c ->YeW bd(set_locals ls(dec_clock s))c.
Proof.
intros C En Gs Gp Rs Rp vs nw o Av N1 N2 Fit Ro Hc.
destruct(entry3 s _ _ _ _ _ args vs bd ls rt C k_decls Av En)as(wa&wb&wc& -> & -> & ->).
cbn in N1,N2;injection N1 as<-;injection N2 as<-.
refine(YfWL(set_locals _(dec_clock s))st pad wc wb c C Gs Gp _ _ Fit Rs Rp Ro Hc).
- cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- split;[|split;[|split]];cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;[intros v Q;vm_compute in Q;discriminate Q..|reflexivity].
Qed.
End QbE0.

Module QbE1.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Import QsK QoV QaP Qpr Qa3 QkY Qgu QQ QbZ Qmp QcZ Qd9 Qah Qce Qag QJ Qaf QbX QAm Qwg Qyl Qaa Qbu Qap Quh QlI Qdv QoO Qox QqJ Qyq QDM Qmr Qda Qnc QbF Qkh QrR Qcs Qr4 QkS Qax QAD QEB QDN QER Qgp QD3 Qe8 QIm QIt QEC Qao.
Import Parameters.
Import alignment.
Import LowCells QbX Qacn QaCv.
Import list.
Import alist.
Import QqS QaeL QIv Qbl Qow QaP Qpr Qnf QkQ QZ QI4 Qhq QbI Qae Qav Qim QaZ QqL.
Open Scope N_scope.
 
Definition YfWN f:=YdLw f||bool_decide(f=strlit "alloc").
Example fresh_alloc_no_stores:forallb(YaG is_store YfWN)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YfWO tab(gw:list varname)(N off:N)(v:exp 64):bool:=YdM5 tab N off v||
match v with Var Global g=>existsb(fun h=>bool_decide(h=g))gw&&(off+8<=?N)|_=>false end.
 
Definition YfWP(key:varname)(N:N)(f:funname)(args:list(exp 64)):bool:=
(bool_decide(f=strlit "memzero") &&match args with[Var Local k;panLang.Const c]=>bool_decide(k=key) &&(w2n c<=?N) &&(w2n c+32<?18446744073709551616)|_=>false end) ||
(bool_decide(f=strlit "memcpy") &&match args with[Var Local k;_;panLang.Const c]=>bool_decide(k=key) &&(w2n c<=?N) &&(w2n c+32<?18446744073709551616)|_=>false end).
Lemma YfWQ key N f args:YfWP key N f args=true ->
(f=strlit "memzero" /\exists c,args=[Var Local key;panLang.Const c] /\w2n c<=N/\w2n c+32<18446744073709551616) \/
(f=strlit "memcpy" /\exists src c,args=[Var Local key;src;panLang.Const c] /\w2n c<=N/\w2n c+32<18446744073709551616).
Proof.
unfold YfWP;intro H;apply Bool.orb_true_iff in H as[H|H];apply Bool.andb_true_iff in H as(Ef&H);apply bool_decide_spec in Ef;subst f;[left|right];split;auto.
all:repeat match type of H with context[match ?x with _=>_ end]=>is_var x;destruct x;try discriminate H end.
all:repeat match goal with H:(_&&_)%bool=true|- _=>apply Bool.andb_true_iff in H as[H ?]end.
all:repeat match goal with H:bool_decide _=true|- _=>apply bool_decide_spec in H;subst end.
all:repeat match goal with H:(_<=? _)=true|- _=>apply N.leb_le in H|H:(_<? _)=true|- _=>apply N.ltb_lt in H end.
all:eauto.
Qed.
Lemma YfWR(k:option(option(varkind*varname)*option(eid*(varname*prog 64))))(b:bool):
match k with Some(None,None)=>b|_=>false end=true ->k=Some(None,None) /\b=true.
Proof. destruct k as[[[[]|][[? []]|]]|];intro H;try discriminate H;auto. Qed.
Fixpoint slot_ok(key:varname)(tab:list(varname*shape))(gw:list varname)(N:N)(p:prog 64):bool:=match p with
|panLang.Store a v=>match Yyi key a with Some off=>YfWO tab gw N off v|None=>false end
|Seq a b|If _ a b=>slot_ok key tab gw N a&&slot_ok key tab gw N b
|Dec k sh _ b=>negb(bool_decide(k=key)) &&match tab_find tab k with None=>true|Some sh'=>YdM3 sh' &&YdM3 sh end&&slot_ok key tab gw N b
|DecCall k sh f _ b=>YfWN f&&negb(bool_decide(k=key)) &&YdM3 sh&&match tab_find tab k with None=>true|Some sh'=>YdM3 sh' end&&slot_ok key tab gw N b
|Assign Local k _=>negb(bool_decide(key=k))
|panLang.Call k f args=>match k with Some(None,None)=>YfWP key N f args|_=>false end
|panLang.Skip|panLang.Return _|Raise _ _=>true
|_=>false end.
Lemma YfWS key tab gw N p:slot_ok key tab gw N p=true ->framed key p=true/\shape_checked p=true.
Proof.
induction p;cbn[slot_ok framed shape_checked];intro H;try discriminate H;try(split;reflexivity).
all:try(apply YfWR in H as(-> &_);split;reflexivity).
all:repeat match goal with H:(_&&_)%bool=true|- _=>apply Bool.andb_true_iff in H as[? ?]end;try solve[auto].
all:try(destruct v;[|discriminate H];split;[exact H|reflexivity]).
all:match goal with I1:slot_ok _ _ _ _ ?a=true->_,I2:slot_ok _ _ _ _ ?b=true->_,A:slot_ok _ _ _ _ ?a=true,B:slot_ok _ _ _ _ ?b=true|-_=>
destruct(I1 A)as[-> ->];destruct(I2 B)as[-> ->];split;reflexivity end.
Qed.
Lemma YfWT tab gw N off v:YfWO tab gw N off v=true ->off+8<=N.
Proof.
unfold YfWO,YdM5;intro H;apply Bool.orb_true_iff in H as[H|H];[apply Bool.orb_true_iff in H as[H|H]|].
- apply Bool.andb_true_iff in H as(_&H);apply N.leb_le;exact H.
- destruct v;try discriminate H;destruct v;try discriminate H;destruct(tab_find tab m);try discriminate H;
destruct(YdM4 s);try discriminate H;apply Bool.andb_true_iff in H as(_&H);apply N.leb_le;exact H.
- destruct v;try discriminate H;destruct v;try discriminate H;apply Bool.andb_true_iff in H as(_&H);apply N.leb_le;exact H.
Qed.
Theorem YfWU {F} key tab gw N p:slot_ok key tab gw N p=true ->forall(s:state 64 F)base a,code s=Yi ->Ya s key base ->YdM9 tab s ->
(forall h,List.In h gw ->YhL s h) ->w2n base+N<=dimword 64 ->(w2n a+8<=w2n base \/w2n base+N<=w2n a) ->YeW p s a.
Proof.
intros Sl s base a C K Ts Gw Fit Out.
assert(Inv:forall q u,reached p s q u ->(slot_ok key tab gw N q=true/\Ya u key base/\YdM9 tab u) \/excludes_site is_store YfWN q=true \/
exists b en,reached b en q u/\YeW b en a).
{ induction 1 as[|p' s' q u R IH Edge];[left;auto|].
pose proof(YP _ _ C _ _ R)as Cs.
destruct IH as[(Sq&Ku&Tu)|[Ex|(b&en&Rb&Ws)]];
[|right;left;exact(YC7 is_store YfWN fresh_alloc_no_stores _ _ _ _ Cs Edge Ex)
|right;right;exists b,en;split;[eapply reached_child;[exact Rb|exact Edge]|exact Ws]].
destruct Edge;cbn[slot_ok]in Sq;try discriminate Sq.
all:try(apply YfWR in Sq as(Ek&_);discriminate Ek).
all:try(match type of Sq with context[match ?x with _=>_ end]=>is_var x;destruct x as[[]|];discriminate Sq end).
- apply Bool.andb_true_iff in Sq as(Nk&Sb);apply Bool.andb_true_iff in Nk as(Nk&Tk);apply Bool.negb_true_iff in Nk.
left;split;[exact Sb|split].
+unfold Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Nk;discriminate Nk|exact Ku].
+intros y sh' v' Ty Fy;unfold set_var in Fy;cbn[set_locals locals]in Fy;rewrite FLOOKUP_UPDATE in Fy.
destruct(decide _)as[<-|_];[injection Fy as<-|exact(Tu y sh' v' Ty Fy)].
rewrite Ty in Tk;apply Bool.andb_true_iff in Tk as(A&B);destruct sh';try discriminate A;destruct sh;try discriminate B;congruence.
- apply Bool.andb_true_iff in Sq as(A&_);left;auto.
- apply Bool.andb_true_iff in Sq as(A&B);left;split;[exact B|].
destruct(YfWS _ _ _ _ _ A)as(Fk&Sc).
split;[unfold Ya;rewrite(Ybk key _ Fk _ _ None H Logic.I);exact Ku|].
intros y sh' v' Ty Fy.
pose proof(YbFQ y _ Sc _ _ None H Logic.I)as Ss;unfold YIQ in Ss;rewrite Fy in Ss.
destruct(FLOOKUP(locals s0)y)as[v0|]eqn:F0;[|discriminate Ss];injection Ss as Ss;rewrite Ss;exact(Tu y sh' v0 Ty F0).
- apply Bool.andb_true_iff in Sq as(A&B);left;destruct(negb _);auto.
- apply YfWR in Sq as(-> &Sq);right;right;eexists _,_;split;[apply reached_root|].
unfold Ya in Ku.
destruct(YfWQ _ _ _ _ Sq)as[(-> &c& -> &Lc&Sm)|(-> &src&c& -> &Lc&Sm)].
+apply(YdLv s0(strlit "memzero")_ _ _ _ a Cs ltac:(vm_compute;reflexivity)H).
intros d n A;cbn[extra.OPT_MMAP eval]in A;rewrite Ku in A;injection A as<- <-.
change(dimword 64)with 18446744073709551616 in*;lia.
+apply(YdOG s0 _ _ _ _ a Cs H).
intros d sv n A;cbn[extra.OPT_MMAP eval]in A;rewrite Ku in A.
destruct(eval s0 src);[|discriminate A];injection A as<- _<-.
change(dimword 64)with 18446744073709551616 in*;lia.
- right;left;repeat(apply Bool.andb_true_iff in Sq as(Sq&_));exact(Yeq is_store YfWN fresh_alloc_no_stores _ _ _ _ _ _ Cs H Sq).
- apply Bool.andb_true_iff in Sq as(Sq&Sb);apply Bool.andb_true_iff in Sq as(Sq&Tk);apply Bool.andb_true_iff in Sq as(Sq&Sh);
apply Bool.andb_true_iff in Sq as(_&Nk);apply Bool.negb_true_iff in Nk.
left;split;[exact Sb|split].
+unfold Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Nk;discriminate Nk|exact Ku].
+intros y sh' v' Ty Fy;unfold set_var in Fy;cbn[set_locals locals]in Fy;rewrite FLOOKUP_UPDATE in Fy.
destruct(decide _)as[<-|_];[injection Fy as<-|exact(Tu y sh' v' Ty Fy)].
rewrite Ty in Tk;destruct sh';try discriminate Tk.
match goal with E:shape_of _= ?x,S:YdM3 ?x=true|-_=>rewrite E;revert S;generalize x;intros z S;destruct z;try discriminate S;reflexivity end. }
split.
- intros e v u dst val R D V.
destruct(Inv _ _ R)as[(Sq&Ku&Tu)|[Ex|(b&en&Rb&Ws)]];[|cbn in Ex;discriminate Ex|exact(proj1 Ws _ _ _ _ _ Rb D V)];cbn[slot_ok]in Sq.
destruct(Yyi key e)as[off|]eqn:Fo;[|discriminate Sq].
rewrite(Yae5 key e off u base Fo Ku)in D;injection D as<-.
assert(Fo':w2n(base+n2w off)%w=w2n base+off)by(pose proof(YfWT _ _ _ _ _ Sq);apply Yq;change(dimword 64)with 18446744073709551616 in*;lia).
unfold YfWO in Sq;apply Bool.orb_true_iff in Sq as[S|S].
+unfold YdM5 in S;apply Bool.orb_true_iff in S as[S|S].
*apply Bool.andb_true_iff in S as(Sv&Le);apply N.leb_le in Le.
destruct(YdAf u v val Sv V)as(w& ->);apply YdM8;rewrite Fo';unfold ValWord;cbn[flatten length];change(N.of_nat 1)with 1;lia.
*destruct v;try discriminate S;destruct v;try discriminate S.
destruct(tab_find tab m)as[sh|]eqn:Tm;[|discriminate S].
destruct(YdM4 sh)as[n|]eqn:Fw;[|discriminate S].
apply Bool.andb_true_iff in S as(L1&L2);apply N.leb_le in L1,L2.
cbn[eval]in V;pose proof(YdM7 val sh n(Tu m sh val Tm V)Fw)as Ln.
apply YdM8;rewrite Fo',Ln;lia.
+destruct v;try discriminate S;destruct v;try discriminate S.
apply Bool.andb_true_iff in S as(Ex&Le);apply N.leb_le in Le.
apply existsb_exists in Ex as(h&I&Eh);apply bool_decide_spec in Eh;subst h.
destruct(YqJ _ _ _ _ _ R(Gw m I))as(w&W);cbn[eval]in V;rewrite W in V;injection V as<-.
apply YdM8;rewrite Fo';unfold ValWord;cbn[flatten length];change(N.of_nat 1)with 1;lia.
- intros e v u dst R D;destruct(Inv _ _ R)as[(Sq&_)|[Ex|(b&en&Rb&Ws)]];[discriminate Sq|cbn in Ex;discriminate Ex|exact(proj2 Ws _ _ _ _ Rb D)].
Qed.
Lemma YfWV(ps extra:list(varname*shape))y sh sh':NoDup(List.map fst ps) ->List.In(y,sh)ps ->tab_find(ps++extra)y=Some sh' ->sh=sh'.
Proof.
induction ps as[|[z t]ps IH];cbn[List.In List.map app tab_find];intros Nd I T;[destruct I|].
inversion Nd as[|? ? Nz Nd'];subst.
destruct I as[E|I].
- injection E as -> ->;rewrite(proj2(bool_decide_spec _)eq_refl)in T;injection T as ->;reflexivity.
- destruct(bool_decide(z=y))eqn:Z.
+apply bool_decide_spec in Z;subst z;exfalso;apply Nz;apply(in_map fst)in I;exact I.
+exact(IH Nd' I T).
Qed.
 
Definition fresh_room {F}(e:state 64 F)g args N(a:word 64):=forall body ls rt val u,entry_call e g args body ls rt ->
evaluate(body,set_locals ls(dec_clock e))=(Some(panSem.Return val),u) ->
exists m,val=ValWord m/\w2n m+N<=dimword 64/\(w2n a+8<=w2n m \/w2n m+N<=w2n a).
Theorem YfWW {F}(e:state 64 F)x g args r tab gw N a:code e=Yi ->YfWN g=true ->slot_ok x tab gw N r=true ->
tab_find tab x=None ->YdM9 tab e ->(forall h,List.In h gw ->YhL e h) ->fresh_room e g args N a ->
YeW(DecCall x One g args r)e a.
Proof.
intros C Fa Sl Nx Ts Gw Room.
assert(Main:forall q u,reached(DecCall x One g args r)e q u ->is_store q=true ->exists body en,reached body en q u/\YeW body en a).
{ intros q u R Sq.
destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(q1&u1&E1&R1)];[discriminate Sq|].
inversion E1;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>rename En into Ent end.
pose proof(Yeq is_store YfWN fresh_alloc_no_stores _ _ _ _ _ _ C Ent Fa)as X.
pose proof(YaT is_store YfWN fresh_alloc_no_stores _ _ q u(C:code(set_locals ls(dec_clock e))=Yi)X R1)as Off.
rewrite Sq in Off;discriminate Off.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>rename En into Ent end.
match goal with Bv:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename Bv into Bv0 end.
destruct(Room _ _ _ _ _ Ent Bv0)as(m& -> &Fit&Out).
eexists _,_;split;[exact R1|].
apply(YfWU x tab gw N _ Sl _ m a).
+cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Bv0);exact C.
+unfold Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction].
+intros y sh v Ty Fy;unfold set_var in Fy;cbn[set_locals locals]in Fy;rewrite FLOOKUP_UPDATE in Fy.
destruct(decide _)as[<-|_];[rewrite Nx in Ty;discriminate Ty|exact(Ts y sh v Ty Fy)].
+intros h I;match type of Bv0 with evaluate(_,?st)=_=>assert(G0:YhL st h)by exact(Gw h I)end.
destruct(Ytf _ _ _ _ h G0 Bv0)as(w&W);exists w;exact W.
+exact Fit.
+exact Out. }
split.
- intros dst_e val_e u dst v R D V.
destruct(Main _ _ R eq_refl)as(body&en&R' &Ws);exact(proj1 Ws _ _ _ _ _ R' D V).
- intros dst_e val_e u dst R D.
destruct(Main _ _ R eq_refl)as(body&en&R' &Ws);exact(proj2 Ws _ _ _ _ R' D).
Qed.
Lemma scratch_room {F}(e:state 64 F)n a:code e=Yi ->YdM2 e a ->fresh_room e(strlit "scratch_alloc")[panLang.Const n](w2n n)a.
Proof.
intros C(fp&sp&Fp&Sp&Ord&Out)body ls rt val u Ent Bv0.
pose proof Ent as(vs&A&L&_);cbn[extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite C,YdLz in L.
destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- _.
assert(Cn:code(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "n",One)],[ValWord n]))(dec_clock e))=Yi)by exact C.
destruct(YyT n _ _ _ Cn ltac:(unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Bv0)
as(p&low&Pp&Lp&Lq&Room& -> &_&_).
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord p))in Pp;change(FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord low))in Lp.
rewrite Sp in Pp;injection Pp as<-;rewrite Fp in Lp;injection Lp as<-.
specialize(Room Ord).
eexists;split;[reflexivity|].
pose proof(w2n_lt sp);change(dimword 64)with 18446744073709551616 in*;split;[lia|lia].
Qed.




 
Fixpoint ones(p:prog 64):list(varname*shape):=match p with
|Seq a b|If _ a b=>ones a++ones b
|Dec k One _ b|DecCall k One _ _ b=>(k,One)::ones b
|Dec _ _ _ b|DecCall _ _ _ _ b=>ones b
|_=>[]end.
Definition YfWX(g:funname)(ps:list(varname*shape))(body:prog 64):bool:=match body with
|DecCall x One g' [panLang.Const n]r=>bool_decide(g'=g) &&slot_ok x(ps++ones r)[strlit "empty_trie_root"](w2n n)r&&
match tab_find(ps++ones r)x with None=>true|Some _=>false end
|_=>false end.
Definition YfWY(g:funname)(o:option(list(varname*shape)*(prog 64*shape))):bool:=match o with Some(ps,(body,_))=>YfWX g ps body|None=>false end.
Definition YfWZ(g f:funname):bool:=YfWY g(FLOOKUP Yi f).
Lemma YfWa g o:YfWY g o=true ->exists ps body sh,o=Some(ps,(body,sh)) /\YfWX g ps body=true.
Proof. destruct o as[[ps[body sh]]|];cbn;intro H;[exists ps,body,sh;auto|discriminate H]. Qed.
Lemma YfWb g ps body:YfWX g ps body=true ->exists x n r,body=DecCall x One g[panLang.Const n]r/\
slot_ok x(ps++ones r)[strlit "empty_trie_root"](w2n n)r=true/\tab_find(ps++ones r)x=None.
Proof.
unfold YfWX;intro Fs.
repeat match type of Fs with context[match ?x with _=>_ end]=>is_var x;destruct x;try discriminate Fs end.
apply Bool.andb_true_iff in Fs as(Fs&Nx);apply Bool.andb_true_iff in Fs as(Gg&Sl);apply bool_decide_spec in Gg;subst g.
destruct(tab_find _ _)eqn:Nx' in Nx;[discriminate Nx|].
eexists _,_,_;split;[reflexivity|split;[exact Sl|exact Nx']].
Qed.
 
Strategy expand[YfWZ].
Strategy opaque[YfWY YfWX].

Lemma YfWc {F}(s:state 64 F)f args q ls rt ps body sh:code s=Yi ->FLOOKUP Yi f=Some(ps,(body,sh)) ->
entry_call s f args q ls rt ->q=body/\NoDup(List.map fst ps) /\(forall y v,FLOOKUP ls y=Some v ->exists sh',List.In(y,sh')ps/\shape_of v=sh').
Proof.
intros C T Entry;pose proof Entry as(vs&_&L&_).
pose proof(YdMC s _ vs q ls rt _ _ _ C T L)as Shp.
unfold lookup_code in L;rewrite C,T in L;destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as Hq _ _.
apply Bool.andb_true_iff in B as(Dis&_);apply ALL_DISTINCT_NoDup_list in Dis.
split;[symmetry;exact Hq|split;[exact Dis|exact Shp]].
Time Qed.
Theorem YfWd {F}(s:state 64 F)g f args q ls rt a:code s=Yi ->YfWN g=true ->YfWZ g f=true ->entry_call s f args q ls rt ->
YhL s(strlit "empty_trie_root") ->(forall n,fresh_room(set_locals ls(dec_clock s))g[panLang.Const n](w2n n)a) ->
YeW q(set_locals ls(dec_clock s))a.
Proof.
intros C Fa Fs Entry G Room.
destruct(YfWa g _ Fs)as(ps&body&sh&T&Fm).
destruct(YfWc s f args q ls rt ps body sh C T Entry)as(-> &Dis&Shp).
clear T Entry.
destruct(YfWb g ps body Fm)as(x&n&r& -> &Sl&Nx').
apply(YfWW(set_locals ls(dec_clock s))_ _ _ _ _ _ _ a C Fa Sl Nx').
- intros y sh' v Ty Fy;destruct(Shp y v Fy)as(sh0&I&S);rewrite S;exact(YfWV _ _ _ _ _ Dis I Ty).
- intros h[<-|[]];exact G.
- apply Room.
Time Qed.
Definition YfWe:=List.map strlit["htab_new";"node_new_hashed";"node_new_leaf";"node_new_ext";"mpt_new";"acct_new";"lst_new";"node_new_branch";"msg_new";"acct_copy"].
Definition YfWf:=List.map strlit["htab_new_scratch";"lst_new_scratch"].


Definition YfWg(f:funname):bool:=existsb(fun h=>bool_decide(h=f))(YfWe++YfWf).








 
End QbE1.

Module QbE2.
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
Import Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw Ql3 Qah QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qax Qan QZ Qbu QaT Qaj Qcs QcY Qdx QcG QaM QaO Qck Qa9 Qva Qbl QrV Qt1 QbI Qa1 Qex QfE Qcb QQ Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB Qbc QC8 Qbv Qeq Qft QEj Qab Qai Qq2 QjD Qaf QfW Qao Qdu QJ QfC QEd Qac Qag QmA QbH QDC QfF Qfo QbE QgN Qaa QaI QgV Qxo QG QwF QDm QcU QbO QlE Qad QG7 QE8 QHf Qam Qrg QbX QsS Qae QyZ QC3 Qh8 QD4 QEx QGM.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm. Open Scope N_scope. Local Opaque evaluate Yi. Import QsK. Import QoV QaP. Import Qpr Qa3 Qgu QQ QbZ Qmp QcZ Qd9 Qah Qce Qag. Import QJ Qaf QbX QAm Qwg. Import Qaa Qbu Qap Qdv QoO Qox QqJ Qyq QDM QbF Qax QAD QEB QDN QER Qgp QD3 QcA QvU Qdt QcH ProtectedGlobal QAH Qay QB3 Qe8 QEC QF4 Qkq Qao QrR Qkh Qr4 Qcs QkS Qmr Qda QlI Quh Qab QGo LowCells QGr QGs QF5 Qav QF8 Qyl QiU Qbz Qnc QkY QFE QE8 Qbv.
Import QGF.
Import Parameters.
Import QFy Qi1.

Import QG3 QAW QGC QGG QJE Qah Qi2 QHt QqS QaeL QIv QaeO QHE QaeP Q5G QID QbD.
Import list.
Import alist.
Open Scope N_scope.
 
Import QqL QbE1 QbI QI4 QGF.
Open Scope N_scope.
 
Definition w4(f:funname):bool:=w3 f||YfWg f.












 
End QbE2.

Module Q6I.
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
Import Qy9 QxK Qzs Qgj Qc6 QBb QfI Qgx QbV Qjw Ql3 Qah QDV QCL QC5 QDs Qyp Qu9 Qbf QvJ Qvn Qe0 Qax Qan QZ Qbu QaT Qaj Qcs QcY Qdx QcG QaM QaO Qck Qa9 Qva Qbl QrV Qt1 QbI Qa1 Qex QfE Qcb QQ Qdp Qih QdT Qqu QdN Qsh Qfh QzJ QmW QcB Qbc QC8 Qbv Qeq Qft QEj Qab Qai Qq2 QjD Qaf QfW Qao Qdu QJ QfC QEd Qac Qag QmA QbH QDC QfF Qfo QbE QgN Qaa QaI QgV Qxo QG QwF QDm QcU QbO QlE Qad QG7 QE8 QHf Qam Qrg QbX QsS Qae QyZ QC3 Qh8 QD4 QEx QGM.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm. Open Scope N_scope. Local Opaque evaluate Yi. Import QsK. Import QoV QaP. Import Qpr Qa3 Qgu QQ QbZ Qmp QcZ Qd9 Qah Qce Qag. Import QJ Qaf QbX QAm Qwg. Import Qaa Qbu Qap Qdv QoO Qox QqJ Qyq QDM QbF Qax QAD QEB QDN QER Qgp QD3 QcA QvU Qdt QcH ProtectedGlobal QAH Qay QB3 Qe8 QEC QF4 Qkq Qao QrR Qkh Qr4 Qcs QkS Qmr Qda QlI Quh Qab QGo LowCells QGr QGs QF5 Qav QF8 Qyl QiU Qbz Qnc QkY QFE QE8 Qbv.
Import QGF.
Import Parameters.
Import QFy Qi1.

Import QG3 QAW QGC QGG QJE Qah Qi2 QHt QqS QaeL QIv QaeO QHE QaeP Q5G QID QbD.
Import list.
Import alist.
Open Scope N_scope.
 
Import QqL QbE1 QbI QI4 QGF.
Open Scope N_scope.
Import QbE2 QbE1 QaeP QqL QIv Qav Qda QbI QAD QlI.
Open Scope N_scope.
 
Definition bulk_f(f:funname):bool:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "memcpy").






 
Definition YfWh {F}(s:state 64 F)(f:funname)(args:list(exp 64))(rec:word 64):=
(f=strlit "memzero" ->forall d n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=w2n rec) /\
(f=strlit "memcpy" ->forall d src n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+w2n n<=w2n rec).
Lemma YfWi f:bulk_f f=true ->f=strlit "memzero" \/f=strlit "memcpy".
Proof. unfold bulk_f;intro H;apply Bool.orb_true_iff in H as[H|H];apply bool_decide_spec in H;auto. Qed.
End Q6I.

Module QbE3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qox QAD Qnf QbDs Qm6 QAO Qwz QbDt QbDu QvP QYD QBe QqO QQ Qos QCc QDt QiA Q4A Qay8 Q5Q Qax Qxu QgC Qim QIv Qci QdZ QbE0 Q6I.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition YfWj {F}(s:state 64 F)(f:funname)(args:list(exp 64))(H:N):=
(f=strlit "memzero" ->forall d n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=H) /\
(f=strlit "memcpy" ->forall d src n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+w2n n<=H).
Definition scratch_site {F} root(e s:state 64 F)f args:=exists y sh sz k t sp0 fp0,
lreach root e(DecCall y sh(strlit "scratch_alloc")[sz]k)t/\
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp0) /\FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp0) /\
(w2n fp0<=w2n sp0 ->YfWj s f args(w2n sp0)) /\
FLOOKUP(globals s)(strlit "cur_cont")=FLOOKUP(globals t)(strlit "cur_cont") /\FLOOKUP(globals s)(strlit "ev")=FLOOKUP(globals t)(strlit "ev").
 








 
End QbE3.

Module QbE4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal QbX Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qbu QiV Qkf QpU Qda Que RunInvCont Qum Qh2 Qtb.
Import QmZ SiteEm QrI Qs0 Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox CoreSites3 QhP Qbc QhY Qsy Qss Qe8 QaU Qs8 Qav QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel Qady Qadz Qmd QaB QdU Qon QaZ QaD QaeD Qti QaK Qa3 Qae Qaw QbJ QqL QsE QbDn.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Q6I.
 




Import Q4w.
 
Lemma copy_entry {F}(e:state 64 F)(ev rec:word 64):pcore ev rec e ->Yd7(w2n rec)(globals e) ->w2n rec+104<=w2n ev ->
exists mem cur cap fp sp sp0,FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) /\Yj e ev 16=panSem.Word sp0/\
Yj e ev 24=panSem.Word mem/\Yj e ev 32=panSem.Word cur/\Yj e ev 40=panSem.Word cap/\w2n cur mod 32=0/\
FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) /\
w2n mem+w2n cap<=w2n fp/\w2n fp<=w2n sp/\w2n cur<=w2n cap/\w2n sp+64<=w2n ev.
Proof.
intros(Ev& ((mem&len&cap&fp&C24&C32&C40&Fp&L1&L2&L3) &_&_&_) & (base&sp0&scap&fp2&C8&C16&_))
(fp' &sp&Fp' &Sp&O1&O2)B.
rewrite Fp in Fp';injection Fp' as<-.
exists mem,len,cap,fp,sp,sp0;repeat split;first[assumption|lia].
Qed.




 
End QbE4.

Module QDz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qox QAD Qnf QbDs Qm6 QAO Qwz QbDt QbDu QvP QYD QBe QqO QQ Qos QCc QDt QiA Q4A Qay8 Q5Q Qax Qxu QgC QbE0 QbDz QbDw Qci QoL Q6I QbE3 QbE4 Qel QdZ.
Local Opaque Yi guestAst evaluate dispatcher.

 
Definition wkeep {F}(ev:word 64)(s z:state 64 F):=
(forall i,(i=16 \/i=24 \/i=32 \/i=40 \/i=64) ->memory z(ev+n2w i)%w=memory s(ev+n2w i)%w) /\
(forall k,(k=strlit "ev" \/k=strlit "frame_mem_ptr" \/k=strlit "scratch_ptr") ->FLOOKUP(globals z)k=FLOOKUP(globals s)k).
Definition xkeep {F} root(e:state 64 F)(ev:word 64):=forall q0 s0 f0 a0 b0 ls0 rt0 v0 z0,lreach root e q0 s0 ->YN q0 f0 a0 ->
(f0=strlit "to_address_masked" \/f0=strlit "warm_after_charge" \/f0=strlit "ext_code_of") ->entry_call s0 f0 a0 b0 ls0 rt0 ->
evaluate(b0,set_locals ls0(dec_clock s0))=(Some(panSem.Return v0),z0) ->wkeep ev s0 z0.
Lemma tdec {F} root(e:state 64 F)k sh f args tl s q u:lreach root e(DecCall k sh f args tl)s ->lreach(DecCall k sh f args tl)s q u ->
(q=DecCall k sh f args tl/\u=s) \/exists body ls rt val z,entry_call s f args body ls rt/\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh/\
lreach root e tl(set_var k val(set_locals(locals s)z)) /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intros P R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
pose proof(lrs _ _ _ _ _ _ P L)as P'.
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|split;eassumption]]].
Qed.
Lemma tseq {F} root(e:state 64 F)a b s q u:lreach root e(Seq a b)s ->lreach(Seq a b)s q u ->
(q=Seq a b/\u=s) \/lreach a s q u \/exists w,evaluate(a,s)=(None,w) /\lreach root e b w/\lreach b w q u.
Proof.
intros P R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
pose proof(lrs _ _ _ _ _ _ P L)as P'.
inversion L;subst;[left;exact R'|right;eexists;split;[eassumption|split;eassumption]].
Qed.
Lemma tif {F} root(e:state 64 F)g a b s q u:lreach root e(If g a b)s ->lreach(If g a b)s q u ->
(q=If g a b/\u=s) \/exists w,eval s g=Some(ValWord w) /\lreach root e(if negb(bool_decide(w=n2w 0))then a else b)s/\
lreach(if negb(bool_decide(w=n2w 0))then a else b)s q u.
Proof.
intros P R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
pose proof(lrs _ _ _ _ _ _ P L)as P'.
inversion L;subst;eexists;split;[eassumption|split;eassumption].
Qed.
Lemma W_writer {F} ev mem cur cap g(s:state 64 F)b ls k v z:Wst ev mem cur cap g s ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->wkeep ev s z ->
Wst ev mem cur cap(globals z)(set_var k v(set_locals(locals s)z)) /\
Yj(set_var k v(set_locals(locals s)z))ev 16=Yj s ev 16/\Yj(set_var k v(set_locals(locals s)z))ev 64=Yj s ev 64/\
(forall kk,(kk=strlit "ev" \/kk=strlit "frame_mem_ptr" \/kk=strlit "scratch_ptr") ->FLOOKUP(globals z)kk=FLOOKUP g kk).
Proof.
intros(C&M&G&C24&C32&C40)E(Kc&Kg).
unfold Yj in*;cbn[memory set_var set_locals].
split;[|split;[apply Kc;lia|split;[apply Kc;lia|intros kk Hk;rewrite<-G;exact(Kg kk Hk)]]].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(YQ _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[reflexivity|].
unfold Yj;cbn[memory set_var set_locals];rewrite !Kc by lia;repeat split;assumption.
Qed.
Lemma W_stmt {F} ev mem cur cap g(s:state 64 F)b ls v z:Wst ev mem cur cap g s ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->wkeep ev s z ->
Wst ev mem cur cap(globals z)(set_locals(locals s)z) /\Yj(set_locals(locals s)z)ev 64=Yj s ev 64/\
(forall kk,(kk=strlit "ev" \/kk=strlit "frame_mem_ptr" \/kk=strlit "scratch_ptr") ->FLOOKUP(globals z)kk=FLOOKUP g kk).
Proof.
intros(C&M&G&C24&C32&C40)E(Kc&Kg).
unfold Yj in*;cbn[memory set_locals].
split;[|split;[apply Kc;lia|intros kk Hk;rewrite<-G;exact(Kg kk Hk)]].
split;[cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(YQ _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[reflexivity|].
unfold Yj;cbn[memory set_locals];rewrite !Kc by lia;repeat split;assumption.
Qed.
End QDz.

Module QC0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QiA Qxu.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qox QAD Qnf QbDs Qm6 QAO Qwz QbDt QbDu QvP QYD QqO QQ Qos QCc QDt QiA Q4A Qay8 Q5Q Qax Qxu QgC.
Import QA8 QEc QbDv LinRel Qt9 QBe QDH QET LinDom.
Open Scope N_scope.
Import QbDw QbDx QbDy Qt9 QPr Qul Qfo QaB Qae Qel QdZ QDz QlW QcH QdU Qaw.
 
Lemma YfWk {F}(s t:state 64 F)ret:code s=Yi ->
evaluate(Yh guestFn_u256_to_be_min,s)=(Some(panSem.Return ret),t) ->exists n,ret=ValWord n/\w2n n<=32.
Proof.
intros C E;unfold Yh in E;cbn[guestFn_u256_to_be_min body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&lv&mid&last&Args&Look&Call&Run&_).
assert(Fn:FLOOKUP Yi(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_byte_length,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YbE2(set_locals _(dec_clock s))_ lv C Call)as(n& -> &Le).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v0&z0&V0&Tail&_).
lazymatch type of Tail with evaluate(Seq ?lp _,?st)=_=>
destruct(YK5 _ _ _ _ _ Tail)as[Early|(u&Loop&Ret)];
[exfalso;exact(no_return_sound(lp,st)ltac:(vm_compute;reflexivity)_ _ Early ret eq_refl)|];
pose proof(YeG(strlit "len")(lp,st)ltac:(vm_compute;reflexivity)None u Loop(or_introl eq_refl))as K end.
apply YtR in Ret;cbn[eval]in Ret;rewrite K in Ret;cbn[snd]in Ret.
rewrite Ys4 in Ret by discriminate;rewrite YnF in Ret;injection Ret as<-.
exists n;split;[reflexivity|exact Le].
Qed.
Lemma YfWl {F}(s t:state 64 F)(d hp:word 64)ret:code s=Yi ->Ya s(strlit "dst")d ->w2n d+56<=dimword 64 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
evaluate(Yh guestFn_rlp_put_u256,s)=(Some(panSem.Return ret),t) ->exists w,ret=ValWord w/\w2n w<=33.
Proof.
intros C D Fit Hp Hl E;unfold Yh in E;cbn[guestFn_rlp_put_u256 body]in E.
change(w2n Yz)with 2952790016 in Hl.
 
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs1&pc1&ls1&sh1&mk&z1&u1&Args1&Look1&B1&E1&_).
cbn[extra.OPT_MMAP]in Args1;injection Args1 as<-.
assert(Fm:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C,Fm in Look1;destruct(_&&_)%bool in Look1;[injection Look1 as<- <- <-|discriminate Look1].
unfold Yh in B1;cbn[guestFn_heap_mark body]in B1.
lazymatch type of B1 with evaluate(_,?st)=_=>assert(V1:eval st(Var Global(strlit "heap_ptr"))=Some(ValWord hp))by(cbn[eval];exact Hp)end.
destruct(YlZ _ _ _ _ _ V1 B1)as(-> & ->).
set(s1:=set_var(strlit "mark")_ _)in E1.
assert(C1:code s1=Yi)by exact C.
 
destruct(Ya8 _ _ _ _ _ _ _ _ E1)as(vs2&pc2&ls2&sh2&tv&z2&u2&Args2&Look2&B2&E2&_).
cbn[extra.OPT_MMAP eval]in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite C1,Yew in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of B2 with evaluate(_,?st)=_=>
destruct(YdT st z2(n2w 32)tv C1 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)B2)
as(p0&Hp0&_&_& -> &_&_)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
set(s2:=set_var(strlit "tmp")_ _)in E2.
assert(C2:code s2=Yi)by(unfold s2;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B2);exact C1).
 
destruct(Ya8 _ _ _ _ _ _ _ _ E2)as(vs3&pc3&ls3&sh3&nv&z3&u3&Args3&Look3&B3&E3&_).
assert(Lt2:FLOOKUP(locals s2)(strlit "tmp")=Some(ValWord hp))by(unfold s2;exact(YsI _ _ _ _)).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Lt2 in Args3.
destruct(FLOOKUP(locals s2)(strlit "v"))as[vv|]in Args3;[|discriminate Args3];injection Args3 as<-.
assert(Ftb:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look3;rewrite C2,Ftb in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of B3 with evaluate(_,?st)=_=>
destruct(YbE9 st z3 hp nv C2 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(change(dimword 64)with 18446744073709551616;lia)B3)as(len& -> &Len&_&_)end.
set(s3:=set_var(strlit "n")_ _)in E3.
assert(C3:code s3=Yi)by(unfold s3;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B3);exact C2).
 
destruct(Ya8 _ _ _ _ _ _ _ _ E3)as(vs4&pc4&ls4&sh4&wv&z4&u4&Args4&Look4&B4&E4&_).
assert(Ld3:FLOOKUP(locals s3)(strlit "dst")=Some(ValWord d))by(unfold s3,s2,s1;rewrite !YlY by discriminate;exact D).
assert(Lt3:FLOOKUP(locals s3)(strlit "tmp")=Some(ValWord hp))by(unfold s3;rewrite YlY by discriminate;exact Lt2).
assert(Ln3:FLOOKUP(locals s3)(strlit "n")=Some(ValWord len))by(unfold s3;exact(YsI _ _ _ _)).
cbn[extra.OPT_MMAP eval]in Args4;rewrite Ld3,Lt3,Ln3 in Args4;injection Args4 as<-.
assert(Frb:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look4;rewrite C3,Frb in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- <- <-|discriminate Look4].
lazymatch type of B4 with evaluate(_,?st)=_=>
destruct(YbEI st z4 d len wv C3
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(lia)Fit B4)as(k&Kb& -> &_&_)end.
 
set(s4:=set_var(strlit "w")_ _)in E4.
pose proof(fun H=>QaB.YaD _ _ _ _ _ H E4)as RS;destruct(RS eq_refl)as(u5&Rel&Ret).
destruct(call_none _ _ _ _ Rel)as(b5&ls5&rt5&v5&z5&En5&Eb5& ->).
apply YtR in Ret;change(FLOOKUP(locals s4)(strlit "w")=Some ret)in Ret.
unfold s4 in Ret;rewrite YsI in Ret;injection Ret as<-.
exists(n2w k);split;[reflexivity|rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]].
Qed.
Definition PH {F}(prel:funname->list(nat*plin))(s:state 64 F)f args:=
forall vs,extra.OPT_MMAP(eval s)args=Some vs ->forall jp,In jp(prel f) ->YSa scratchStart jp vs.
Theorem YfWm {F}(e:state 64 F)rets prel se env b q s f args:
chkRn(fun _=>true)(fun _=>[([],[])])(fun _=>false)[]rets prel(fun _=>[])(fun _=>[])se env([],[])[] []b=true ->code e=Yi ->
okH scratchStart env e ->sok se e ->
(forall y sh a tl(u:state 64 F),lreach b e(DecCall y sh(strlit "alloc")a tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
(forall(u:state 64 F)g a body ls rt val z ie lo hi,code u=Yi ->iok ie u ->rets g a ie=Some(lo,hi) ->
entry_call u g a body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->exists w,val=ValWord w/\lo<=w2n w<=hi) ->
lreach b e q s ->YN q f args ->PH prel s f args.
Proof.
intros Ck Ce Oh Os HA HR R Here vs Av.
pose proof QbDt.scratch_room2 as Hd0;assert(Hd:scratchStart<dimword 64)by lia.
assert(HG:forall p(u:state 64 F),lreach b e p u ->okG scratchStart[]u)by(intros p u _ g c p0[]).
assert(HRR:forall(u:state 64 F)g a vs body ls rt val z,code u=Yi ->extra.OPT_MMAP(eval u)a=Some vs ->entry_call u g a body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->
forall pb,In pb((fun _=>[]:list(plin*Z))g) ->exists w pv,val=ValWord w/\pval(fst pb)vs=Some pv/\(pv+snd pb*Z.of_N(w2n w)<=0)%Z)
by(intros u g a vs0 body ls rt val z _ _ _ _ pb[]).
destruct(chkRn_sound(fun _=>true)(fun _=>[([],[])])(fun _=>false)[]rets prel(fun _=>[])(fun _=>[])scratchStart b e Ce Hd(N.le_refl _)HA HG HR HRR
se env([],[]) [] []q s Ck Oh(okR_nil _ e)(okIx_nil _)(YeR3 _)Os R)
as(se' &env' &lr&ix&ie&A&O&OR&Oi&Ii&So).
pose proof(cokRn_of(fun _=>true)(fun _=>[([],[])])(fun _=>false)[]rets prel(fun _=>[])(fun _=>[])se' env' lr ix ie q f args A Here)as Cok.
assert(Og:okG scratchStart[]s)by(intros g c p0[]).
exact(proj1(cokR_req(fun _=>true)(fun _=>[([],[])])(fun _=>false)[]rets prel(fun _=>[])scratchStart _ _ _ _ _ _ _ _ Hd O OR Oi Ii Og Cok Av)).
Qed.
Lemma YfWn H k(c:N)vs(p:word 64):YSa H(k,(Z.of_N c,[]))vs ->nth_error vs k=Some(ValWord p) ->w2n p+c<=H.
Proof.
intros Ph Np;destruct(Ph p Np)as(pv&Pv&B);unfold pval in Pv;cbn[fst snd pvt option_map]in Pv.
pose proof(f_equal(fun o=>match o with Some z=>z|None=>0%Z end)Pv)as Pq;cbv beta iota in Pq;subst pv;lia.
Qed.
Lemma ph_lin H k(c:N)i vs(p n:word 64):YSa H(k,(Z.of_N c,[(i,1%Z)]))vs ->nth_error vs k=Some(ValWord p) ->
nth_error vs i=Some(ValWord n) ->w2n p+c+w2n n<=H.
Proof.
intros Ph Np Nn;destruct(Ph p Np)as(pv&Pv&B);unfold pval in Pv;cbn[fst snd pvt]in Pv;rewrite Nn in Pv;cbn[ValWord option_map]in Pv.
pose proof(f_equal(fun o=>match o with Some z=>z|None=>0%Z end)Pv)as Pq;cbv beta iota in Pq;subst pv;lia.
Qed.
Definition YfWo {F}(s:state 64 F)(f:funname)(args:list(exp 64)):=
f=strlit "rlp_put_u256" ->forall d v,extra.OPT_MMAP(eval s)args=Some[ValWord d;v] ->w2n d+41<=scratchStart.
Definition rlp_only {F}(s:state 64 F)(f:funname)(args:list(exp 64)):=
f=strlit "rlp_encode_bytes" ->forall d src n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->w2n d+9+w2n n<=scratchStart.
Lemma YfWp {F} prel(s:state 64 F)f args:prel(strlit "memzero")=[(0%nat,(0%Z,[(1%nat,1%Z)]))] ->prel(strlit "memcpy")=[(0%nat,(0%Z,[(2%nat,1%Z)]))] ->
PH prel s f args ->YfW6 s f args.
Proof.
intros Pz Pc Ph;split.
- intros ->d n Av;pose proof(Ph _ Av)as Q;rewrite Pz in Q;pose proof(ph_lin _ 0%nat 0 1%nat _ d n(Q _(or_introl eq_refl))eq_refl eq_refl);lia.
- intros ->d src n Av;pose proof(Ph _ Av)as Q;rewrite Pc in Q;pose proof(ph_lin _ 0%nat 0 2%nat _ d n(Q _(or_introl eq_refl))eq_refl eq_refl);lia.
Qed.
Lemma ph_kb {F} prel(s:state 64 F)f args:prel(strlit "keccak256")=[(2%nat,(32%Z,[]))] ->prel(strlit "buffer_read")=[(4%nat,(0%Z,[(3%nat,1%Z)]))] ->
PH prel s f args ->
(f=strlit "keccak256" ->forall a n o,extra.OPT_MMAP(eval s)args=Some[ValWord a;ValWord n;ValWord o] ->w2n o+32<=scratchStart) /\
(f=strlit "buffer_read" ->forall b l off sz o,extra.OPT_MMAP(eval s)args=Some[ValWord b;ValWord l;ValWord off;ValWord sz;ValWord o] ->
w2n o+w2n sz<=scratchStart).
Proof.
intros Pk Pb Ph;split.
- intros ->a n o Av;pose proof(Ph _ Av)as Q;rewrite Pk in Q;exact(YfWn _ 2%nat 32 _ o(Q _(or_introl eq_refl))eq_refl).
- intros ->b l off sz o Av;pose proof(Ph _ Av)as Q;rewrite Pb in Q;pose proof(ph_lin _ 4%nat 0 3%nat _ o sz(Q _(or_introl eq_refl))eq_refl eq_refl);lia.
Qed.


Lemma ph_put {F} prel(s:state 64 F)f args:prel(strlit "rlp_put_u256")=[(0%nat,(41%Z,[]))] ->PH prel s f args ->YfWo s f args.
Proof. intros Pp Ph ->d v Av;pose proof(Ph _ Av)as Q;rewrite Pp in Q;exact(YfWn _ 0%nat 41 _ d(Q _(or_introl eq_refl))eq_refl). Qed.
Definition prelP(f:funname):list(nat*plin):=if bool_decide(f=strlit "rlp_put_u256")then[(0%nat,(41%Z,[]))]else prelA f.
Definition prelPE(f:funname):list(nat*plin):=if bool_decide(f=strlit "rlp_encode_bytes")then[]else prelP f.
Definition retsP(g:funname)(a:list(exp 64))(ie:ienv):option(N*N):=if bool_decide(g=strlit "u256_to_be_min")then Some(0,32)else None.
Local Example prelP_eq:prelP(strlit "memzero")=[(0%nat,(0%Z,[(1%nat,1%Z)]))] /\prelP(strlit "memcpy")=[(0%nat,(0%Z,[(2%nat,1%Z)]))] /\
prelP(strlit "keccak256")=[(2%nat,(32%Z,[]))] /\prelP(strlit "buffer_read")=[(4%nat,(0%Z,[(3%nat,1%Z)]))] /\
prelP(strlit "rlp_encode_bytes")=[(0%nat,(9%Z,[(2%nat,1%Z)]))] /\prelP(strlit "rlp_put_u256")=[(0%nat,(41%Z,[]))] /\
prelPE(strlit "memzero")=[(0%nat,(0%Z,[(1%nat,1%Z)]))] /\prelPE(strlit "memcpy")=[(0%nat,(0%Z,[(2%nat,1%Z)]))] /\
prelPE(strlit "keccak256")=[(2%nat,(32%Z,[]))] /\prelPE(strlit "buffer_read")=[(4%nat,(0%Z,[(3%nat,1%Z)]))] /\
prelPE(strlit "rlp_put_u256")=[(0%nat,(41%Z,[]))].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma retsP_sound {F}(u:state 64 F)g a body ls rt val z ie lo hi:code u=Yi ->iok ie u ->retsP g a ie=Some(lo,hi) ->
entry_call u g a body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return val),z) ->exists w,val=ValWord w/\lo<=w2n w<=hi.
Proof.
intros Cu _ Q(vs&_&L&_)Run;unfold retsP in Q;destruct(bool_decide(g=strlit "u256_to_be_min"))eqn:D;[|discriminate Q].
apply bool_decide_spec in D;subst g;injection Q as<- <-.
assert(Ftb:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Ftb in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
destruct(YfWk(set_locals _(dec_clock u))z val Cu Run)as(n& -> &Le);exists n;split;[reflexivity|lia].
Qed.
Definition chkP(prel:funname->list(nat*plin))(se:senv)(env:renv)(b:prog 64):bool:=
chkRn(fun _=>true)(fun _=>[([],[])])(fun _=>false)[]retsP prel(fun _=>[])(fun _=>[])se env([],[])[] []b.
Local Example put_ok:chkP prelP[(strlit "dst",One)][(strlit "dst",41)](bodyof(strlit "rlp_put_u256"))=true.
Proof. vm_compute;reflexivity. Qed.
Local Example ra_ok:chkP prelPE[] [](bodyof(strlit "recover_authority"))=true.
Proof. vm_compute;reflexivity. Qed.
 


Lemma tdecl {F} root(e:state 64 F)x sh ex p s q u:lreach root e(Dec x sh ex p)s ->lreach(Dec x sh ex p)s q u ->
(q=Dec x sh ex p/\u=s) \/exists v,eval s ex=Some v/\lreach root e p(set_var x v s) /\lreach p(set_var x v s)q u.
Proof.
intros P R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
pose proof(lrs _ _ _ _ _ _ P L)as P'.
inversion L;subst;eexists;split;[eassumption|split;eassumption].
Qed.
Lemma tguard {F} root(e:state 64 F)g e0 rest s q u:lreach root e(Seq(If g(panLang.Return e0)panLang.Skip)rest)s ->
lreach(Seq(If g(panLang.Return e0)panLang.Skip)rest)s q u ->
(forall f a,~YN q f a) \/exists w,evaluate(If g(panLang.Return e0)panLang.Skip,s)=(None,w) /\lreach root e rest w/\lreach rest w q u.
Proof.
intros P R;destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(w&E&P' &R')]];[left;intros f a H;exact H| |right;exists w;auto].
left;destruct(YdOL _ _ _ _ _ _ Rl)as[(-> &_)|(gw&_&Rb)];[intros f a H;exact H|].
destruct(negb(bool_decide(gw=n2w 0)));apply YMr in Rb;try(subst q;intros f a H;exact H);apply YdOO;exact Logic.I.
Qed.
Ltac adv P R Here:=
let P':=fresh "P" in let R':=fresh "R" in
lazymatch type of R with
|lreach(DecCall _ _ _ _ _)_ _ _=>destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(?b& ?ls& ?rt& ?v& ?z& ?En& ?Ev& ?Sh&P' &R')];
[notsite Here|];clear P R;rename P' into P;rename R' into R
|lreach(Dec _ _ _ _)_ _ _=>destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(?v& ?Ev&P' &R')];
[notsite Here|];clear P R;rename P' into P;rename R' into R
|lreach(Seq(If _(panLang.Return _)panLang.Skip)_)_ _ _=>destruct(tguard _ _ _ _ _ _ _ _ P R)as[No|(?w& ?Ew&P' &R')];
[exfalso;exact(No _ _ Here)|];clear P R;rename P' into P;rename R' into R
end.
 
Theorem YfWq {F}(e u:state 64 F)q args:code e=Yi ->
(forall y sh a tl(x:state 64 F),lreach(Yh guestFn_recover_authority)e(DecCall y sh(strlit "alloc")a tl)x ->
exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach(Yh guestFn_recover_authority)e q u ->YN q(strlit "rlp_encode_bytes")args ->
rlp_only u(strlit "rlp_encode_bytes")args/\
exists buf p off,Ya u(strlit "buf")buf/\Ya u(strlit "p")p/\
w2n buf+128<=scratchStart/\w2n p=w2n buf+10+off/\off<=33.
Proof.
intros Ce HA R Here.
pose proof(Qa2.lr0(Yh guestFn_recover_authority)e)as P.
unfold Yh in R;cbn[guestFn_recover_authority body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_recover_authority)e bd e)in P end.
do 11 adv P R Here.
 
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(b12&ls12&rt12&v12&z12&En12&E12&Sh12&P12&R12)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?st=>set(s11:=st)in*end.
destruct(HA _ _ _ _ _ P)as(hp&Hp&Hle).
assert(C11:code s11=Yi)by exact(Yc2 _ _ _ _ Ce P).
destruct(YpX s11 _ _ b12 ls12 rt12 _ _ _[ValWord(n2w 128)]C11 Yew En12 eq_refl)as(-> & ->).
lazymatch type of E12 with evaluate(_,?st)=_=>
destruct(YdT st z12(n2w 128)v12 C11 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)E12)
as(p0&Hp0&Room&Lim& -> &_&Glob)end.
change(FLOOKUP(globals s11)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
change(w2n Yz)with 2952790016 in Room,Lim;change scratchStart with 2952790016 in Hle.
specialize(Room ltac:(lia));change(w2n(n2w 128:word 64))with 128 in Room.
set(q0:=Yab hp(n2w 128))in Room,Lim,Glob.
set(s12:=set_var(strlit "buf")_ _)in P12,R12.
 
destruct(tdecl _ _ _ _ _ _ _ _ _ P12 R12)as[(-> &_)|(vp&Evp&P13&R13)];[notsite Here|].
destruct(YIb _ _ _ _ Evp)as(aa&bb&La&Lb& ->).
cbn[eval]in La;unfold s12 in La;rewrite YsI in La;injection La as<-;cbn[eval]in Lb;injection Lb as<-.
set(s13:=set_var(strlit "p")_ _)in P13,R13.
assert(C13:code s13=Yi)by exact(Yc2 _ _ _ _ Ce P13).
 
destruct(tdec _ _ _ _ _ _ _ _ _ _ P13 R13)as[(-> &_)|(b14&ls14&rt14&v14&z14&En14&E14&Sh14&P14&R14)];[notsite Here|].
pose proof En14 as(vs14&Av14&_&_).
pose proof Av14 as Av14o;cbn[extra.OPT_MMAP]in Av14.
assert(Lp13:eval s13(Var Local(strlit "p"))=Some(ValWord(hp+n2w 10)%w))by(unfold s13;cbn[eval];apply YnF).
rewrite Lp13 in Av14;destruct(eval s13 _)as[lv|]in Av14;[|discriminate Av14];injection Av14 as<-.
assert(Fput:FLOOKUP Yi(strlit "rlp_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(Yh guestFn_rlp_put_u256,One)))by(vm_compute;reflexivity).
destruct(YpX s13 _ _ b14 ls14 rt14 _ _ _ _ C13 Fput En14 Av14o)as(-> & ->).
assert(Lw10:w2n(hp+n2w 10)%w=w2n hp+10)by(rewrite wadd;[reflexivity|change(dimword 64)with 18446744073709551616;change(w2n(n2w 10:word 64))with 10;lia]).
lazymatch type of E14 with evaluate(_,?st)=_=>
destruct(YfWl st z14(hp+n2w 10)%w q0 v14 C13
ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(rewrite Lw10;change(dimword 64)with 18446744073709551616;lia)
ltac:(change(FLOOKUP(globals z12)(strlit "heap_ptr")=Some(ValWord q0));rewrite Glob,FLOOKUP_UPDATE;reflexivity)
ltac:(change(w2n Yz)with 2952790016;lia)E14)as(wv& -> &Lwv)end.
set(s14:=set_var(strlit "w")_ _)in P14,R14.
 
destruct(tseq _ _ _ _ _ _ _ P14 R14)as[(-> &_)|[Rl|(w15&E15&P15&R15)]];[notsite Here| |].
{ apply YMr in Rl;[subst q;notsite Here|intros rr ww LL;inversion LL]. }
destruct(YHx _ _ _ _ E15)as(vq&Evq& ->).
destruct(YIb _ _ _ _ Evq)as(pa&wa&Lpa&Lwa& ->).
assert(Lp14:eval s14(Var Local(strlit "p"))=Some(ValWord(hp+n2w 10)%w))by(unfold s14;cbn[eval];rewrite YlY by discriminate;exact Lp13).
rewrite Lp14 in Lpa;injection Lpa as<-.
cbn[eval]in Lwa;unfold s14 in Lwa;rewrite YsI in Lwa;injection Lwa as<-.
 
destruct(tseq _ _ _ _ _ _ _ P15 R15)as[(-> &_)|[Rl|(w16&_&_&Rr)]];[notsite Here| |].
2:{ pose proof(YfB _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact(False_ind _ I). }
apply YGK in Rl;destruct Rl as(-> & ->).
cbn[YN]in Here;destruct Here as[_<-].
assert(Lw:w2n(hp+n2w 10+wv)%w=w2n hp+10+w2n wv)by(rewrite wadd,Lw10;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
split.
- intros _ d src n Av;destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ed&_&Enn).
cbn[eval]in Ed;rewrite YnF in Ed;injection Ed as<-.
cbn[eval]in Enn;injection Enn as<-.
rewrite Lw;change scratchStart with 2952790016;change(w2n(n2w 20:word 64))with 20;lia.
- exists hp,(hp+n2w 10+wv)%w,(w2n wv).
split.
+unfold Ya;rewrite Ys4 by discriminate;unfold s14;rewrite YlY by discriminate.
unfold s13;rewrite Ys4 by discriminate;unfold s12;apply YsI.
+split;[unfold Ya;apply YnF|]. change scratchStart with 2952790016;repeat split;lia.
Qed.
Theorem YfWr {F}(e u:state 64 F)q args:code e=Yi ->
(forall y sh a tl(x:state 64 F),lreach(Yh guestFn_recover_authority)e(DecCall y sh(strlit "alloc")a tl)x ->
exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach(Yh guestFn_recover_authority)e q u ->YN q(strlit "rlp_encode_bytes")args ->rlp_only u(strlit "rlp_encode_bytes")args.
Proof.
intros C A L H;exact(proj1(YfWq e u q args C A L H)).
Qed.
Definition YJ8:=Yh guestFn_recover_authority.
Lemma YfWs:bodyof(strlit "recover_authority")=YJ8.
Proof. vm_compute;reflexivity. Qed.
 
Theorem YfWt {F}(e:state 64 F)q s f args:code e=Yi ->
(forall y sh a tl(u:state 64 F),lreach YJ8 e(DecCall y sh(strlit "alloc")a tl)u ->
exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach YJ8 e q s ->YN q f args ->YfW6 s f args/\f5_req s f args/\YfWo s f args.
Proof.
intros Ce HA R Here.
assert(Ph:PH prelPE s f args).
{ rewrite<-YfWs in HA,R.
apply(YfWm e retsP prelPE[] []_ q s f args ra_ok Ce);[intros x c p[]|intros x sh G;discriminate G|exact HA|exact(retsP_sound(F:=F))|exact R|exact Here]. }
destruct prelP_eq as(_&_&_&_&_&_&Pz&Pc&Pk&Pb&Pp).
split;[exact(YfWp _ _ _ _ Pz Pc Ph)|split;[|exact(ph_put _ _ _ _ Pp Ph)]].
destruct(ph_kb _ _ _ _ Pk Pb Ph)as(K&B);split;[exact K|split;[exact B|]].
intros ->;exact(YfWr e s q args Ce HA R Here eq_refl).
Qed.
End QC0.

Module QbE5.
Import QC0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Import QlW QsE Q6I.
 




 



Lemma YfWu {F}(s:state 64 F)args b ls rt:code s=Yi ->entry_call s(strlit "set_retdata")args b ls rt ->
exists p n,extra.OPT_MMAP(eval s)args=Some[ValWord p;ValWord n] /\b=Yh guestFn_set_retdata/\
FLOOKUP ls(strlit "n")=Some(ValWord n).
Proof. apply QarG.Ye4a. Qed.
 
End QbE5.

Module QbE6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbE5 QJ QG QdZ QaT Qa2 Qao Q6I QQ Qa1 QU QT QN Qab Qaa Qak QsE QlI QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma selected_lexical_site {F} root(start s:state 64 F)q select:
lreach root start q s ->select q=true ->List.In q(collect_sites select root).
Proof.
intros At Mark.
assert(Found:forall p,List.In p(collect_sites select q) ->List.In p(collect_sites select root)).
{ clear Mark;induction At as[|a x b y Prefix IH Edge];[auto|].
intros p InSite;apply IH;destruct Edge;try exact InSite;cbn[collect_sites];try solve[apply in_or_app;right;assumption].
all:try solve[apply in_or_app;right;apply in_or_app;auto].
all:destruct(negb _)in InSite;apply in_or_app;right;apply in_or_app;auto. }
apply Found;destruct q;cbn[collect_sites];apply in_or_app;left;rewrite Mark;left;reflexivity.
Qed.
End QbE6.

Module QbE7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbE6 QJ Qao Qa2 QaT Qax QT QN Q6I Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YfWv {F} root(start caller:state 64 F)q:
reached root start q caller ->
lreach root start q caller \/exists p s f args b ls rt,
lreach root start p s/\YN p f args/\entry_call s f args b ls rt/\
reached b(set_locals ls(dec_clock s))q caller.
Proof.
intros R;induction R as[|a x b y Prefix IH Edge];[left;apply lr0|].
destruct IH as[Here|(p&s&f&args&body&ls&rt&At&Here&Call&Rest)].
- destruct(YdOJ _ _ _ _ Edge)as[Lex|(f&args&ls&rt&Call&Enter& ->)].
+left;exact(lrs _ _ _ _ _ _ Here Lex).
+right;exists a,x,f,args,b,ls,rt;split;[exact Here|split;[exact Call|split;[exact Enter|apply reached_root]]].
- right;exists p,s,f,args,body,ls,rt;split;[exact At|split;[exact Here|split;[exact Call|]]].
exact(reached_child _ _ _ _ _ _ Rest Edge).
Qed.
End QbE7.

Module QbE8.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbl Qbx Qao QbX QT.
Import alignment.
Import Q0D Qaa Qam.
Import finite_map.

Import Qtm Q8M Qt1 Qo1.
Open Scope N_scope.
Definition YfWw(args:list(exp 64)):=
match nth_error args 2 with
|Some(Const n)=>bool_decide(n=n2w 0 \/n=n2w 23)
|_=>false end.
Definition YfWx(p:prog 64):=match p with
|Call _ f args|DecCall _ _ f args _=>bool_decide(f=strlit "set_code")&&negb(YfWw args)
|_=>false end.
Example delegation_code_lengths:
forallb(YaG YfWx Y5D)(functions guestAst)=true/\
excludes_site YfWx Y5D Ycs=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma YfWy {F}(en s:state 64 F)p args:
code en=Yi ->reached Ycs en p s ->YN p(strlit "set_code")args ->
exists n,nth_error args 2=Some(Const n) /\ (n=n2w 0 \/n=n2w 23).
Proof.
intros C At Here;pose proof(YaT YfWx Y5D(proj1 delegation_code_lengths)
_ _ _ _ C(proj2 delegation_code_lengths)At)as Good.
assert(H:YfWw args=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
change(negb(YfWw args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold YfWw in H;destruct(nth_error args 2)as[e|];[|discriminate].
destruct e;try solve[change(false=true)in H;discriminate H].
eexists;split;[reflexivity|now apply bool_decide_spec in H].
Qed.

Import QbE0 QFU QU.
Import alist.
Import extra.
Example set_code_declaration:FLOOKUP Yi(strlit "set_code")=Some(
[(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_set_code,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Theorem YfWz {F}(en s:state 64 F)p args b ls rt:
code en=Yi ->reached Ycs en p s ->YN p(strlit "set_code")args ->
QJ.entry_call s(strlit "set_code")args b ls rt ->
b=Yh guestFn_set_code/\exists src n,
Ya(set_locals ls(dec_clock s))(strlit "code")src/\
Ya(set_locals ls(dec_clock s))(strlit "code_len")n/\(n=n2w 0 \/n=n2w 23).
Proof.
intros C At Here Enter;destruct(YfWy en s p args C At Here)as(n&Nth&Small).
pose proof Enter as(vs&Av&_).
destruct(QbE0.entry3 s _ _ _ _ _ args vs b ls rt(YP _ _ C _ _ At)
set_code_declaration Av Enter)as(wa&src&nw& -> & -> & ->).
destruct(mmap_nth s _ _ _ _ Av Nth)as(v&E&V);cbn[eval]in E;injection E as<-;injection V as<-.
split;[reflexivity|exists src,nw;unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto].
Qed.
End QbE8.

Module Q97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QtT QN QT QJ Qaf QG Qaa QbE Qax QaT QuX QiY QfM Qim Qbl Qae QQ Qao Qam QU Qaw Qah QbN Qcv QaEp Qjp Qau Qaj QbE0 QbX Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YfX0:list(exp 64):=[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")].
Definition YfX1:=Call(Some(None,None))(strlit "keccak256")YfX0.
Definition YfX2(p:prog 64):=match p with
|Call(Some(None,None))f[Var Local k;Const n;Var Local dest]=>bool_decide(f=strlit "keccak256")&&bool_decide(k=strlit "addr")&&bool_decide(n=n2w 20)&&bool_decide(dest=strlit "h")
|_=>false end.
Definition hash_tail:=match Yh guestFn_ws_account_leaf with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ q))=>q|_=>Skip end.
Definition YfX3:=Seq YfX1 hash_tail.
Definition YfX4:=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]YfX3.
Definition YfX5(p:prog 64):=match p with Seq c _=>YfX2 c|_=>false end.
Definition YfX6(p:prog 64):=match p with DecCall _ _ _ _ q=>YfX5 q|_=>false end.
Example hash_parents:YpH YfX2 YfX3/\YpH YfX5 YfX4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example hash_alloc_writer_excludes:forallb(YaG YfX6 writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example hash_alloc_init_excludes:forallb(YaG YfX6 Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque hash_tail.
Lemma YfX7 {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start YfX1 s ->exists dst,Ya s(strlit "h")dst/\w2n dst+32<=scratchStart.
Proof.
intros M Base At;pose proof(proj1 M)as C.
destruct(Yki _ _ _ _ _(proj1 hash_parents)C At eq_refl)as(mid&Visit&Edge).
change(child_run(Seq YfX1 hash_tail)mid YfX1 s)in Edge;inversion Edge;subst.
destruct(Yki _ _ _ _ _(proj2 hash_parents)C Visit eq_refl)as(en&Alloc&Step).
pose proof(YBN YfX6 hash_alloc_writer_excludes hash_alloc_init_excludes
eq_refl eq_refl eq_refl start en YfX4 M Base eq_refl Alloc)as(hp&Pointer&Lo&Hi&Align).
unfold YfX4 in Step;inversion Step;subst;
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite(YP _ _ C _ _ Alloc),Yew in L;destruct(_&&_)%bool in L;try discriminate L.
injection L as BodyEq LocEq ShEq;subst.
match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(YdT st z(n2w 32)v(YP _ _ C _ _ Alloc)eq_refl H)as(dst&Old&Space&End& -> &_)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord dst))in Old;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
specialize(Space Hi);change(w2n(n2w 32:word 64))with 32 in Space;change(w2n Yz)with scratchStart in End;lia.
Qed.

Local Definition Ydvt key size:=
forallb(YaG(Ybnl key size)(fun _=>true))(functions guestAst)=true/\
(forallb(YaG(Ybnj key size)writer_family)(functions guestAst)=true/\
forallb(YaG(Ybnj key size)Yje)(functions guestAst)=true) /\
forallb(entry_ok key writer_family)(functions guestAst)=true.
Local Example sponge_buffers:Ydvt(strlit "keccak_st")200/\ Ydvt(strlit "keccak_pad")136.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example sponge_keys_zero:declared_literal(strlit "keccak_st")(n2w 0)false guestAst=true/\
declared_literal(strlit "keccak_pad")(n2w 0)false guestAst=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque guestAst.

Theorem YfX8 input ctxt s0 k s b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfX1 s ->
QJ.entry_call s(strlit "keccak256")YfX0 b ls rt ->scratchStart<=w2n addr ->
YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Enter High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yae _ _ _ D)as Base.
destruct(YfX7 start s M Base At)as(out&H&Fit).
assert(Range:forall key size,size<=scratchStart ->declared_literal key(n2w 0)false guestAst=true ->Ydvt key size ->Ybnn key size(globals s)).
{ intros key size Small Zero(Only&Observer&Callees).
exact(Ybnp key size Small Only Observer Callees start M Base
(Ybnq key size Small Zero _ _ D)YfX1 s At). }
destruct(Range(strlit "keccak_st")200 ltac:(change(200<=2952790016);lia) (proj1 sponge_keys_zero) (proj1 sponge_buffers))as(st&S&St).
destruct(Range(strlit "keccak_pad")136 ltac:(change(136<=2952790016);lia) (proj2 sponge_keys_zero) (proj2 sponge_buffers))as(pad&P&Pd).
pose proof Enter as(vs&Args&Lookup&Tick).
unfold Ya in H;cbn[YfX0 extra.OPT_MMAP eval]in Args;rewrite H in Args.
destruct(FLOOKUP(locals s)(strlit "addr"))as[v|]eqn:Arg in Args;[injection Args as<-|discriminate].
exact(YfWM s YfX0 b ls rt addr st pad(YP _ _(proj1 M)_ _ At)Enter S P St Pd
[v;ValWord(n2w 20);ValWord out] (n2w 20)out ltac:(cbn[YfX0 extra.OPT_MMAP eval];now rewrite Arg,H)eq_refl eq_refl ltac:(vm_compute;reflexivity)Fit High).
Qed.
End Q97.

Module QbE9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU QZ QaN QaWQ QQ Qaw Qab Qe5 Qac Qaf QJ Qbo Qaa Qad Qbp Qam Qaip Qay QbX Qae.

Import QN.

Open Scope N_scope.

Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))
(strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example Y7E:
nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.

Local Example nonce_callee_bindings:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\
FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:
Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->
globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YAX _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with
|Some m=>((None:option(result 64)),set_memory m s)
|None=>(Some panSem.Error,s)
end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Below].
apply(YB3 a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.

Import Qa3 QbJ QaP.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)nonce_copy)
[strlit "bal_accounts";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfX9 {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):
mapped s ->R s ->
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall u v,Yl v=Yl u ->Post u ->Post v) ->
(forall en last v,reached nonce_body s getter en ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,Yo pre hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite Y7E in Run.
destruct(YQ1 _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-Y7E;apply reached_root)Run)
as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(QbJ.Yd1 _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl
(Read _ _ _ ReadAt Arg(Same s(set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp&Heap&Align&Cap).
destruct(YaD nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)
as(copied&Copy&Suffix).
destruct(Ydcx before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)
Heap Align Cap Copy)as(Ptr&Fit&Frame).
destruct(YaD nonce_store nonce_finish copied finish ret eq_refl Suffix)
as(updated&Store&Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaD nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)
as(saved&CommitRun&End).
apply Ypb in End;subst finish.
destruct(Yc1 updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)
as(pc&ls' &rt' &v&last&Entry&Body&Exit&Bind).
pose proof Entry as(vs' &Args' &Lookup' &Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yai updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->
Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybk _ nonce_store eq_refl _ _ _ Store Logic.I),
(Ybk(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybk _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names&Stable).
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_).
assert(Updated:table_heap_frame before updated hp(Yab hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold Yo;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(YbG key _(Ybx key 5)nonce_copy(Check key In)
before copied None(YP _ _(proj1 Map)_ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(Yl saved=Yl last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg
(Same updated(set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys))Body).
Qed.

Theorem YfXA {F}(s t:state 64 F)ret(R:state 64 F->Prop):
mapped s ->R s ->
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall en last v,reached nonce_body s getter en ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,Yo pre hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->
(forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->
FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) ->R updated) ->
(forall en last v,reached nonce_body s commit en ->
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M Init Same;exact(YfX9 s t ret R R M Init Same Same).
Qed.

Theorem YfXB {F}(s t:state 64 F)ret(R:state 64 F->Prop):
mapped s ->R s ->
(forall u v,Yl v=Yl u ->R u ->R v) ->
(forall en last v,reached nonce_body s getter en ->R en ->
evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) ->
(forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->
exists hp,Yo pre hp/\aligned 3 hp/\w2n hp<=w2n Yz) ->
(forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->
R pre ->table_heap_frame pre updated hp next ->R updated) ->
(forall en last v,reached nonce_body s commit en ->R en ->
evaluate(commit,en)=(Some(panSem.Return v),last) ->R last) ->
evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros M R0 Same Read Position Transfer Edit.
exact(YfXA s t ret R M R0 Same(fun en last v At _=>Read en last v At)Position
(fun pre updated hp next At Live Frame _=>Transfer pre updated hp next At Live Frame) (fun en last v At _=>Edit en last v At)).
Qed.
End QbE9.

Module QbEA.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgv QaB QbJ Qad QNf Qcv Qae Qdy QU QT QN QJ Qao Qaf Qa0M QaZ QaD QaK QG Qaw.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import QbE1 QZ QNs QbX QbI Qva Qaj Qam QcR.
Local Opaque guestAst Yi.

Lemma YfXC {F}(en:state 64 F)n a:
code en=Yi ->Ygd en ->scratchStart<=w2n a ->
fresh_room en(strlit "alloc")[Const n](w2n n)a.
Proof.
intros C(hp&H&_&Hi&_)Above b ls rt val t(vs&Args&Look&_)Run.
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-;rewrite C in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Look)as(w&E&Arg& ->).
injection E as<-.
destruct(YdT(set_locals ls(dec_clock en))t n val C Arg Run)
as(p&P&Room&Limit& -> &_).
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord p))in P;rewrite H in P;injection P as<-.
specialize(Room Hi);change(w2n(Yab hp n)<=scratchStart)in Limit.
exists hp;split;[reflexivity|split;[pose proof(w2n_lt a);lia|right;lia]].
Qed.

Theorem YfXD input ctxt s0 k p s f args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start p s ->YN p f args ->QJ.entry_call s f args b ls rt ->
YfWZ(strlit "alloc")f=true ->scratchStart<=w2n addr ->
YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter Shape High.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ At)as Cs.
apply(YfWd s(strlit "alloc")f args b ls rt addr Cs eq_refl Shape Enter).
- apply(YqJ _ _ _ _ _ At);exact(YZg input ctxt s0 k D _(or_introl eq_refl)).
- intros n;apply(YfXC(set_locals ls(dec_clock s))n addr Cs);[|exact High].
destruct(YfWa _ _ Shape)as(ps&body&sh&Fn&Match).
destruct(YfWb _ _ _ Match)as(key&size&tail&Form&_).
pose proof Enter as(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn Look)as ->.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
rewrite Form in Inside;exact(Ydco input ctxt s0 k key One[Const size]tail _ D Inside).
Qed.
Example copied_account_checked:YfWZ(strlit "alloc")(strlit "acct_copy")=true.
Proof. vm_compute;reflexivity. Qed.
End QbEA.

Module QbEB.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgv QaB QbJ Qad QNf Qcv Qae Qdy QU QT QN QJ Qao Qaf Qa0M QaZ QaD QaK QG Qaw.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import QbE1 QZ QNs QbX QbI Qva Qaj Qam QcR.
Local Opaque guestAst Yi.


Import lemmas.
Import QbE9 Qaio QbEA QbE7 QaCv Qaa Qa2 Qci QjV Qjh QtB QzP.

Definition YfXE {F}(en:state 64 F)addr:=forall site s f args b ls rt,
lreach(Yh guestFn_increment_nonce)en site s ->YN site f args ->
(f=strlit "get_account" \/f=strlit "modify_state_commit") ->QJ.entry_call s f args b ls rt ->
YeW b(set_locals ls(dec_clock s))addr.

Lemma YfXF input ctxt s0 k en u de dv dst v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_increment_nonce)en ->
lreach(Yh guestFn_increment_nonce)en(Store de dv)u ->
scratchStart<=w2n addr ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
misses_words addr dst(flatten v).
Proof.
intros D start Origin Path High Dest Value.
change(lreach(DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail)en(Store de dv)u)in Path.
apply YgU in Path;destruct Path as[[Eq _]|(b&ls&rt&val&z&Entry&Run&Sh&Got&L)];[discriminate Eq|].
set(x:=set_var(strlit "a")val(set_locals(locals en)z))in*.
assert(To:reached QG.entry_call start(Y89(strlit "a"))x).
{ eapply reached_child;[|apply seq_left_run].
exact(reached_child _ _ _ _ _ _ Origin(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Run Sh Got)). }
unfold nonce_copy_tail in L;apply YeD in L;destruct L as[[Eq _]|[L|(after&Copy&L)]];[discriminate Eq|sfree L|].
apply YeD in L;destruct L as[[Eq _]|[L|(last&_&L)]];[discriminate Eq| |sfree L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ydcv input ctxt s0 k(strlit "a")x after addr D To
(YP _ _ C _ _ To)High Copy)as(hp&Ptr&Bound&_).
change(eval after(Op asm.Add[Var Local(strlit "a");Const(n2w 0)])=Some(ValWord dst))in Dest.
cbn[eval extra.OPT_MMAP]in Dest;rewrite Ptr in Dest;cbn in Dest;rewrite !(proj1 WORD_ADD_0)in Dest;injection Dest as<-.
apply flatten_one;[exact(op_val _ _ _ _ Value)|intro E;subst addr;lia].
Qed.

Theorem YfXG input ctxt s0 k en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_increment_nonce)en ->
scratchStart<=w2n addr ->YfXE en addr ->
YeW(Yh guestFn_increment_nonce)en addr.
Proof.
intros D start Origin High Sites;apply YbeC;intros q u Visit.
destruct(YfWv _ _ _ _ Visit)as[L|(site&s&f&args&b&ls&rt&At&Here&Entry&R)].
- destruct q;try exact Logic.I.
+intros dst v;exact(YfXF input ctxt s0 k en u _ _ dst v addr D Origin L High).
+assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(Yh guestFn_increment_nonce))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof(YJU _ _ _ _(lreach_sub _ _ _ _ At)Here)as Class.
change(List.In f[strlit "get_account";strlit "acct_copy";strlit "modify_state_commit"])in Class.
assert(S:YeW b(set_locals ls(dec_clock s))addr).
{ destruct Class as[<-|[<-|[<-|[]]]].
- exact(Sites _ _ _ _ _ _ _ At Here(or_introl eq_refl)Entry).
- exact(YfXD input ctxt s0 k site s _ args b ls rt addr D
(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ At))Here Entry copied_account_checked High).
- exact(Sites _ _ _ _ _ _ _ At Here(or_intror eq_refl)Entry). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v R)|exact(fun dst=>proj2 S _ _ _ dst R)].
Qed.
End QbEB.

Module QXB.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf QaP Qax Qbl Qbx Qao QbX QT.
Import alignment.
Import Q0D Qaa Qam.
Import finite_map.
Section CallTree.
Variable boundary:funname->bool.
Variable at_site:prog 64->funname->bool.
Fixpoint checked_writer_sites(n:nat)(site:prog 64)(f:funname):bool:=
if boundary f then at_site site f else match n with
|O=>false
|S k=>match FLOOKUP Yi f with
|Some(_,(body,_))=>site_writer_check(fun _ _=>false)(fun _ _=>false)(checked_writer_sites k)body
|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(addr:word 64).
Hypothesis Code:code start=Yi.
Hypothesis Store:forall site s f args b ls rt,reached root start site s ->YN site f args ->
boundary f=true ->at_site site f=true ->QJ.entry_call s f args b ls rt ->YeW b(set_locals ls(dec_clock s))addr.
Local Opaque Yi guestAst.
Theorem YfXH n:forall site s f args b ls rt,reached root start site s ->YN site f args ->
checked_writer_sites n site f=true ->QJ.entry_call s f args b ls rt ->YeW b(set_locals ls(dec_clock s))addr.
Proof.
induction n as[|n IH];intros site s f args b ls rt At Here Check Enter;cbn[checked_writer_sites]in Check;
destruct(boundary f)eqn:Bound.
- exact(Store _ _ _ _ _ _ _ At Here Bound Check Enter).
- discriminate Check.
- exact(Store _ _ _ _ _ _ _ At Here Bound Check Enter).
-
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D in Check;[|discriminate].
pose proof(YP _ _ Code _ _ At)as Cs.
pose proof Enter as(vs&A&Lookup&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cs D Lookup)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter. }
apply(YbRD(fun _ _=>false)(fun _ _=>false)(checked_writer_sites n)body _ addr Check).
+intros p u g xs q loc shape Visit Call Good Entry;exact(IH p u g xs q loc shape(Yn _ _ _ _ _ _ Inside Visit)Call Good Entry).
+intros a e st dst v Visit Bad;discriminate Bad.
+intros a e st dst Visit Bad;discriminate Bad.
Qed.
End CallTree.
End QXB.

Module QZb.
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
Import QaEr Qt1 QJJ Qqv Qtm QCk QXB Q97 Qu9.
Definition hash_site(p:prog 64)(f:funname):=if bool_decide(f=strlit "keccak256")then YfX2 p else true.
Definition YfXI p f:=if bool_decide(f=strlit "memcpy")then copy_mark p else
checked_writer_sites Ybox hash_site 12 p f.
Example scoped_delegation_checked:site_writer_check(fun _ _=>false)Ybot YfXI Ycs=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfXJ input ctxt s0 k en ev addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
scratchStart<=w2n addr ->(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->
(forall site s f args b ls rt,reached Ycs en site s ->YN site f args ->
Ybow f=true ->f<>strlit "keccak256" ->QJ.entry_call s f args b ls rt ->YeW b(set_locals ls(dec_clock s))addr) ->
YeW Ycs en addr.
Proof.
intros D start Root Ev Floor Away Data.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
apply(YbRD(fun _ _=>false)Ybot YfXI Ycs en addr scoped_delegation_checked).
- intros site s f args b ls rt At Here Good Enter;unfold YfXI in Good;destruct(bool_decide(f=strlit "memcpy"))eqn:Eq.
+apply bool_decide_spec in Eq;subst f;exact(Ybov start s site args b ls rt addr M Base Floor(Yn _ _ _ _ _ _ Root At)Good Here Enter).
+refine(YfXH Ybox hash_site Ycs en addr C _ 12 site s f args b ls rt At Here Good Enter).
intros p u g xs q loc sh Visit Call Class Matched Entry.
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
unfold hash_site in Matched;destruct(bool_decide(g=strlit "keccak256"))eqn:Hash.
{ apply bool_decide_spec in Hash;subst g.
pose proof(Y7D _ YfX1 hash_tail start u p(proj1 hash_parents)eq_refl(proj1 M)All Matched)as ->.
destruct Call as[_ EqArgs];subst xs;exact(YfX8 input ctxt s0 k u q loc sh addr D All Entry Floor). }
assert(NotHash:g<>strlit "keccak256")by(intro Yes;subst g;discriminate Hash).
unfold Ybox in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[[Fee|Acct]|Sk]|Other].
*pose proof(proj2(Yak _ _(proj1 active_writer_table)_ en _ _ C delegation_keeps_active Visit))as G.
exact(YQ5 u g xs q loc sh ev addr(YP _ _ C _ _ Visit) (eq_trans G Ev)Away Fee Entry).
*apply bool_decide_spec in Acct;subst g.
assert(G:YhL start(strlit "empty_trie_root")).
{ change(YhL s0(strlit "empty_trie_root"));eapply(Y08 _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(Ybo7 start u p xs q loc sh addr M Base G All Call Entry Floor).
*apply bool_decide_spec in Sk;subst g.
destruct(Ybnv start M Base(Ybnw _ _ D)p u All)as(buf&Buf&End).
destruct Entry as(vs&A&L&Tick);pose proof(YP _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(Ybny(set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).
*exact(Data _ _ _ _ _ _ _ Visit Call Other NotHash Entry).
- intros a e st dst v Visit Bad;discriminate Bad.
- intros a e st dst Visit Mark Dest;exact(Ybou start st a e dst addr M Base Floor
(Yn _ _ _ _ _ _ Root Visit)Mark Dest).
Qed.

Import QWM QXp QNJ QNs QcR.

Lemma YfXK {F} root(start:state 64 F)body en addr:
reached root start body en ->YeW root start addr ->YeW body en addr.
Proof.
intros Path(Words&Bytes);split.
- intros a e u dst v At;exact(Words a e u dst v(Yn _ _ _ _ _ _ Path At)).
- intros a e u dst At;exact(Bytes a e u dst(Yn _ _ _ _ _ _ Path At)).
Qed.
End QZb.

Module QbEC.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgv QaB QbJ Qad QNf Qcv Qae Qdy QU QT QN QJ Qao Qaf Qa0M QaZ QaD QaK QG Qaw.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import QbE1 QZ QNs QbX QbI Qva Qaj Qam QcR.
Local Opaque guestAst Yi.


Import lemmas.
Import QbE9 Qaio QbEA QbE7 QaCv Qaa Qa2 Qci QjV Qjh QtB QzP.

Import QbEB QXB QZb Q97 Qu9 QNJ Qby QwF Qy9 Qab QbU Qau QJJ Qtm QQ.
Definition YfXL f:=Ydr(map strlit["htab_set";"jset";"jdel"])f.
Definition nonce_cut f:=YfXL f||Ydr(map strlit["acct_new";"sk_make";"key_to_nibbles";"decode_account_from_leaf";"keccak256"])f.
Example nonce_subtrees_checked:forall site,
checked_writer_sites nonce_cut hash_site 14 site(strlit "get_account")=true/\
checked_writer_sites nonce_cut hash_site 14 site(strlit "modify_state_commit")=true.
Proof. intro site;vm_compute;split;reflexivity. Qed.

Definition YfXM {F}(en:state 64 F)addr:=forall site s f args b ls rt,
reached(Yh guestFn_increment_nonce)en site s ->YN site f args ->
YfXL f=true ->QJ.entry_call s f args b ls rt ->
YeW b(set_locals ls(dec_clock s))addr.

Theorem YfXN input ctxt s0 k entry root en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs entry ->reached Ycs entry root en ->
scratchStart<=w2n addr ->(forall site s f args b ls rt,reached root en site s ->YN site f args ->YfXL f=true ->
QJ.entry_call s f args b ls rt ->YeW b(set_locals ls(dec_clock s))addr) ->
(forall site s args b ls rt,reached root en site s ->
YN site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
YeW b(set_locals ls(dec_clock s))addr) ->forall site s f args b ls rt,lreach root en site s ->YN site f args ->
(f=strlit "get_account" \/f=strlit "modify_state_commit") ->QJ.entry_call s f args b ls rt ->
YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Root Within High Sites Decoder site s f args b ls rt At Here Class Enter.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yn _ _ _ _ _ _ Root Within)as Origin;pose proof(YP _ _(proj1 M)_ _ Origin)as C.
refine(YfXH nonce_cut hash_site root en addr C _ 14 site s f args b ls rt
(Yac _ _ _ _ At)Here _ Enter).
2:{ destruct Class as[->| ->];apply nonce_subtrees_checked. }
intros p u g xs body loc sh Visit Call Cut Matched Entry.
pose proof(Yn _ _ _ _ _ _ Origin Visit)as All.
unfold nonce_cut in Cut;apply orb_true_iff in Cut as[Journal|Other];[exact(Sites _ _ _ _ _ _ _ Visit Call Journal Entry)|].
unfold Ydr in Other;apply existsb_exists in Other as(h&In&Eq);apply bool_decide_spec in Eq;subst h.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- assert(G:YhL start(strlit "empty_trie_root"))by exact(YZg input ctxt s0 k D _(or_introl eq_refl)).
exact(Ybo7 start u p xs body loc sh addr M(Yae _ _ _ D)G All Call Entry High).
- destruct(Ybnv start M(Yae _ _ _ D) (Ybnw _ _ D)p u All)as(buf&Buf&End).
destruct Entry as(vs&A&L&Tick);pose proof(YP _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(Ybny(set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).
- exact(Ybp9 input ctxt s0 k entry p u xs body loc sh addr D Root(Yn _ _ _ _ _ _ Within Visit)Call Entry High).
- exact(Decoder _ _ _ _ _ _ Visit Call Entry).
- change(YfX2 p=true)in Matched.
pose proof(Y7D _ YfX1 hash_tail start u p(proj1 hash_parents)eq_refl(proj1 M)All Matched)as ->.
destruct Call as[_ EqArgs];subst xs;exact(YfX8 input ctxt s0 k u body loc sh addr D All Entry High).
Qed.

Theorem YfXO input ctxt s0 k entry en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs entry ->reached Ycs entry(Yh guestFn_increment_nonce)en ->
scratchStart<=w2n addr ->YfXM en addr ->
(forall site s args b ls rt,reached(Yh guestFn_increment_nonce)en site s ->
YN site(strlit "decode_account_from_leaf")args ->QJ.entry_call s(strlit "decode_account_from_leaf")args b ls rt ->
YeW b(set_locals ls(dec_clock s))addr) ->YfXE en addr.
Proof. exact(YfXN input ctxt s0 k entry(Yh guestFn_increment_nonce)en addr). Qed.
End QbEC.

Module QbED.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QtT QN QT QJ Qaf QG Qaa QbE Qax QaT QuX QiY QfM Qim Qbl Qae QQ Qao Qam QU Qaw Qah QbN Qcv QaEp Qjp Qau Qaj QbE0 QbX Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QoL Qa2 QdZ QbE8 QNf Q97.
Import extra.
Local Opaque guestAst.


Import alist.
Import Qci QbDw Qwz QbX QbE0 Qad QaCv QbEC.
Lemma YfXP {F}(s:state 64 F)args b ls rt addr:code s=Yi ->
QJ.entry_call s(strlit "memcpy")args b ls rt ->YfW6 s(strlit "memcpy")args ->
scratchStart<=w2n addr ->YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter(_&Copy)High;pose proof Enter as(vs&Av&_).
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some(
[(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
destruct(QbE0.entry3 s _ _ _ _ _ args vs b ls rt C Fn Av Enter)as(dst&src&n& -> & -> & ->).
pose proof(Copy eq_refl dst src n Av)as Bound.
apply(YbeK _ dst(w2n n)addr).
- unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- rewrite n2w_w2n;unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- change scratchStart with 2952790016 in Bound;change(dimword 64)with 18446744073709551616;lia.
- lia.
Qed.

Theorem YfXQ input ctxt s0 k g en p s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
List.In g bulkF1 ->reached QG.entry_call start(bodyof g)en ->
lreach(bodyof g)en p s ->YN p(strlit "memcpy")args ->
QJ.entry_call s(strlit "memcpy")args b ls rt ->scratchStart<=w2n addr ->
YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros D start G Origin Lex Here Enter High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C0 _ _ Origin)as C.
apply(YfXP s args b ls rt addr(Yc2 _ _ _ _ C Lex)Enter);[|exact High].
refine(YfW7 g en p s _ args G C _ Lex Here).
intros y sh xs tl u Alloc.
destruct(Ydco input ctxt s0 k y sh xs tl u D
(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Alloc)))as(hp&Ptr&Lo&Hi&Al).
exists hp;auto.
Qed.
End QbED.

Module QbEE.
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
Import Parameters.
Import QdZ QbDw QY QT Qo0 QU QsE Qak QcH QaK QaG Qa1 Qgv QtA Qel Qaf Qao QJ QN Qa2 Qll QeX QgT.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition YfXR {F}(s:state 64 F)cap stride:=
Yw7 s cap stride/\Ya s(strlit "ncap")(n2w(2*cap)).

Local Lemma YfXS {F}(s:state 64 F)key width cap w:
Ya s key(n2w cap) ->eval s width=Some(ValWord(n2w w)) ->
eval s(YaaM key width)=Some(ValWord(n2w((cap+1)*w))).
Proof.
intros C W;unfold YaaM;cbn[eval extra.OPT_MMAP];rewrite C,W.
change(Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*n2w w)%w)=Some(ValWord(n2w((cap+1)*w)))).
rewrite(proj1 WORD_ADD_0),word_add_n2w,word_mul_n2w;reflexivity.
Qed.

Local Lemma YfXT {F}(s z:state 64 F)key ret cap stride:
key<>strlit "nodecap" ->key<>strlit "stride" ->key<>strlit "ncap" ->
YfXR s cap stride ->
YfXR(set_var key ret(set_locals(locals s)z))cap stride.
Proof.
intros Nok Sok New((C&S) &N);unfold YfXR,Yw7,Ya in*.
rewrite !YlY by congruence;exact(conj(conj C S)N).
Qed.

Local Lemma YfXU {F} root(en s caller:state 64 F)key off width tail q args cap stride step:
code en=Yi ->
key<>strlit "nodecap" ->key<>strlit "stride" ->key<>strlit "ncap" ->
(forall z:state 64 F,YfXR z cap stride ->eval z width=Some(ValWord(n2w step))) ->
(2*cap+1)*step<dimword 64 ->
(forall name sh a b z,lreach root en(DecCall name sh(strlit "alloc")a b)z ->
exists hp,FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
YfXR s cap stride ->
lreach root en(YaaN key off width tail)s ->
lreach(YaaN key off width tail)s q caller ->YN q(strlit "memcpy")args ->
YfW6 caller(strlit "memcpy")args \/
exists next,lreach root en tail next/\lreach tail next q caller/\YfXR next cap stride.
Proof.
intros Code Kc Ks Kn Width Fit Heap Bind Scope At Here.
pose proof(Heap _ _ _ _ _ Scope)as Ceiling.
pose proof(Yc2 _ _ _ _ Code Scope)as Cs.
unfold YaaN in Scope,At.
destruct(YdPF _ _ _ _ _ _ _ _ _ _ Scope At)
as[(-> &_)|(body&ls&rt&value&last&Enter&Run&Scope1&Route1)];[notsite Here|].
assert(AllocArg:extra.OPT_MMAP(eval s)[YaaM(strlit "ncap")width]=
Some[ValWord(n2w((2*cap+1)*step))]).
{ cbn[extra.OPT_MMAP];rewrite(YfXS _ _ _ _ _(proj2 Bind)(Width _ Bind));reflexivity. }
destruct(YdOI s last _ body ls rt(n2w((2*cap+1)*step))value Cs Enter AllocArg Ceiling Run)
as(dst& -> &Room).
rewrite w2n_n2w,N.mod_small in Room by exact Fit.
pose proof(YfXT s last key(ValWord dst)cap stride Kc Ks Kn Bind)as B1.
set(ready:=set_var key(ValWord dst)(set_locals(locals s)last))in Scope1,Route1,B1.
unfold copy_call in Scope1,Route1.
destruct(rl_seq _ _ _ _ _ _ _ Scope1 Route1)
as[(-> &_)|[Copy|(mid&Copy&Scope2&Route2)]];[notsite Here| |].
- left;apply YGK in Copy;destruct Copy as(-> & ->).
cbn[YN]in Here;destruct Here as[_ Operands];subst args.
assert(Dst:Ya ready key dst)by(unfold ready;exact(YsI _ _ _ _)).
split;[discriminate|].
intros _ out src size Values;cbn[extra.OPT_MMAP]in Values.
change(eval ready(Var Local key))with(FLOOKUP(locals ready)key)in Values.
rewrite Dst,(YfXS _ _ _ _ _(proj1(proj1 B1))(Width _ B1))in Values.
lazymatch type of Values with context[eval ready ?e]=>destruct(eval ready e)in Values end;
try discriminate Values.
injection Values as<- _<-.
rewrite w2n_n2w,N.mod_small by nia;nia.
- right;destruct(rl_seq _ _ _ _ _ _ _ Scope2 Route2)
as[(-> &_)|[Store|(next&Store&Scope3&Route3)]];[notsite Here| |].
{ pose proof(YfB _ _ _ _ _ _ Store Here)as Impossible;now cbn[write_field allcalls]in Impossible. }
exists next;split;[exact Scope3|split;[exact Route3|]].
pose proof(YhE _ _ _ _ Copy)as L1.
pose proof(proj1(Ybj _ _ _ _ Store))as L2.
unfold YfXR,Yw7,Ya in*;now rewrite L2,L1.
Qed.

Theorem YfXV {F}(en caller:state 64 F)q args cap stride:
code en=Yi ->Yw7 en cap stride ->Ya en(strlit "ncap")(n2w(2*cap)) ->
(forall w,w=stride \/w=32 \/w=8 ->(2*cap+1)*w<dimword 64) ->
(forall name sh a b s,lreach YPl en(DecCall name sh(strlit "alloc")a b)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach YPl en q caller ->YN q(strlit "memcpy")args ->
YfW6 caller(strlit "memcpy")args.
Proof.
intros Code Loc New Fits Heap At Here.
destruct(YfXU _ en en caller(strlit "keys")32(Var Local(strlit "stride"))_ q args cap stride stride
Code ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
(fun z B=>proj2(proj1 B))(Fits _(or_introl eq_refl))Heap(conj Loc New)(lr0 _ _)At Here)
as[Bulk|(second&Scope2&At2&B2)];[exact Bulk|].
destruct(YfXU _ en second caller(strlit "nodes")40(Const(n2w 32))_ q args cap stride 32
Code ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
(fun z B=>eq_refl)(Fits _(or_intror(or_introl eq_refl)))Heap B2 Scope2 At2 Here)
as[Bulk|(third&Scope3&At3&B3)];[exact Bulk|].
destruct(YfXU _ en third caller(strlit "order")48(Const(n2w 8))_ q args cap stride 8
Code ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)
(fun z B=>eq_refl)(Fits _(or_intror(or_intror eq_refl)))Heap B3 Scope3 At3 Here)
as[Bulk|(final&_&At4&_)];[exact Bulk|].
pose proof(YfB _ _ _ _ _ _ At4 Here)as Impossible;vm_compute in Impossible;contradiction.
Qed.

Local Lemma YfXW {F} p(s:state 64 F)q u last t:
lreach p s q u ->lreach q u last t ->lreach p s last t.
Proof. intros Start Tail;induction Tail;[exact Start|exact(lrs _ _ _ _ _ _ IHTail H)]. Qed.

Theorem YfXX {F}(en caller:state 64 F)q args tab cap stride:
code en=Yi ->Ya en(strlit "t")tab ->
Yj en tab 80=panSem.Word(n2w cap) ->Yj en tab 8=panSem.Word(n2w stride) ->
(forall w,w=stride \/w=32 \/w=8 ->(cap+1)*w<=scratchStart) ->
(forall name sh a b s,lreach(Yh guestFn_htab_grow)en(DecCall name sh(strlit "alloc")a b)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach(Yh guestFn_htab_grow)en q caller ->YN q(strlit "memcpy")args ->
YfW6 caller(strlit "memcpy")args.
Proof.
intros Code Table Capacity Stride Room Heap At Here.
pose proof(lr0(Yh guestFn_htab_grow)en)as Scope.
rewrite grow_shape in At,Scope.
destruct(rl_dec _ _ _ _ _ _ _ _ _ Scope At)as[(-> &_)|(v&ReadCap&Scope1&At1)];[notsite Here|].
pose proof(YsZ en(strlit "t")tab 80 _ v Table Capacity ReadCap)as ->.
set(s1:=set_var(strlit "nodecap")(ValWord(n2w cap))en)in Scope1,At1.
assert(C1:Ya s1(strlit "nodecap")(n2w cap)).
{ unfold s1,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(rl_dec _ _ _ _ _ _ _ _ _ Scope1 At1)as[(-> &_)|(v&Double&Scope2&At2)];[notsite Here|].
assert(EvalDouble:eval s1 YaaP=Some(ValWord(n2w(2*cap)))).
{ unfold YaaP;cbn[eval extra.OPT_MMAP];rewrite C1.
change(Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some(ValWord(n2w(2*cap)))).
now rewrite word_mul_n2w,N.mul_comm. }
rewrite EvalDouble in Double;injection Double as<-.
set(s2:=set_var(strlit "ncap")(ValWord(n2w(2*cap)))s1)in Scope2,At2.
assert(T2:Ya s2(strlit "t")tab).
{ unfold s2,s1,Ya;rewrite !Ygt by discriminate;exact Table. }
destruct(rl_dec _ _ _ _ _ _ _ _ _ Scope2 At2)as[(-> &_)|(v&ReadStride&Scope3&At3)];[notsite Here|].
pose proof(YsZ s2(strlit "t")tab 8 _ v T2 Stride ReadStride)as ->.
set(s3:=set_var(strlit "stride")(ValWord(n2w stride))s2)in Scope3,At3.
assert(Loc:Yw7 s3 cap stride/\Ya s3(strlit "ncap")(n2w(2*cap))).
{ unfold Yw7,s3,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Loc as(Local&New).
refine(YfXV s3 caller q args cap stride(Yc2 _ _ _ _ Code Scope3)
Local New _ _ At3 Here).
- intros w Kind;specialize(Room w Kind);change scratchStart with 2952790016 in Room.
change(dimword 64)with 18446744073709551616;nia.
- intros name sh a b s At4;apply(Heap name sh a b s).
exact(YfXW _ _ _ _ _ _ Scope3 At4).
Qed.
End QbEE.

Module QbEF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QtT QN QT QJ Qaf QG Qaa QbE Qax QaT QuX QiY QfM Qim Qbl Qae QQ Qao Qam QU Qaw Qah QbN Qcv QaEp Qjp Qau Qaj QbE0 QbX Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QoL Qa2 QdZ QbE8 QNf Q97.
Import extra.
Local Opaque guestAst.

Theorem YfXY input ctxt s0 k p s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start p s ->
QJ.entry_call s(strlit "keccak256")args b ls rt ->
forall vs nw out,extra.OPT_MMAP(eval s)args=Some vs ->nth_error vs 1=Some(ValWord nw) ->
nth_error vs 2=Some(ValWord out) ->w2n nw+136<dimword 64 ->w2n out+32<=scratchStart ->
scratchStart<=w2n addr ->YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Enter vs nw out Av N1 N2 LenFit Fit High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yae _ _ _ D)as Base.
assert(Range:forall key size,size<=scratchStart ->declared_literal key(n2w 0)false guestAst=true ->Q97.Ydvt key size ->Ybnn key size(globals s)).
{ intros key size Small Zero(Only&Observer&Callees).
exact(Ybnp key size Small Only Observer Callees start M Base
(Ybnq key size Small Zero _ _ D)p s At). }
destruct(Range(strlit "keccak_st")200 ltac:(change(200<=2952790016);lia) (proj1 Q97.sponge_keys_zero) (proj1 Q97.sponge_buffers))as(st&S&St).
destruct(Range(strlit "keccak_pad")136 ltac:(change(136<=2952790016);lia) (proj2 Q97.sponge_keys_zero) (proj2 Q97.sponge_buffers))as(pad&P&Pd).

exact(YfWM s args b ls rt addr st pad(YP _ _(proj1 M)_ _ At)
Enter S P St Pd vs nw out Av N1 N2 LenFit Fit High).
Qed.

Theorem YfXZ input ctxt s0 k en p s args b ls rt addr n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_set_code)en ->
Ya en(strlit "code_len")n ->(n=n2w 0 \/n=n2w 23) ->
lreach(Yh guestFn_set_code)en p s ->YN p(strlit "keccak256")args ->
QJ.entry_call s(strlit "keccak256")args b ls rt ->scratchStart<=w2n addr ->
YeW b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Origin Len Small Lex Here Enter High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=Yi)by exact(YP _ _ C0 _ _ Origin).
pose proof(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Lex))as At.
pose proof Enter as(vs&Av&_).
destruct(QbE0.entry3 s _ _ _ _ _ args vs b ls rt(Yc2 _ _ _ _ C Lex)
k_decls Av Enter)as(src&nw&out& -> &_&_).
refine(YfXY input ctxt s0 k p s args b ls rt addr D At Enter _ nw out Av eq_refl eq_refl _ _ High).
- pose proof(YdPW _ _ en s p args 1(Var Local(strlit "code_len"))_(ValWord nw)Lex Here eq_refl Av eq_refl)as E.
cbn[eval]in E;rewrite(YiH(strlit "code_len") (Yh guestFn_set_code)en p s eq_refl Lex),Len in E;injection E as<-.
destruct Small as[->| ->];vm_compute;reflexivity.
- refine(YdPP(strlit "keccak256")2(Yh guestFn_set_code)en C _ p s args eq_refl Lex Here _ out Av eq_refl).
intros y sh xs tl u Alloc.
destruct(Ydco input ctxt s0 k y sh xs tl u D
(Yn _ _ _ _ _ _ Origin(Yac _ _ _ _ Alloc)))as(hp&Ptr&Lo&Hi&Al).
exists hp;auto.
Qed.
End QbEF.

Module QbEG.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgv QaB QbJ Qad QNf Qcv Qae Qdy QU QT QN QJ Qao Qaf Qa0M QaZ QaD QaK QG Qaw.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import QbE1 QZ QNs QbX QbI Qva Qaj Qam QcR.
Local Opaque guestAst Yi.


Import lemmas.
Import QbE9 Qaio QbEA QbE7 QaCv Qaa Qa2 Qci QjV Qjh QtB QzP.

Import QbEB QXB QZb Q97 Qu9 QNJ Qby QwF Qy9 Qab QbU Qau QJJ Qtm QQ.

Import QbEC QbEF QbE8.
Definition YfXa:=Yh guestFn_set_code.
Definition YfXb {F}(en:state 64 F)addr:=
(forall p s f args b ls rt,reached YfXa en p s ->YN p f args ->
YfXL f=true ->QJ.entry_call s f args b ls rt ->
YeW b(set_locals ls(dec_clock s))addr) /\
(forall de dv u dst v,lreach YfXa en(Store de dv)u ->eval u de=Some(ValWord dst) ->
eval u dv=Some v ->misses_words addr dst(flatten v)).
Example code_leaf_checked:forall site,
checked_writer_sites(fun _=>false)(fun _ _=>true)4 site(strlit "memeq")=true/\
checked_writer_sites(fun _=>false)(fun _ _=>true)4 site(strlit "alloc")=true.
Proof. intro site;vm_compute;split;reflexivity. Qed.

Theorem YfXc input ctxt s0 k entry en n addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs entry ->reached Ycs entry YfXa en ->
Ya en(strlit "code_len")n ->(n=n2w 0 \/n=n2w 23) ->scratchStart<=w2n addr ->
YfXb en addr ->
(forall p s xs b ls rt,reached YfXa en p s ->YN p(strlit "decode_account_from_leaf")xs ->
QJ.entry_call s(strlit "decode_account_from_leaf")xs b ls rt ->
YeW b(set_locals ls(dec_clock s))addr) ->YeW YfXa en addr.
Proof.
intros D start Root Within Len Small High(Journal&Stores)Decoder.
pose proof(Yn _ _ _ _ _ _ Root Within)as Origin.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C0 _ _ Origin)as C.
apply YbeC;intros q u Visit.
destruct(YfWv _ _ _ _ Visit)as[L|(p&s&f&xs&b&ls&rt&Lex&Here&Enter&Path)].
- destruct q;try exact Logic.I.
+intros dst v;exact(Stores _ _ _ dst v L).
+assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs YfXa)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof(Yac _ _ _ _ Lex)as At.
assert(S:YeW b(set_locals ls(dec_clock s))addr).
{ pose proof(YJU _ _ _ _(lreach_sub _ _ _ _ Lex)Here)as Class.
change(List.In f(map strlit["alloc";"keccak256";"memeq";"alloc";"jset";"get_account";"acct_copy";"modify_state_commit"]))in Class.
destruct Class as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
all:try solve[refine(YfXH(fun _=>false)(fun _ _=>true)YfXa en addr C _ 4
p s _ xs b ls rt At Here _ Enter);[intros;discriminate|apply code_leaf_checked]].
- exact(YfXZ input ctxt s0 k en p s xs b ls rt addr n D Origin Len Small Lex Here Enter High).
- exact(Journal p s _ xs b ls rt At Here eq_refl Enter).
- exact(YfXN input ctxt s0 k entry YfXa en addr D Root Within High Journal Decoder
p s _ xs b ls rt Lex Here(or_introl eq_refl)Enter).
- exact(YfXD input ctxt s0 k p s _ xs b ls rt addr D
(Yn _ _ _ _ _ _ Origin At)Here Enter copied_account_checked High).
- exact(YfXN input ctxt s0 k entry YfXa en addr D Root Within High Journal Decoder
p s _ xs b ls rt Lex Here(or_intror eq_refl)Enter). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QbEG.

Module QbEH.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgv QaB QbJ Qad QNf Qcv Qae Qdy QU QT QN QJ Qao Qaf Qa0M QaZ QaD QaK QG Qaw.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import QbE1 QZ QNs QbX QbI Qva Qaj Qam QcR.
Local Opaque guestAst Yi.


Import lemmas.
Import QbE9 Qaio QbEA QbE7 QaCv Qaa Qa2 Qci QjV Qjh QtB QzP.

Import QbEB QXB QZb Q97 Qu9 QNJ Qby QwF Qy9 Qab QbU Qau QJJ Qtm QQ.

Import QbEC QbEF QbE8.

Import QbEG QvB QdZ QA8.

Import QAE QH3 Qth QgO QaZV Qaac Qzw QaC.
Local Opaque evaluate Yi guestAst.
Lemma YfXd {F}(en u:state 64 F)fields tail slot addr de dv dst v:
YeVC tail=true ->Ya en(strlit "r")slot ->w2n slot+32<=w2n addr ->
(forall st:state 64 F,locals st=locals en ->forall off e,List.In(off,e)fields ->
off<32/\exists w,eval st e=Some(Val w)) ->
lreach(Yd4B fields tail)en(Store de dv)u ->eval u de=Some(ValWord dst) ->
eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
revert en;induction fields as[|[off e]fields IH];intros en Free Ptr Bound Words L Dest Value.
- exfalso;exact(YeVD _ _ _ _ _ Free L).
- change(lreach(Seq(Store(Yd4A off)e)(Yd4B fields tail))en(Store de dv)u)in L.
apply YeD in L;destruct L as[[Eq _]|[L|(st&StoreRun&L)]];[discriminate Eq| |].
+destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
destruct(Words en eq_refl off e(or_introl eq_refl))as(Small&w&E).
rewrite E in Value;injection Value as<-.
rewrite(Yd4E en slot off Ptr)in Dest;injection Dest as<-.
apply flatten_one;[eexists;reflexivity|intro A;assert(Fit:w2n slot+off<dimword 64)by(pose proof(w2n_lt addr);lia);subst addr;rewrite Yq in Bound by exact Fit;lia].
+pose proof(proj1(YeWu _ _ _ _ StoreRun))as Loc.
apply(IH st Free);[unfold Ya;rewrite Loc;exact Ptr|exact Bound| |exact L|exact Dest|exact Value].
intros x X i a In;exact(Words x(eq_trans X Loc)i a(or_intror In)).
Qed.

Definition YfXe(del:bool):prog 64:=if del then Ye4c else
Dec(strlit "r")One Yd4G(Yd4B Yd4C YFw).

Lemma YfXf {F}(s u:state 64 F)del log n tab key x y addr de dv dst v:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbE ->w2n log+YJ<=w2n addr ->
Ya s(strlit "t")tab ->Ya s(strlit "kc")key ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(YfXe del)s(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
misses_words addr dst(flatten v).
Proof.
intros J N Room Fit T K O L Dest Value.
destruct(YxY log n Room ltac:(pose proof(w2n_lt addr);lia))as(_&Bound).
set(slot:=YgQ log n)in*.
unfold YfXe in L;destruct del;unfold Ye4c in L;
apply YlP in L;destruct L as[[Eq _]|(val&Got&Sh&L)];try discriminate Eq;
rewrite(Yd4I s log n J N)in Got;injection Got as<-;
set(st:=set_var(strlit "r")(ValWord slot)s)in*;
lazymatch type of L with lreach(Yd4B ?fields ?tail)_ _ _=>apply(YfXd st u fields tail slot addr de dv dst v eq_refl)end;try assumption;
try solve[unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|lia].
all:intros b Loc i e[[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]]];
split;try lia;cbn[eval];rewrite ?Loc;unfold st;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;
first[eexists;exact T|eexists;exact K|rewrite O;eexists;reflexivity|eexists;reflexivity].
Qed.
End QbEH.

Module QbEI.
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
Import QtT QN QT QJ Qaf QQ Qam Qab Qaa Qac Qaw Qbq QaU QdW Qb0F QaO Qao Qae Qad Qjd QbR Q1P QdI Qa0 Qah QU QZ QaN Qaj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qyg Qds Qip QfU Qhu.
Definition YfXg(e:exp 64):=match e with Const w=>bool_decide(w=n2w 0)|_=>false end.
Definition YfXh p:=ordinary_with_bytes p||all_returns YfXg p.
Lemma YfXi {F} p:YfXh p=true ->forall(s t:state 64 F)ret,
evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord(n2w 0).
Proof.
intros Pass s t ret Run;apply orb_true_iff in Pass as[Fall|Zeros].
- exfalso;exact(YfQ p Fall s t _ Run).
- refine(YL3 YfXg(fun v=>v=ValWord(n2w 0))_ p Zeros s t ret Run).
intros e Check u v E;destruct e;try discriminate Check;apply bool_decide_spec in Check;subst;injection E as<-;reflexivity.
Qed.

Import QaP QayI QjP.
Fixpoint nonzero_prefix(mark:prog 64->bool) (keys:list mlstring) (p:prog 64) :option(prog 64) :=
if mark p then Some p else match p with
|Dec k _ _ b|DecCall k _ _ _ b=>
if existsb(fun x=>bool_decide(x=k))keys then None else nonzero_prefix mark keys b
|Seq a b=>if YfXh a&&forallb(fun x=>tail_framed x a)keys
then nonzero_prefix mark keys b else None
|_=>None end.
Lemma YfXj {F} mark keys p target:nonzero_prefix mark keys p=Some target ->
forall(root:prog 64) (start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->
exists u last,caller_path mark target u p s/\ reached root start target u/\ YAS keys s u/\
evaluate(target,u)=(Some(panSem.Return ret),last).
Proof.
induction p;intros Q root start st t ret Reach E NZ;cbn[nonzero_prefix]in Q;
match type of Q with context[if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as<-;exists st,t;split;[apply at_mark;exact Mark|repeat split;assumption||reflexivity]];try discriminate Q.
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as ->_.
pose proof(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ _ _ V Shape))as R.
destruct(IHp Q _ _ _ _ _ R Tail NZ)as(u&last&Path&T&Slots&Run).
exists u,last;split;[eapply after_dec;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H);exact(unshadowed keys m st st val Keys k H).
- destruct(_&&_)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|]z]eqn:A.
+injection E as -> ->;exfalso;exact(NZ(YfXi p1 No _ _ _ A)).
+pose proof(reached_child _ _ _ _ _ _ Reach(seq_right_run _ _ _ _ A))as R.
destruct(IHp2 Q _ _ _ _ _ R E NZ)as(u&last&Path&T&Slots&Run).
exists u,last;split;[eapply after_seq;eassumption|];split;[exact T|];split;[|exact Run];intros k H;rewrite(Slots k H).
apply forallb_forall with(x:=k)in Fr;[exact(YeUX _ _ Fr _ _ _ A Logic.I)|exact H].
- destruct(existsb _ keys)eqn:Keys;[discriminate Q|].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as ->_.
assert(Called:entry_call st m0 l b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Reach(continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T))as R.
destruct(IHp Q _ _ _ _ _ R Tail NZ)as(u&last&Path&Target&Slots&Run).
exists u,last;split;[eapply after_bind;eassumption|];split;[exact Target|];split;[|exact Run];intros k H;rewrite(Slots k H);eapply unshadowed;eassumption.
Qed.


Definition YfXk(p:prog 64):=match p with
|DecCall k One f[Const w]_=>bool_decide(k=strlit "addr")&&bool_decide(f=strlit "alloc")&&bool_decide(w=n2w 24)
|_=>false end.
Definition YfXl:list(exp 64):=[Var Local(strlit "addr");increment(strlit "h")(n2w 12);Const(n2w 20)].
Definition YfXm:=Call(Some(None,None))(strlit "memcpy")YfXl.
Definition YfXn:=panLang.Return(Var Local(strlit "addr")):prog 64.
Definition YfXo:=DecCall(strlit "addr")One(strlit "alloc")[Const(n2w 24)](Seq YfXm YfXn).
Example authority_result_path:nonzero_prefix YfXk[] (Yh guestFn_recover_authority)=Some YfXo.
Proof. vm_compute;reflexivity. Qed.

Import QG QuX QiY QfM Qdy Qcv Qax Qbo QaB QbJ QiS Qb2 Qaq.
Example authority_output_sources:
forallb(YaG YfXk writer_family)(functions guestAst)=true/\
forallb(YaG YfXk Yje)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma YfXp {F}(gate last:state 64 F)ret hp:
mapped gate ->Yo gate hp ->w2n hp<=w2n Yz ->aligned 3 hp ->
evaluate(YfXo,gate)=(Some(panSem.Return ret),last) ->
ret=ValWord hp/\Yo last(Yab hp(n2w 24)) /\
w2n hp+24<=w2n(Yab hp(n2w 24))<=w2n Yz/\forall a,Ycy hp 20 a ->YB hp 24 a.
Proof.
intros Mg H High Al Out;unfold Yo in H.
destruct(Ya8 _ _ _ _ _ _ _ _ Out)as(vs&alloc&ls&rt&val&z&fin&Args&Look&Alloc&Tail& ->).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 Mg),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
match type of Alloc with evaluate(_,?en)=_=>destruct(YdT en z(n2w 24)val(proj1 Mg)eq_refl Alloc)as(dst&Ptr&Grow&Cap& -> &Mem&G)end.
change(Yo gate dst)in Ptr;unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Grow High);change(w2n(n2w 24:word 64))with 24 in Grow.
match type of Tail with evaluate(_,?entry)=_=>set(u:=entry)in*end.
destruct(YaD YfXm YfXn u fin ret eq_refl Tail)as(mid&Copy&Ret).
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Alloc Mg)).
destruct(Yc1 u mid None _ _ Copy)as(p&ls&rt&rv&v& (xs&Args&Look&_) &Body&Frame&Loc).
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(YNx(set_locals ls(dec_clock u))v _(proj1 Mu)Body)as Globals.
assert(Dst:Ya mid(strlit "addr")hp).
{ unfold Ya;rewrite Loc;unfold u;cbn[YDN set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(YK1 _ _ _ _ Ret)as ->.
unfold YfXn in Ret;rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;rewrite Dst in Ret;destruct(_<=?_)in Ret;[injection Ret as<-|discriminate Ret].
split;[reflexivity|split].
- unfold Yo;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 24))));rewrite(f_equal(@globals _ _)Frame:globals mid=globals v),Globals.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 24))));rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|contradiction Bad;reflexivity].
- split;[exact(conj Grow Cap)|]. intros a(j&J& ->);unfold YB;rewrite(Yns hp 20 j)by(pose proof(w2n_lt(Yab hp(n2w 24)));lia).
apply aligned_w2n in Al;change(N.pow 2 3)with 8 in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(lia))as Dh;rewrite Al in Dh.
pose proof(N.div_mod(w2n hp+j)8 ltac:(lia));pose proof(N.mod_lt(w2n hp+j)8 ltac:(lia));lia.
Qed.

Theorem YfXq {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_recover_authority)s ->
evaluate(Yh guestFn_recover_authority,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->
exists gate key,reached(Yh guestFn_recover_authority)s YfXo gate/\ret=ValWord key/\
Yo gate key/\sourceBase<=w2n key/\aligned 3 key/\Yo t(Yab key(n2w 24)) /\
w2n key+24<=w2n(Yab key(n2w 24))<=w2n Yz/\
forall a,Ycy key 20 a ->YB key 24 a.
Proof.
intros M Base Root Run NZ;set(body:=Yh guestFn_recover_authority)in*.
destruct(YfXj _ _ _ _ authority_result_path body s s t ret(reached_root _ _)Run NZ)
as(gate&last&Path&At&_&Out).
destruct(YjO _ _ _ _ _ Path _ _ Out)as(done_&Whole&Same).
fold body in Whole;rewrite Run in Whole;injection Whole as<-.
pose proof(Yn _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mg.
destruct(YBN YfXk(proj1 authority_output_sources)(proj2 authority_output_sources)
eq_refl eq_refl eq_refl start gate YfXo M Base eq_refl Site)as(hp&H&Low&High&Al).
destruct(YfXp gate last ret hp Mg H High Al Out)as(Val&Top&Size&Cover).
exists gate,hp;split;[exact At|split;[exact Val|split;[exact H|split;[exact Low|split;[exact Al|split;[|exact(conj Size Cover)]]]]]].
unfold Yo;rewrite(f_equal(@globals _ _)Same:globals t=globals last);exact Top.
Qed.
End QbEI.

Module Q1B.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ Qhu QaP.
Open Scope N_scope.

Import QaN Qab QbEI.
Import QmP Qao Qah ProtectedGlobal Qbv Qbr Qbg QcD QG Qae QbJ Qaw Qyg Qdy QU QjP Qac QQ Qaj Qaf.
Import Ast.
Import QN QT Qam Qa3 Qfo QaeU Qbo QaB Qad QZ Qaa QJ QbJ.
Import SourceSemantics Parameters.
Import alignment.
Local Opaque evaluate Yi.
Definition YkQ:=Yh guestFn_recover_authority.
Definition YfXr:=Yfe "mark".
Definition YfXs:=match nonzero_prefix YfXr[]YkQ with Some(DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition YfXt:=Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]:prog 64.
Definition YfXu(p:prog 64):=match p with Seq(Call _ f _) (DecCall k _ _ _ _)=>bool_decide(f=strlit "heap_release")&&bool_decide(k=strlit "addr")|_=>false end.
Example recovery_capture_path:nonzero_prefix YfXr[]YkQ=Some(DecCall(strlit "mark")One(strlit "heap_mark")[]YfXs).
Proof. reflexivity. Qed.
Example recovery_release_path:nonzero_prefix YfXu[strlit "mark"]YfXs=Some(Seq YfXt YfXo).
Proof. vm_compute;reflexivity. Qed.

Example authority_capture_globals:
globals_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")4)(before_mark YfXr YkQ)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfXv {F}(s t:state 64 F)hp ret:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
evaluate(YkQ,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->
ret=ValWord hp/\Yo t(Yab hp(n2w 24)) /\w2n hp+24<=w2n(Yab hp(n2w 24))<=w2n Yz.
Proof.
intros M H Al Cap E NZ.
destruct(YfXj _ _ _ _ recovery_capture_path YkQ s s t ret(reached_root _ _)E NZ)
as(gate&last&Path&Visit&_&Run).
pose proof(YbCt _ _(Ybx _ 4)_ _ _ _ _ Path(proj1 M)authority_capture_globals)as Heap.
assert(Hg:Yo gate hp)by(unfold Yo;rewrite Heap;exact H).
destruct(YjO _ _ _ _ _ Path _ _ Run)as(end1&E1&Frame1);rewrite E in E1;injection E1 as<-.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Mark&R&Tail& ->).
pose proof(YP _ _(proj1 M)_ _ Visit)as C;pose proof(Yai _ _ _ _ _ _ _ _ _ C YOn Look)as ->.
destruct(YlZ(set_locals ls(dec_clock gate))z(Var Global(strlit "heap_ptr"))hp val Hg Mark)as(-> & ->).
match type of Tail with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(Slot:Ya entry(strlit "mark")hp)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfXj _ _ _ _ recovery_release_path YkQ s entry fin ret R Tail NZ)
as(release&end2&Path2&At2&Keep&Run2).
assert(Slot2:Ya release(strlit "mark")hp)by(unfold Ya;rewrite(Keep _(or_introl eq_refl));exact Slot).
destruct(YjO _ _ _ _ _ Path2 _ _ Run2)as(end3&E3&Frame2);rewrite Tail in E3;injection E3 as<-.
destruct(YaD YfXt YfXo release end2 ret eq_refl Run2)as(alloc&Release&Out).
destruct(YdOk release alloc hp(YP _ _(proj1 M)_ _ At2)Slot2 Release)as(Ptr&_).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Release))as Site.
destruct(YfXp alloc end2 ret hp(path_mapped _ _ _ _ M Site)Ptr Cap Al Out)as(Val&Top&Size&_).
split;[exact Val|split;[|exact Size]].
unfold Yo;rewrite(f_equal(@globals _ _)Frame1:globals t=globals fin),(f_equal(@globals _ _)Frame2:globals fin=globals end2);exact Top.
Qed.
End Q1B.

Module QbEJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QNf QN QT QJ Qaf Qao Qaa Qae QbX Qab QQ QG QvB QbE7 QaCv Qa2 Quu Qam QbED QXB QbEE Qad QZ QdZ Qci QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import extra.
Import QC0 QDz Qhw Qel Qm3 QA8 QQ QjV Qap QEI Qay8 QbEH QbE0 QaP QaK QbN QgC QdZ Qaw QcU QcH Qdx Qeq QcG QcY QaS Qalc Qax Qbl Q1B QjX Qql QG QcT Qan Qaj Qj2 Qcb Ql3 QfO.

 
Definition YfXw(p:prog 64):=match p with Call _ f _=>bool_decide(f=strlit "op_dispatch") |_=>false end.
Lemma YfXx:forallb(YaG YfXw YJe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfXy {F} a b(s dest:state 64 F)p:
code s=Yi ->excludes_site YfXw YJe a=true ->YfXw p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaT _ _ YfXx _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem YG6 {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
YfXw p=true ->reached QG.entry_call s p u ->Yb4 u Yc8 Yc7 YG.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YfXy YfX _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YfXy Yml _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YfXy YmS _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y7a entry a b c M Base Mem Sha Sponge p u T3).
Qed.
End QbEJ.

Module QbEK.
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
Import Qau QY QU Qaw Qak QZ Qan Qc8 QcE Qx8 Qjp QdJ Qdm Qbk QaT QeL QbE QaB QcQ QaJ Qmz.
 
Theorem YQv input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
exists bs,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n YG<=w2n bs.
Proof.
intros D start Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Reach&From).
pose proof(Yc5 Yd3 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcTC input ctxt s0 k st D Reach)as(hp&_&_& (bs&tab&B&_&Fl&_)).
pose proof(YP _ _ C _ _ Reach)as Cs.
exists bs;split;[rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B|exact Fl].
Qed.
End QbEK.

Module QUM.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCK QbCJ QbCH Qcz Qbe Qcm Qr7 Qad Qon QdI Qe8 QqL Qo0 Qae Qaf QbCL Qbq Qd4 Qbu QaO QfF QQ9.

Import QbDm QbDo QbCG Qa3.

 
Theorem mcopy_record_word {F}(en u:state 64 F)q args(ev rec mem cur cap gas height hp addr tp:word 64):
mapped en ->YH ev ->YF en ev ->Yj en ev 16=Word height ->
Yj en ev 24=Word mem ->Yj en ev 32=Word cur ->Yj en ev 40=Word cap ->
Yj en ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
Yo en hp ->w2n hp<=scratchStart ->
lreach(Yh guestFn_op_mcopy)en q u ->YN q(strlit "memcpy")args ->
Yad u ev ->Ygq u ev ->
FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord tp) ->w2n tp<=w2n rec ->scratchStart<=w2n rec ->
(w2n addr+8<=w2n hp \/w2n rec<=w2n addr) ->YdOF u args addr.
Proof.
intros M Fr Ev H B L C G Gas Al Lim Hp High At Site
(fp&Fp&Lo&Size&End)
(base&sp&capacity&f&top&_&_&_&_&_&_&_&T&Fp' &_&Order&Upper)Tp Tr Rlo Side.
rewrite Tp in T;injection T as<-.
rewrite Fp in Fp';injection Fp' as<-.
destruct(YfVX en u q args ev mem cur cap gas height hp M Fr Ev H B L C G Gas Al Lim Hp High At Site)
as(dst&sz&A&_& [ (-> &Ext) |(buf&off&len& -> &Pb&Pl&Paid)]).
- intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchStart with 2952790016 in*;change scratchEnd with 2965299200 in*.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
- unfold Yaa in Lo,Size,End;unfold Yj in Pb,Pl;rewrite Pb in Lo,End;rewrite Pl in Size.
cbn[theWord]in Lo,End,Size;intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchEnd with 2965299200 in Room.
assert(Add:w2n(buf+off)%w=w2n buf+w2n off).
{ rewrite<-(n2w_w2n off)at 1;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
rewrite Add.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
Qed.

 
Section RecordScope.
Context {F:Type} (s:state 64 F) (ev rec hp tp:word 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Tp:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord tp).
Definition mcopy_record_addr(a:word 64):=w2n a+8<=w2n hp \/w2n rec<=w2n a.
Hypothesis Avoid:forall q args x,reached YPt s q x ->YfLQ q=true ->
YN q(strlit "memcpy")args ->YiG x ev rec ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) ->
forall a,mcopy_record_addr a ->YdOF x args a.
Theorem temporary_record_cell t r addr:
evaluate(YPt,s)=(r,t) ->YaW r ->YiG s ev rec ->
mcopy_record_addr addr ->memory t addr=memory s addr.
Proof.
intros Run Flow Live Protect.
set(P:=fun x:state 64 F=>YiG x ev rec/\(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) /\memory x addr=memory s addr)).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _(Bx&Sx&Ax);split;[exact(Ysm x y ev rec Eq Bx)|split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|rewrite(f_equal fst Eq:memory y=memory x);exact Ax]]. }
assert(C:forall st g argv,YfLL g=true ->YN st g argv ->YcE YPt s P st g argv).
{ intros st g argv Built Here x b ls rt o y At(Bx&Sx&Ax)En Body Good.
pose proof(YP _ _(proj1 M)_ _ At)as Cx;destruct En as(vs&_&Found&_);rewrite Cx in Found.
split;[exact(YfLN(set_locals ls(dec_clock x))y g vs b ls rt o ev rec Built Cx Found Body Good(Ysm x _ ev rec eq_refl Bx))|].
destruct(YfLM _ Built)as(Read&Noerr&Keys).
split;[rewrite(Ybx(strlit "scratch_ptr")7 g((proj1(forallb_forall _ _))Keys(strlit "scratch_ptr")ltac:(cbn;tauto))vs b ls rt Found(set_locals ls(dec_clock x))y o Cx Body);exact Sx|].
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- transitivity(memory x addr);[|exact Ax];exact(YdXn b(set_locals ls(dec_clock x)) (YiB addr(memory x addr))6 Cx g vs b ls rt Read Found _ y rv(reached_root _ _)Body eq_refl).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(YjP 6 g Noerr vs b ls rt Found(set_locals ls(dec_clock x))y ex Cx Body). }
assert(Special:forall q,YfLQ q=true ->YdW YPt s P q).
{ intros q Check x o y At(Bx&Sx&Ax)Body Good;destruct(YfLR q Check)as(args&Eq);subst q.
pose proof(YP _ _(proj1 M)_ _ At)as Cx.
assert(Normal:normal_or_return o).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yke _(YjP 6) (panLang.Call(Some(None,None))(strlit "memcpy")args)ltac:(vm_compute;reflexivity)x y _ Cx Body). }
destruct(YbC _ _ _ _ _ Body Normal)as(_&_&_&_&_&_&_&_&_& -> &_).
destruct(call_none _ _ _ _ Body)as(b&ls&rt&rv&out&En&Copy& ->).
assert(Keep:forall a,mcopy_record_addr a ->memory out a=memory x a).
{ intros a Region;exact(Qbu.YgR b(set_locals ls(dec_clock x))a Cx
(YdOG x args b ls rt a Cx En(Avoid _ args x At Check(conj eq_refl eq_refl)Bx Sx a Region))
(_,set_locals ls(dec_clock x))(reached_root _ _)(Qbu.checked_callee _ _ _ _ _ _ Cx En)_ out Copy). }
assert(Gm:globals out=globals x).
{ destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;exact(YNx(set_locals ls(dec_clock x))out _ Cx Copy). }
split;[|split;[change(FLOOKUP(globals out)(strlit "scratch_ptr")=Some(ValWord tp));rewrite Gm;exact Sx|exact(eq_trans(Keep addr Protect)Ax)]].
apply(YfLK x _ ev rec);[| |exact Bx].
- intros key _;destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;change(FLOOKUP(globals out)key=FLOOKUP(globals x)key);rewrite(YNx(set_locals ls(dec_clock x))out _ Cx Copy);reflexivity.
- intros off Fit;apply Keep;right;rewrite Yq by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
exact(proj2(proj2(YAa YPt s P T _(YoW _ _ P T YfLL C M 5)M YfLQ Special YPt temporary_heap_effects s r t(reached_root _ _) (conj Live(conj Tp eq_refl))Run Flow))).
Qed.
End RecordScope.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbM QbC0 Qav Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCK QbCG QbCJ QbCH Qcz Qbe Qcm Qr7 Qad QdI Qe8 QqL Qo0 Qae Qaf QbDm Qng Qi7 Qnz Qnt QbDp QbCL QbDq QbDr Qx6 QUX QDe QlH Qb3 Qj8 QgA Qh7 QgF QPb QbCg Qon QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F QdJ Qjp Qrs QCY QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QRi QbCR QdP QadE QeF Qe2 QbCV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QwH QbCW Qgw Qu5 QDS Qgn Qbw QJs QKI QbCO QgF QkM QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp Qah QbX Qad Qae Qaa QdB Qf4 Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU QhL QeY Qeo Qkf QeZ QaJ Qlu QaE Qat Qbq Qag Qj7 QkW QiV Qnr QlJ.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QyK QlH QbBs Qd8 QbC6 QbC3.
Import QbC7 QbCI QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.
Import Parameters.
Import QT QN QJ Qap QZ QbC9 QU QdX QdI Qo0 QhP QqB QbM QdH QaF QQ Qbz QcA.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV.


Import QbBn QTS QbBq QbBr QbBs Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbM QbC0 Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qel Qa2 QjD Qi7 Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m.
Import SourceSemantics.
Import Qi7 QbCr QqB QbCs QbCt QbCu QTj.
Import list.
Import alist.
Import extra.
Local Opaque Yi guestAst evaluate dispatcher.

Import QpA QCd QbEJ QbEK Qcb Qan.
Local Opaque Yi guestAst evaluate dispatcher.

 
Definition Y24 {F}(s:state 64 F):=Yb4 s Yc8 Yc7 YG/\
forall hp,Yo s hp ->w2n YG<=w2n hp.

Lemma YfXz {F}(start e y:state 64 F)ev rec a v o:
panSem.code start=Yi ->reached QG.entry_call start Yrh e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YlN ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yad e ev ->Y8 e ->Y24 e ->
cellP e ev rec a v ->evaluate(Yrh,e)=(o,y) ->YaW o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Rlo Cls Ra N32 N40 Buf Arena((Ste&Pde&As&Ap&Sp&Pf) &Fl)Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yz)by(change(w2n Yz)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YfQa start e y ev rec hp0 Yc8 Yc7 _ o Cs Root M Fr Gap Rlo(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YB6 _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf1&Roof&_);change(scratchStart<=w2n ev)in Pf1;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros x z L32 Gz Keep Sx Sz(W&Ba&Old).
assert(HLv:w2n Yz=2952790016)by reflexivity.
change scratchStart with 2952790016 in Pf0,Rlo.
assert(Fk:forall q,q<=232 ->Yj z ev q=Yj x ev q)by(intros q Q;unfold Yj;apply Keep;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Ba b0 c0 B0 C0)|rewrite Keep by(right;lia);exact Old]].
Qed.

Lemma YfY0 {F}(start e y:state 64 F)ev rec l o:
panSem.code start=Yi ->reached QG.entry_call start Yrh e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad e ev ->Y8 e ->Y24 e ->
placeP e ev rec l ->evaluate(Yrh,e)=(o,y) ->YaW o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Rlo Buf Arena((Ste&Pde&As&Ap&Sp&Pf) &Fl)Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yz)by(change(w2n Yz)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YfQa start e y ev rec hp0 Yc8 Yc7 _ o Cs Root M Fr Gap Rlo(fun x z E=>placeP_data x z ev rec l E)_ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Y3w _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W&Pl&L88)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf1&Roof&_);change(scratchStart<=w2n ev)in Pf1;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros x z L32 Gz Keep Sx Sz(W&Pl&L88).
assert(HLv:w2n Yz=2952790016)by reflexivity.
change scratchStart with 2952790016 in Pf0.
assert(Fk:forall q,q<=232 ->Yj z ev q=Yj x ev q)by(intros q Q;unfold Yj;apply Keep;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Pl b0 c0 B0 C0)|rewrite Fk by lia;exact L88]].
Qed.

 
Definition YfY1 {F}(origin x:state 64 F)ev rec(hp0:word 64):=
Ya3 x ev rec/\(forall k,List.In k YfNj ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp0 ->memory x a=memory origin a.
Lemma YfY2 {F}(origin x y:state 64 F)ev rec hp0:
Yy y=Yy x ->YfY1 origin x ev rec hp0 ->YfY1 origin y ev rec hp0.
Proof.
intros D(St&Kx&W);split;[exact(YhZ x y ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals y=globals x);exact(Kx k In).
- intros a A B;rewrite(f_equal fst D:memory y=memory x);exact(W a A B).
Qed.
Lemma YfY3 {F} root(st origin:state 64 F)ev rec hp0:
mapped st ->YH ev ->w2n hp0<=scratchStart ->forall site f args,YcH f=true ->YN site f args ->
YcE root st(fun x=>YfY1 origin x ev rec hp0)site f args.
Proof.
intros M Fr High site f args Ch Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
destruct(YDi root st x ev rec M Fr site f args Ch Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(YfNl k I))(Kx k I))(fun a A B=>eq_trans(Wu a(N.le_trans _ _ _ B High))(Wx a A B)))).
Qed.
Lemma YfY4 {F}(start origin e y:state 64 F)ev rec hp0 o:
panSem.code start=Yi ->reached QG.entry_call start Yrh e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yay e ev rec ->Yad e ev ->Y8 e ->
Yo e hp0 ->Y24 e ->
YfY1 origin e ev rec hp0 ->evaluate(Yrh,e)=(o,y) ->YaW o ->YfY1 origin y ev rec hp0.
Proof.
intros Cs Root M Fr Gap Rlo Se Buf Arena Ptr((Ste&Pde&As&Ap&Sp&Pf) &Fl)Live Run Flow.
pose proof Arena as(hp1&fp0&sp0& (Ptr1&_&_) & (_&High&_)).
unfold Yo in Ptr;rewrite Ptr in Ptr1;injection Ptr1 as<-.
assert(Hlim:w2n hp0<=w2n Yz)by(change(w2n Yz)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
refine(YfQa start e y ev rec hp0 Yc8 Yc7 _ o Cs Root M Fr Gap Rlo(fun x z E=>YfY2 origin x z ev rec hp0 E)_ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(YfY3 _ e origin ev rec hp0 M Fr High site f args Sf Here).
- intros u z amount rv Mu(Su0&Ku0&Wu0)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&Kz&_&Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(YfNm k I))(Ku0 k I))(fun a A B=>eq_trans(Lz a(N.le_trans _ _ _ B High))(Wu0 a A B)))).
- intros x z L32 Gz Keep Sx Sz(S0&K0&W0).
split;[exact(proj1 Sz)|split;[intros k I;rewrite Gz;exact(K0 k I)|intros a A B;rewrite Keep by(left;exact(conj A B));exact(W0 a A B)]].
Qed.

Lemma YfY5 {F}(start origin e y:state 64 F)ev rec o:
panSem.code start=Yi ->reached QG.entry_call start Yrh e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad e ev ->Y8 e ->Y24 e ->
Ydw origin e ev rec ->evaluate(Yrh,e)=(o,y) ->YaW o ->Ydw origin y ev rec.
Proof.
intros Cs Root M Fr Gap Rlo Buf Arena((Ste&Pde&As&Ap&Sp&Pf) &Fl)Live Run Flow.
pose proof Arena as(hp0&fp0&sp0& (Ptr&_&_) & (_&High&_)).
assert(Hlim:w2n hp0<=w2n Yz)by(change(w2n Yz)with scratchStart;exact High).
pose proof(Fl hp0 Ptr)as Hf.
pose proof Fr as(Pf0&Roof0&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof0.
refine(YfQa start e y ev rec hp0 Yc8 Yc7 _ o Cs Root M Fr Gap Rlo(fun x z E=>Yrf origin x z ev rec E)_ _ _ Ptr Hf Hlim Ste Pde As Ap Sp Pf Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Yj7 _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0&Ob)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros x z L32 Gz Keep Sx Sz(S0&Ob).
assert(HLv:w2n Yz=2952790016)by reflexivity.
change scratchStart with 2952790016 in Pf0,Rlo.
split;[exact Sz|intros a A;rewrite Keep;[exact(Ob a A)|right]].
destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End QUM.

Module Qpz.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCK QbCJ QbCH Qcz Qbe Qcm Qr7 Qad Qon QdI Qe8 QqL Qo0 Qae Qaf QbCL Qbq Qd4 Qbu QaO QfF QQ9.

Import QbDm QbDo QbCG Qa3.

 
Theorem mcopy_record_word {F}(en u:state 64 F)q args(ev rec mem cur cap gas height hp addr tp:word 64):
mapped en ->YH ev ->YF en ev ->Yj en ev 16=Word height ->
Yj en ev 24=Word mem ->Yj en ev 32=Word cur ->Yj en ev 40=Word cap ->
Yj en ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
Yo en hp ->w2n hp<=scratchStart ->
lreach(Yh guestFn_op_mcopy)en q u ->YN q(strlit "memcpy")args ->
Yad u ev ->Ygq u ev ->
FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord tp) ->w2n tp<=w2n rec ->scratchStart<=w2n rec ->
(w2n addr+8<=w2n hp \/w2n rec<=w2n addr) ->YdOF u args addr.
Proof.
intros M Fr Ev H B L C G Gas Al Lim Hp High At Site
(fp&Fp&Lo&Size&End)
(base&sp&capacity&f&top&_&_&_&_&_&_&_&T&Fp' &_&Order&Upper)Tp Tr Rlo Side.
rewrite Tp in T;injection T as<-.
rewrite Fp in Fp';injection Fp' as<-.
destruct(YfVX en u q args ev mem cur cap gas height hp M Fr Ev H B L C G Gas Al Lim Hp High At Site)
as(dst&sz&A&_& [ (-> &Ext) |(buf&off&len& -> &Pb&Pl&Paid)]).
- intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchStart with 2952790016 in*;change scratchEnd with 2965299200 in*.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
- unfold Yaa in Lo,Size,End;unfold Yj in Pb,Pl;rewrite Pb in Lo,End;rewrite Pl in Size.
cbn[theWord]in Lo,End,Size;intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchEnd with 2965299200 in Room.
assert(Add:w2n(buf+off)%w=w2n buf+w2n off).
{ rewrite<-(n2w_w2n off)at 1;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
rewrite Add.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
Qed.

 
Section RecordScope.
Context {F:Type} (s:state 64 F) (ev rec hp tp:word 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Tp:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord tp).
Definition mcopy_record_addr(a:word 64):=w2n a+8<=w2n hp \/w2n rec<=w2n a.
Hypothesis Avoid:forall q args x,reached YPt s q x ->YfLQ q=true ->
YN q(strlit "memcpy")args ->YiG x ev rec ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) ->
forall a,mcopy_record_addr a ->YdOF x args a.
Theorem temporary_record_cell t r addr:
evaluate(YPt,s)=(r,t) ->YaW r ->YiG s ev rec ->
mcopy_record_addr addr ->memory t addr=memory s addr.
Proof.
intros Run Flow Live Protect.
set(P:=fun x:state 64 F=>YiG x ev rec/\(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) /\memory x addr=memory s addr)).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _(Bx&Sx&Ax);split;[exact(Ysm x y ev rec Eq Bx)|split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|rewrite(f_equal fst Eq:memory y=memory x);exact Ax]]. }
assert(C:forall st g argv,YfLL g=true ->YN st g argv ->YcE YPt s P st g argv).
{ intros st g argv Built Here x b ls rt o y At(Bx&Sx&Ax)En Body Good.
pose proof(YP _ _(proj1 M)_ _ At)as Cx;destruct En as(vs&_&Found&_);rewrite Cx in Found.
split;[exact(YfLN(set_locals ls(dec_clock x))y g vs b ls rt o ev rec Built Cx Found Body Good(Ysm x _ ev rec eq_refl Bx))|].
destruct(YfLM _ Built)as(Read&Noerr&Keys).
split;[rewrite(Ybx(strlit "scratch_ptr")7 g((proj1(forallb_forall _ _))Keys(strlit "scratch_ptr")ltac:(cbn;tauto))vs b ls rt Found(set_locals ls(dec_clock x))y o Cx Body);exact Sx|].
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- transitivity(memory x addr);[|exact Ax];exact(YdXn b(set_locals ls(dec_clock x)) (YiB addr(memory x addr))6 Cx g vs b ls rt Read Found _ y rv(reached_root _ _)Body eq_refl).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(YjP 6 g Noerr vs b ls rt Found(set_locals ls(dec_clock x))y ex Cx Body). }
assert(Special:forall q,YfLQ q=true ->YdW YPt s P q).
{ intros q Check x o y At(Bx&Sx&Ax)Body Good;destruct(YfLR q Check)as(args&Eq);subst q.
pose proof(YP _ _(proj1 M)_ _ At)as Cx.
assert(Normal:normal_or_return o).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yke _(YjP 6) (panLang.Call(Some(None,None))(strlit "memcpy")args)ltac:(vm_compute;reflexivity)x y _ Cx Body). }
destruct(YbC _ _ _ _ _ Body Normal)as(_&_&_&_&_&_&_&_&_& -> &_).
destruct(call_none _ _ _ _ Body)as(b&ls&rt&rv&out&En&Copy& ->).
assert(Keep:forall a,mcopy_record_addr a ->memory out a=memory x a).
{ intros a Region;exact(Qbu.YgR b(set_locals ls(dec_clock x))a Cx
(YdOG x args b ls rt a Cx En(Avoid _ args x At Check(conj eq_refl eq_refl)Bx Sx a Region))
(_,set_locals ls(dec_clock x))(reached_root _ _)(Qbu.checked_callee _ _ _ _ _ _ Cx En)_ out Copy). }
assert(Gm:globals out=globals x).
{ destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;exact(YNx(set_locals ls(dec_clock x))out _ Cx Copy). }
split;[|split;[change(FLOOKUP(globals out)(strlit "scratch_ptr")=Some(ValWord tp));rewrite Gm;exact Sx|exact(eq_trans(Keep addr Protect)Ax)]].
apply(YfLK x _ ev rec);[| |exact Bx].
- intros key _;destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;change(FLOOKUP(globals out)key=FLOOKUP(globals x)key);rewrite(YNx(set_locals ls(dec_clock x))out _ Cx Copy);reflexivity.
- intros off Fit;apply Keep;right;rewrite Yq by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
exact(proj2(proj2(YAa YPt s P T _(YoW _ _ P T YfLL C M 5)M YfLQ Special YPt temporary_heap_effects s r t(reached_root _ _) (conj Live(conj Tp eq_refl))Run Flow))).
Qed.
End RecordScope.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbM QbC0 Qav Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCK QbCG QbCJ QbCH Qcz Qbe Qcm Qr7 Qad QdI Qe8 QqL Qo0 Qae Qaf QbDm Qng Qi7 Qnz Qnt QbDp QbCL QbDq QbDr Qx6 QUX QDe QlH Qb3 Qj8 QgA Qh7 QgF QPb QbCg Qon QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F QdJ Qjp Qrs QCY QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QRi QbCR QdP QadE QeF Qe2 QbCV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QwH QbCW Qgw Qu5 QDS Qgn Qbw QJs QKI QbCO QgF QkM QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp Qah QbX Qad Qae Qaa QdB Qf4 Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU QhL QeY Qeo Qkf QeZ QaJ Qlu QaE Qat Qbq Qag Qj7 QkW QiV Qnr QlJ.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QyK QlH QbBs Qd8 QbC6 QbC3.
Import QbC7 QbCI QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.
Import Parameters.
Import QT QN QJ Qap QZ QbC9 QU QdX QdI Qo0 QhP QqB QbM QdH QaF QQ Qbz QcA.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV.


Import QbBn QTS QbBq QbBr QbBs Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbM QbC0 Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qel Qa2 QjD Qi7 Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m.
Import SourceSemantics.
Import Qi7 QbCr QqB QbCs QbCt QbCu QTj.
Import list.
Import alist.
Import extra.
Local Opaque Yi guestAst evaluate dispatcher.

Import QpA QCd QUM QbEJ QbEK Qcb Qan.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YfY6:FLOOKUP Yi(strlit "op_keccak")=Some([],(Yrh,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfY7:exists c,Ygc(n2w 32)dispatcher=Some(c,Some(Yld(strlit "op_keccak"))).
Proof. vm_compute;eexists;reflexivity. Qed.

Theorem YfY8 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 32)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YlN ev rec a ->YeC ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yad s ev ->Y8 s ->cellP s ev rec a(memory s a) ->Y24 s ->
evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Rlo Cls Hand Ra N32 N40 Buf Arena Live Rdy Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfPF input ctxt s0 k s t ev rec(n2w 32)(strlit "op_keccak")Yrh a D YfY7 YfY6);
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfXz start _ y ev rec a(memory s a)o Cs Inside M Fr Gap Rlo Cls Ra N32 N40 Buf Arena Rdy Live Body Flow).
Qed.

Theorem YfY9 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 32)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yad s ev ->Y8 s ->placeP s ev rec l ->
Y24 s ->
evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Rlo Buf Arena Live Rdy Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfPG input ctxt s0 k s t ev rec l(n2w 32)(strlit "op_keccak")Yrh D YfY7 YfY6);
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfY0 start _ y ev rec l o Cs Inside M Fr Gap Rlo Buf Arena Rdy Live Body Flow).
Qed.

Theorem YfYA input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec hp0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 32)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->Yo s hp0 ->Y24 s ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp0 ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Ptr Rdy Call;pose proof(proj1 Sx)as St;set(en:=Ya0 s(n2w 32))in*.
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YfY1 s z ev rec hp0).
{ intros z r Run Good;destruct YfY7 as(cost&R);pose proof YfY6 as Fn.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_keccak")[]Yrh FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Yrh(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>YfY1 s x ev rec hp0)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YfY2 s x y ev rec hp0));[|exact Run|exact Good].
intros y o Body Flow;apply(YfY4 start s(set_locals FEMPTY(dec_clock en))y ev rec hp0 o Cs Inside M Fr Gap Low Sx Buf Arena Ptr Rdy(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Body);destruct o;exact Flow||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfNj)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yiy)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YhZ z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YhZ u t ev rec(f_equal(@Yy HostMemory.HostMemory)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Fa Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
pose proof Arena as(hp1&fp1&sp1& (Ptr1&_&_) & (_&High&_));unfold Yo in Ptr;rewrite Ptr in Ptr1;injection Ptr1 as<-.
exact(eq_trans(Wu a ltac:(lia))(Words a Fa Small)).
Qed.

Theorem YfYB input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 32)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
Yay s ev rec ->Yad s ev ->Y8 s ->Y24 s ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Rlo Sx Buf Arena Rdy Call;set(en:=Ya0 s(n2w 32)).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Y5a s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct YfY7 as(cost&R);pose proof YfY6 as Fn.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_keccak")[]Yrh FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start Yrh(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>Ydw s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Yrf s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfY5 start s(set_locals FEMPTY(dec_clock en))y ev rec o Cs Inside M Fr Gap Rlo Buf Arena Rdy(conj Sx(fun _ _=>eq_refl))Body);destruct o;exact Flow||contradiction.
Qed.
End Qpz.

Module QbEL.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCK QbCJ QbCH Qcz Qbe Qcm Qr7 Qad Qon QdI Qe8 QqL Qo0 Qae Qaf QbCL Qbq Qd4 Qbu QaO QfF QQ9.

Import QbDm QbDo QbCG Qa3.

 
Theorem mcopy_record_word {F}(en u:state 64 F)q args(ev rec mem cur cap gas height hp addr tp:word 64):
mapped en ->YH ev ->YF en ev ->Yj en ev 16=Word height ->
Yj en ev 24=Word mem ->Yj en ev 32=Word cur ->Yj en ev 40=Word cap ->
Yj en ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
Yo en hp ->w2n hp<=scratchStart ->
lreach(Yh guestFn_op_mcopy)en q u ->YN q(strlit "memcpy")args ->
Yad u ev ->Ygq u ev ->
FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord tp) ->w2n tp<=w2n rec ->scratchStart<=w2n rec ->
(w2n addr+8<=w2n hp \/w2n rec<=w2n addr) ->YdOF u args addr.
Proof.
intros M Fr Ev H B L C G Gas Al Lim Hp High At Site
(fp&Fp&Lo&Size&End)
(base&sp&capacity&f&top&_&_&_&_&_&_&_&T&Fp' &_&Order&Upper)Tp Tr Rlo Side.
rewrite Tp in T;injection T as<-.
rewrite Fp in Fp';injection Fp' as<-.
destruct(YfVX en u q args ev mem cur cap gas height hp M Fr Ev H B L C G Gas Al Lim Hp High At Site)
as(dst&sz&A&_& [ (-> &Ext) |(buf&off&len& -> &Pb&Pl&Paid)]).
- intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchStart with 2952790016 in*;change scratchEnd with 2965299200 in*.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
- unfold Yaa in Lo,Size,End;unfold Yj in Pb,Pl;rewrite Pb in Lo,End;rewrite Pl in Size.
cbn[theWord]in Lo,End,Size;intros d src n Args;destruct(A _ _ _ Args)as(-> & ->).
destruct Fr as(Floor&Room&_);change scratchEnd with 2965299200 in Room.
assert(Add:w2n(buf+off)%w=w2n buf+w2n off).
{ rewrite<-(n2w_w2n off)at 1;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
rewrite Add.
change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|lia]].
Qed.

 
Section RecordScope.
Context {F:Type} (s:state 64 F) (ev rec hp tp:word 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Tp:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord tp).
Definition mcopy_record_addr(a:word 64):=w2n a+8<=w2n hp \/w2n rec<=w2n a.
Hypothesis Avoid:forall q args x,reached YPt s q x ->YfLQ q=true ->
YN q(strlit "memcpy")args ->YiG x ev rec ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) ->
forall a,mcopy_record_addr a ->YdOF x args a.
Theorem temporary_record_cell t r addr:
evaluate(YPt,s)=(r,t) ->YaW r ->YiG s ev rec ->
mcopy_record_addr addr ->memory t addr=memory s addr.
Proof.
intros Run Flow Live Protect.
set(P:=fun x:state 64 F=>YiG x ev rec/\(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord tp) /\memory x addr=memory s addr)).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _(Bx&Sx&Ax);split;[exact(Ysm x y ev rec Eq Bx)|split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|rewrite(f_equal fst Eq:memory y=memory x);exact Ax]]. }
assert(C:forall st g argv,YfLL g=true ->YN st g argv ->YcE YPt s P st g argv).
{ intros st g argv Built Here x b ls rt o y At(Bx&Sx&Ax)En Body Good.
pose proof(YP _ _(proj1 M)_ _ At)as Cx;destruct En as(vs&_&Found&_);rewrite Cx in Found.
split;[exact(YfLN(set_locals ls(dec_clock x))y g vs b ls rt o ev rec Built Cx Found Body Good(Ysm x _ ev rec eq_refl Bx))|].
destruct(YfLM _ Built)as(Read&Noerr&Keys).
split;[rewrite(Ybx(strlit "scratch_ptr")7 g((proj1(forallb_forall _ _))Keys(strlit "scratch_ptr")ltac:(cbn;tauto))vs b ls rt Found(set_locals ls(dec_clock x))y o Cx Body);exact Sx|].
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- transitivity(memory x addr);[|exact Ax];exact(YdXn b(set_locals ls(dec_clock x)) (YiB addr(memory x addr))6 Cx g vs b ls rt Read Found _ y rv(reached_root _ _)Body eq_refl).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(YjP 6 g Noerr vs b ls rt Found(set_locals ls(dec_clock x))y ex Cx Body). }
assert(Special:forall q,YfLQ q=true ->YdW YPt s P q).
{ intros q Check x o y At(Bx&Sx&Ax)Body Good;destruct(YfLR q Check)as(args&Eq);subst q.
pose proof(YP _ _(proj1 M)_ _ At)as Cx.
assert(Normal:normal_or_return o).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yke _(YjP 6) (panLang.Call(Some(None,None))(strlit "memcpy")args)ltac:(vm_compute;reflexivity)x y _ Cx Body). }
destruct(YbC _ _ _ _ _ Body Normal)as(_&_&_&_&_&_&_&_&_& -> &_).
destruct(call_none _ _ _ _ Body)as(b&ls&rt&rv&out&En&Copy& ->).
assert(Keep:forall a,mcopy_record_addr a ->memory out a=memory x a).
{ intros a Region;exact(Qbu.YgR b(set_locals ls(dec_clock x))a Cx
(YdOG x args b ls rt a Cx En(Avoid _ args x At Check(conj eq_refl eq_refl)Bx Sx a Region))
(_,set_locals ls(dec_clock x))(reached_root _ _)(Qbu.checked_callee _ _ _ _ _ _ Cx En)_ out Copy). }
assert(Gm:globals out=globals x).
{ destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;exact(YNx(set_locals ls(dec_clock x))out _ Cx Copy). }
split;[|split;[change(FLOOKUP(globals out)(strlit "scratch_ptr")=Some(ValWord tp));rewrite Gm;exact Sx|exact(eq_trans(Keep addr Protect)Ax)]].
apply(YfLK x _ ev rec);[| |exact Bx].
- intros key _;destruct En as(vs&_&Found&_).
assert(Sig:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Sig Found)as ->;change(FLOOKUP(globals out)key=FLOOKUP(globals x)key);rewrite(YNx(set_locals ls(dec_clock x))out _ Cx Copy);reflexivity.
- intros off Fit;apply Keep;right;rewrite Yq by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
exact(proj2(proj2(YAa YPt s P T _(YoW _ _ P T YfLL C M 5)M YfLQ Special YPt temporary_heap_effects s r t(reached_root _ _) (conj Live(conj Tp eq_refl))Run Flow))).
Qed.
End RecordScope.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbM QbC0 Qav Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCK QbCG QbCJ QbCH Qcz Qbe Qcm Qr7 Qad QdI Qe8 QqL Qo0 Qae Qaf QbDm Qng Qi7 Qnz Qnt QbDp QbCL QbDq QbDr Qx6 QUX QDe QlH Qb3 Qj8 QgA Qh7 QgF QPb QbCg Qon QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F QdJ Qjp Qrs QCY QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QRi QbCR QdP QadE QeF Qe2 QbCV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QwH QbCW Qgw Qu5 QDS Qgn Qbw QJs QKI QbCO QgF QkM QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp Qah QbX Qad Qae Qaa QdB Qf4 Qkr QkD QdL Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU QhL QeY Qeo Qkf QeZ QaJ Qlu QaE Qat Qbq Qag Qj7 QkW QiV Qnr QlJ.
Import QBl Qgl Qbu ProtectedGlobal.
Import QbCP QVd QjR Qkw Qak Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg Qa8v QCY QeV QbCM QadE QN3 QbCN QJs QdP QPb QbCf QbCg QbCe QbCb QbCd QkM QgF QtM QEo Qoy QMU QtZ QBo Qnt QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk QbCl Qo2 QQx.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QyK QlH QbBs Qd8 QbC6 QbC3.
Import QbC7 QbCI QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.
Import Parameters.
Import QT QN QJ Qap QZ QbC9 QU QdX QdI Qo0 QhP QqB QbM QdH QaF QQ Qbz QcA.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV.


Import QbBn QTS QbBq QbBr QbBs Qmz QbBt QbBx QbBy QbBz QbC1 Qh2 QOU QbM QbC0 Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qel Qa2 QjD Qi7 Qnz Qo0 QdI QbCq QbCF QQO Qx6 QUX QDe QlH Qii QbCI QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m.
Import SourceSemantics.
Import Qi7 QbCr QqB QbCs QbCt QbCu QTj.
Import list.
Import alist.
Import extra.
Local Opaque Yi guestAst evaluate dispatcher.

Import QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m.
Import SourceSemantics.
Import Qi7 QbDa QpA QCd QUM Qpz QbEJ QbEK Qau Qan Qcb.
Local Opaque Yi guestAst evaluate dispatcher.
 
Theorem YfYC input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 32)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Yad a ev ->Y8 a ->
evaluate(YA,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YQv input ctxt s0 k a D Root)as(bsg&Bg&Fbs);rewrite Bs in Bg;injection Bg as<-.
assert(Rdy:Y24 a).
{ split;[|intros h H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;lia].
apply(YG6 start a YA(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)));
[unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity|vm_compute;reflexivity|exact Root]. }
destruct(YfY9 input ctxt s0 k a out ev rec l D Root Fetch M Fe Gap Low Buf Arena(conj Sx(conj Pl L88))Rdy Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfYA input ctxt s0 k a out ev rec hp D Root Fetch M Fe Low Gap Sx Buf Arena Hp Rdy Call)as(_&Keys&Wint).
pose proof(proj2(YfYB input ctxt s0 k a out ev rec D Root Fetch M Fe Gap Low Sx Buf Arena Rdy Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->
w2n bs+72<=w2n x/\w2n x+8<=w2n hp).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBF a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeK a ev rec Act)|exact(YeK a p r(Tl p r I))]).
destruct(YGR a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
apply(YR5 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJo a ev rec hp x(YeK a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x ltac:(lia)S2).
+pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNZ ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YQi ->Ylw(w2n ev+i)8 x).
{ intros i I;unfold Ylw;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfY8 input ctxt s0 k a out ev rec x D Root Fetch M Fe Gap Low Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Rdy Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x ltac:(lia)S2).
Qed.

Theorem YfYD input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 32)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yad a ev ->Y8 a ->
evaluate(YA,a)=(None,out) ->
(exists P,Y7 a bs tx msg fence first P/\P(n2w 88)(w2n bs+80-88)) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Call(P&Rp&Pfx)C.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YQv input ctxt s0 k a D Root)as(bsg&Bg&Fbs);rewrite Bs in Bg;injection Bg as<-.
assert(Rdy:Y24 a).
{ split;[|intros h H;unfold Yo in H,Hp0;rewrite Hp0 in H;injection H as<-;lia].
apply(YG6 start a YA(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)));
[unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity|vm_compute;reflexivity|exact Root]. }
destruct(YfYA input ctxt s0 k a out ev rec hp0 D Root Fetch M Fe Low Gap Sx Buf Arena Hp0 Rdy Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yz)as Hl;change(w2n Yz)with scratchStart in Hl;lia).
apply(YfNt a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfUD a out bs tx msg fence first owns P(w2n YG)Ro Rp Pfx Fbs);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|].
intros hp Hp x X Y;unfold Yo in Hp,Hp0;rewrite Hp0 in Hp;injection Hp as<-;exact(Wint x X Y).
- exact(proj2(YfYB input ctxt s0 k a out ev rec D Root Fetch M Fe Gap Low Sx Buf Arena Rdy Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i YQi ->Ylw(w2n ev+i)8 x).
{ intros i I;unfold Ylw;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfY8 input ctxt s0 k a out ev rec x D Root Fetch M Fe Gap Low Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj Ba eq_refl))Rdy Call).
- exact C.
Qed.


 
End QbEL.

Module QWI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.

Import QdH QQC QSo Qmw QdX QUU QU7 QSy QVb QSp QAC Qi8 Qjv Qqi.

Import QPs QpU QBl Qad4 QGi Qgl.

Import QkM QbA9 Q5f QGK.








Import QBo QGQ Qzm Qrb QwR QbI QaG Qce QnO QBk QbZ Qbn Qb4 QNm QA5 Qkn Qd9 QJp QLg QkA QcO Qau Qa4 Qcm Qbe QHT QO6 QN4 Qym QtZ Qkw QqE QJg Qtn QPM QbAA Qaql QCs Qgy Qd3.

Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq Qep QaL QJ Qac.
Import QkF QaA QcW Qbp Qah ProtectedGlobal QbX Qae.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ Qaqc QHS QwY Qcg Qqm QtM Qro Qbz.

Import Qbc QN2 QaS Qad Qb3.

Import QU8 QaX Qc4 Qj8 Qfb QAf QcZ.

Import QjZ QoN QfN QwG QiP Qkm Qaq QRN QbP Qet.

Import QbDP QFh QkN QgA Qav QbY Qba Qh7 Qqx QbB Qcz Qai QG Qaa Qaj QQ QaE Qzg QeN QqG.
Import SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Definition Yvh {F}(start s:state 64 F)bs tx msg fence first:=Yuw start s/\
forall ev rec tail,YaK s ev rec tail ->Ycp s bs tx msg fence first((ev,rec)::tail).

Lemma YfYE {F}(start s:state 64 F)bs tx msg fence first:
Yvh start s bs tx msg fence first ->Yvh start(dec_clock s)bs tx msg fence first.
Proof.
intros(P&C);split;[exact(YfSx start s P)|].
intros ev rec tail(E&R&Ch).
apply(Yko s(dec_clock s)_ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl).
exact(C ev rec tail(conj E(conj R(Yip(dec_clock s)s ev rec _ eq_refl Ch)))).
Qed.

 



Import Q3k Qbn QiN Qcg QcZ Qc4 Qpd Qb8 QbM QIg QUL.
 



Import QkN QYE QJN Qb3 QoN.
 



Import QAt Qh7 QFh QaX Qet Qav Qj8.
 
Theorem YfYF {F}(start s t:state 64 F)k bs tx msg fence first:
mapped s ->Yvh start s bs tx msg fence first ->Y8 s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some k ->
(YfFp s t k ->Yvh start t bs tx msg fence first) ->Yvh start t bs tx msg fence first.
Proof.
intros M(P&CR)Arena Run Work Rest.
split;[exact(YfSy start s t k M P Arena Run Work(fun O=>proj1(Rest O)))|].
pose proof P as(B&X).
pose proof B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(CR ev rec tail(conj Ev(conj Cur Spill)))as Cs.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YfFq s t ev rec k M Fr Gap Live Arena Run Work)as[Other|(Next&Keep)];[exact(proj2(Rest Other))|].
destruct(YUV start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Keep)as(Sp&_).
destruct(YnJ s t k(proj1 M)Run Work)as[Finish|(pc&u&b&j&Pc&Fetch&Call&Grade&End&Cost)];
[exact(proj2(Rest(or_introl Finish)))|].
destruct(YpZ(w2n b))eqn:Cb;[|exact(proj2(Rest(or_intror(ex_intro _ pc(ex_intro _ b(conj Pc(conj Fetch Cb)))))))].
set(en:=Ybm(Ya5 s)pc)in*.
pose proof Arena as(hp&fp&sp& (Hp&_) &_&Hi&_).
assert(Men:mapped en)by exact M.
assert(Xen:xinv ev rec tail l en)by exact(Yhg s en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Cen:Ycp en bs tx msg fence first((ev,rec)::tail))by exact(Yko s en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl Cs).
pose proof(YfMh en u root stack ev rec tail l hp b bs tx msg fence first Cb Fetch Men Nest Hp Hi Xen Call Cen)as Cu.
assert(Ct:Ycp t bs tx msg fence first((ev,rec)::tail))
by exact(Yko u t _ _ _ _ _ _(f_equal(@memory 64 F)End)(f_equal(@globals 64 F)End)(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)Cu).
intros ev' rec' tail'(E&R&C).
pose proof(proj1 Next)as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(Yls t ev rec _ Sp _ C)as Eq;injection Eq as<-.
exact Ct.
Qed.

 



Import QgF QxX QSN.
 



Import QAf QbDP QgA QbDX.
 
Theorem YfYG {F}(start s t:state 64 F)ev rec tail l bs tx msg fence first:
Yvh start s bs tx msg fence first ->YaK s ev rec tail ->clock t<=clock s ->
Yeb s t ev rec ->xinv ev rec tail l t ->Ycp t bs tx msg fence first((ev,rec)::tail) ->
Yvh start t bs tx msg fence first.
Proof.
intros((B&X) &CR)Cs Time Obs Xt Ct.
pose proof B as(ev0&rec0&tail0&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof Cs as(E&R&C).
destruct(proj1 Live)as(V&Cur&_);unfold YF in V;rewrite E in V;injection V as<-;rewrite R in Cur;injection Cur as<-.
pose proof(Yls s ev rec _ Spill _ C)as Eq;injection Eq as ->.
destruct(X ev rec tail Cs)as(_&Pk).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n ev+280<=w2n a ->memory t a=memory s a)by(intros a A;apply Obs;split;[right;exact A|intro Ea;subst a;rewrite R32 in A;lia]).
destruct(YUV start s t root stack ev rec tail Nest Spill Launch Time Obs)as(Sp&La).
assert(Bt:parked_banks(memory t)tail=true)by(rewrite(YfFu s t root stack ev rec tail Nest High);exact Banks).
destruct(X ev rec tail Cs)as((l0&Xs) &_).
pose proof Xs as(_&(_&Tl&_) &_).
pose proof(YfSu s t root stack ev rec tail Nest Tl Pk High)as Pt.
pose proof Xt as(St&_).
pose proof(proj1 St)as(Et&Crt&_).
assert(Ct':YaK t ev rec tail)by exact(conj Et(conj Crt Sp)).
split;[split|].
- exists ev,rec,tail,root,stack;split;[exact St|split;[exact Nest|split;[exact Sp|split;[exact La|exact Bt]]]].
- intros ev' rec' tail'(E' &R' &C').
unfold YF in Et;rewrite Et in E';injection E' as<-;rewrite Crt in R';injection R' as<-.
pose proof(Yls t ev rec _ Sp _ C')as Eq2;injection Eq2 as<-.
exact(conj(ex_intro _ l Xt)Pt).
- exact(YfTO t ev rec tail bs tx msg fence first Ct Ct').
Qed.

 



Import QPb QKI QnH Qbe.
Definition YfYH {F}(s t:state 64 F)k:=YbS s t k \/
exists pc(b:word 8),eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\
YpZ(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53.

 



Import QbDa Q4m QwH QaR QmS QIi.
Definition YfYI:list N:=[4;5;6;7;9].
Definition YfYJ {F}(s t:state 64 F)k:=YbS s t k \/
exists pc(b:word 8),eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\
YpZ(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53/\~List.In(w2n b)YfYI.



 



Import Q5m QTS.



 



Import QbDb QSk Qaz.
Definition YfYK {F}(s t:state 64 F)k:=YbS s t k \/
exists pc(b:word 8),eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\
YpZ(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53/\~List.In(w2n b)YfYI/\w2n b<>64/\w2n b<>92.

 



Import Qnt QTL QCi QbM Qav Qcz.
Definition after_mload_cases {F}(s t:state 64 F)k:=YbS s t k \/
exists pc(b:word 8),eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\
YpZ(w2n b)=false/\w2n b<>86/\w2n b<>87/\w2n b<>53/\~List.In(w2n b)YfYI/\w2n b<>64/\w2n b<>92/\w2n b<>81.

 



Import Qnz QE0 QCZ.



 






 



Import Qi7 QiR.
Definition YfYL {F}(rev:bool)(s:state 64 F):=exists pc,
eval s(Yba(strlit "ev")0)=Some pc/\eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(n2w(YKQ rev))).



 



Import Qng.





 



Import QTj.





 



Import QpA.





 



Import QbEL Qpz QUM.





 



Import QbD8 Q50 Q5t QbCv Qa2 Qac.





 
End QWI.

Module QqH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qaa.
Import Qf4 Qak QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat Qbq QkW QiV Qnr QlJ QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9 Qqx QtM QEo Qoy QdB Qkf Qeo QxW QV9 QcZ Qav Qk4 QZ Qag QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QRN QN2 QfN QiP QoN QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad Qae Qa3 QDa QGK QdL Qb3 Qcg Qd4 Qqm Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 QgA QwG QkM Q5f QeN Qkm.

Open Scope N_scope.

Import Qu1 QVx QeN QfN QaR Qbd QaW QaA Qbb QaI Qd5 Qbj.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.

Import QR3 QEo QkM QwG QPM Qet Qbw QoN QEk QbCv Q0Z Qyx.
Local Opaque Yi guestAst evaluate.

Import QbCw ProtectedGlobal Q5t QbCv Q0Z Qyx Q50 QbD8.
Import Qiw Qd8 Qav QRN Qet QwG QPM QoN QfN QbD7 QbCy Qa3 QbU QEo QCd Qo2 Qae QbJ Qaw Qjd Qel Qbg Qbw QQ QbD6 QbCx QbAJ QyK Qay Qhw Qm6 Qa2 Qbq Qag QJs Qj8 QgA Qh7 Qqx Qfb Qx6 Qi7 QDe QlH Qh2 QZ QbM QeF Qab Qaa QD8 Qng QUX QtM Qb3.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.

Import QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QeN QaE.
Local Opaque Yi guestAst evaluate dispatcher.

Import QbDF QbDJ QbDL Q0y Qkl Qx7 Qbz Qro.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma YfYM {F}(s t:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall i,List.In i[8;16;232] ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w) ->
(forall off,off<64 ->memory t(rec+n2w off)%w=memory s(rec+n2w off)%w) ->
Yay s ev rec ->Yay t ev rec.
Proof.
intros(Lo&Roof&_)Gap Kg Mev Mrec((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i)by(intros i Small;unfold Yj;apply Mev;exact Small).
assert(Gev:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev"))by(apply Kg;cbn;tauto).
assert(Gcur:FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont"))by(apply Kg;cbn;tauto).
assert(Gemp:FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty"))by(apply Kg;cbn;tauto).
assert(Gsp:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr"))by(apply Kg;cbn;tauto).
assert(Gfp:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr"))by(apply Kg;cbn;tauto).
split;[|split].
- split;[unfold YF;now rewrite Gev|split;[now rewrite Gcur|split;[unfold Ybh in*;now rewrite Gemp|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by(cbn;tauto);rewrite Gsp,Gfp;exact Facts.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(cbn;tauto)),(Upper 232 ltac:(cbn;tauto)),Gsp;exact Facts.
- destruct Packet as(ev' &rec' &E&R&Fr&Bound&G&Valid).
unfold YF in V,E;rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
exists ev,rec;unfold YF;rewrite Gev,Gcur;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yj t rec off=Yj s rec off)by(intros off Small;unfold Yj;apply Mrec;exact Small).
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Yaa in*.
change(YYh(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !K by lia.
Qed.

 
Lemma YfYN {F}(s u:state 64 F)root stack ev rec tail bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->Yt5 s ev rec tail ->
globals u=globals s ->memaddrs u=memaddrs s ->be u=be s ->
(forall a,w2n a+8<=scratchStart ->memory u a=memory s a) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall tab,Yj s p 136=panSem.Word tab ->
memory u(p+n2w 136)%w=memory s(p+n2w 136)%w/\forall i,List.In i[32;40;48;80] ->memory u(tab+n2w i)%w=memory s(tab+n2w i)%w) ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->Ycp u bs tx msg fence first((ev,rec)::tail).
Proof.
intros N Ps G Dom Be Low Five(owns&Rt&Res).
pose proof Rt as(h&_&_&_&H&Ah&Hi&_).
change(w2n Yz)with scratchStart in Hi.
exists owns;split.
- apply(YFz s u bs tx msg fence first h h owns Rt H);
[unfold Yo in*;rewrite G;exact H|exact Ah|change scratchStart with(w2n Yz)in Hi;lia|rewrite G;reflexivity|rewrite G;reflexivity|exact Dom|exact Be|].
intros a A;apply Low;lia.
- intros p r I b len Seg.
pose proof Ps as(Act&Tl&_).
assert(Pk:Yct s p r)by(destruct I as[E|I];[injection E as<- <-;exact Act|exact(Tl p r I)]).
destruct Pk as(tab&keys&nodes&ord&cap&size&stride&P136&_).
destruct(Five p r I tab P136)as(K136&Kh).
exact(Res p r I b len(YBJ s u p tab b len P136 K136 Kh Seg)).
Qed.


Import QbDK QbU QaG QaK QFZ Qa62 Qa3 Qbn QcA Qe2 QeF Qpm QbDI Qrj QqM Q0Z QJs.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma YfYO {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,List.In i Yjv ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
xinv ev rec tail l s ->Ycp s bs tx msg fence first((ev,rec)::tail) ->Yeb o s ev rec ->
xinv ev rec tail l t/\Ycp t bs tx msg fence first((ev,rec)::tail) /\Yeb o t ev rec.
Proof.
intros N Gl Dom Be Keep(Sx&Px&Plx&L88)Cs Os.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcD s ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a).
{ intros a A;apply Keep;intros i I E;subst a.
assert(Ii:i<=216)by(cbn in I;intuition lia).
destruct A as[A|[A|(j&J&E)]];[rewrite Off in A by lia;lia|rewrite Off in A by lia;lia|].
apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in J;intuition lia);cbn in I,J;intuition lia. }
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Xt:xinv ev rec tail l t).
{ split;[|split].
- apply(YfYM s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in*;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- destruct(YQL s ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&_).
apply(YR5 s t root stack ev rec tail hp N Px Hp Dom).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a A;apply Kp.
destruct(YfAo s ev rec hp a(YeK s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];
[left;lia|left;exact(proj2 X)|right;right;exists 88;split;[cbn;tauto|reflexivity]|right;right;exists 136;split;[cbn;tauto|reflexivity]].
+intros a A;apply Kp;right;left;exact A.
+intros pp q b len In Rs a Cw.
destruct(YGR s pp q b len a(YeK s pp q(Tl pp q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yz)with scratchStart in Hb.
apply Kp;left;lia.
- split;[intros b0 c0 B0 C0;apply Plx;unfold Yj in*;[rewrite<-(Kp(ev+n2w 8)%w ltac:(right;right;exists 8;split;[cbn;tauto|reflexivity]));exact B0|rewrite<-(Kp(ev+n2w 232)%w ltac:(right;right;exists 232;split;[cbn;tauto|reflexivity]));exact C0]|].
unfold Yj in*;rewrite(Kp(ev+n2w 88)%w ltac:(right;right;exists 88;split;[cbn;tauto|reflexivity]));exact L88. }
split;[exact Xt|split].
- apply(YfYN s t root stack ev rec tail bs tx msg fence first N Px Gl Dom Be);[intros a A;apply Kp;left;lia| |exact Cs].
intros pp q I tab T.
destruct I as[E|I].
+injection E as E1 E2;subst pp q.
pose proof Px as(Act&_).
pose proof Act as(tab0&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
rewrite T in P136;injection P136 as<-.
pose proof Order as(O1&O2&O3&O4&O5).
split;[apply Kp;right;right;exists 136;split;[cbn;tauto|reflexivity]|].
intros i Ii;apply Kp;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+destruct(Ylv _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof Px as(_&Tl&_).
pose proof(YeK s pp q(Tl pp q I))as(tq&ok&on&oo&oc&sz&st&Q136&_&Oq&_&Rq&_).
rewrite T in Q136;injection Q136 as<-.
pose proof Oq as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roofq&_);change scratchEnd with 2965299200 in Roofq.
split;[apply Kp;right;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply Kp;right;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off&L& ->)|Hi] &_);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.


Import Qbh Qj8.
Local Opaque Yi guestAst evaluate dispatcher.
Definition rj_inv {F}(o:state 64 F)ev rec tail l bs tx msg fence first(x:state 64 F):=
xinv ev rec tail l x/\Ycp x bs tx msg fence first((ev,rec)::tail) /\Yeb o x ev rec.

Lemma YTE {F}(o x y:state 64 F)root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
rj_inv o ev rec tail l bs tx msg fence first x ->rj_inv o ev rec tail l bs tx msg fence first y.
Proof.
intros N E D B(Lx&Cx&Ox);split;[exact(Yhg x y root stack ev rec tail l N E D Lx)|split].
- exact(Yko x y _ _ _ _ _ _(f_equal fst E)(f_equal snd E)D B Cx).
- intros a A;rewrite(f_equal fst E:memory y=memory x);exact(Ox a A).
Qed.

Lemma YfYP {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first a e:
Yvn Yjv a e=true ->nested_frames root stack((ev,rec)::tail) ->
rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(panLang.Store a e,s)=(None,t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros Safe N(Lx&Cx&Ox)Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YAb _ _ _ s ev dst v Safe(proj1(proj1(proj1 Lx)))A V)as(i&scalar&In& -> & ->).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(YfYO s t o root stack ev rec tail l bs tx msg fence first N(proj2(Ybj _ _ _ _ Run))D B
(fun addr Away=>proj2(proj2(YbH _ _ _ _ _ _ A V Run))addr(Away i In))Lx Cx Ox).
Qed.

Lemma YfYQ {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:
mapped s ->nested_frames root stack((ev,rec)::tail) ->
rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(Ypu,s)=(None,t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N(Lx&Cx&Ox)Run;pose proof(proj1(proj1(proj1 Lx)))as Ev.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbG k _(Ybx k 3)(Ypu)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(YfYO s t o root stack ev rec tail l bs tx msg fence first N Gl D B);[|exact Lx|exact Cx|exact Ox].
rewrite evaluate_eqn in Run;cbn[Ypu evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as<-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YVp s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out&z&Call& ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Ycf s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia||reflexivity. }
pose proof(Yay5 entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybp entry ev 64)(Ybp entry ev 72)(Ybp entry ev 192)Call)as(_&_&_&Other).
intros addr Away;apply Other;apply Away;cbn[Yjv List.In];auto 8.
Qed.

Lemma YfYR {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first r:
mapped s ->nested_frames root stack((ev,rec)::tail) ->
rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(YIG,s)=(r,t) ->YaW r ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Qs Run Flow.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
set(Q:=rj_inv o ev rec tail l bs tx msg fence first).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E D B;exact(YTE o x y root stack ev rec tail l bs tx msg fence first N E D B)).
assert(Calls:forall site f args,YcH f=true ->YN site f args ->YcE YIG s Q site f args).
{ intros site f args Se Here x p ls rt r0 z At(Lx&Cx&Ox)Enter Body Fl.
destruct(YfIp YIG s root stack ev rec tail l bs tx msg fence first M N site f args Se Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Yj7 YIG s o ev rec site f args M Fr Gap Se Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
exact(Yup YIG s Q Transfer _(YoW YIG s Q Transfer YcH Calls M 2)M YIG reject_push_effect s r t(reached_root _ _)Qs Run Flow).
Qed.


Import QaB.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfYS {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first rv:
mapped s ->nested_frames root stack((ev,rec)::tail) ->
rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(YPE,s)=(Some(panSem.Return rv),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Is Run;rewrite reject_refund_shape in Run.
destruct(YaD(Yux 64 "gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaD(Yux 72 "reservoir")_ _ _ _ eq_refl Rest)as(v&B&End).
destruct(YaD Ypu _ _ _ _ eq_refl End)as(w&Cond&Push).
pose proof(YfYP s u o root stack ev rec tail l bs tx msg fence first(Yfn(strlit "ev")64)(Op Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl N Is A)as Iu.
pose proof(YfYP u v o root stack ev rec tail l bs tx msg fence first(Yfn(strlit "ev")72)(Op Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl N Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(YfYQ v w o root stack ev rec tail l bs tx msg fence first Mv N Iv Cond)as Iw.
exact(YfYR w t o root stack ev rec tail l bs tx msg fence first _(YQ _ _ _ _ Cond Mv)N Iw Push Logic.I).
Qed.

 
Theorem YfYT {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first flag:
mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycp s bs tx msg fence first((ev,rec)::tail) ->
evaluate(Ybn,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros M N Lx Cs Run Reject.
pose proof(proj1(proj1 Lx))as(Ev&Cur& (empty&Empty) &Placed).
destruct(YfSa s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero&u&last&At&Branch&End&Gl&Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:rj_inv s ev rec tail l bs tx msg fence first u).
{ apply(YfYO s u s root stack ev rec tail l bs tx msg fence first N Gl);
[now rewrite(proj2 Mu),(proj2 M)|exact(Qbh.reached_byte_order _ _ _ _ At)| |exact Lx|exact Cs|intros a _;reflexivity].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjv List.In]in*;tauto. }
pose proof(YfYS u last s root stack ev rec tail l bs tx msg fence first flag Mu N Iu Branch)as Il.
apply(YTE s last t root stack ev rec tail l bs tx msg fence first N);
[unfold Yy;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity
|exact(f_equal(@memaddrs 64 F)End)|exact(f_equal(@be 64 F)End)|exact Il].
Qed.


 
Lemma Ytc {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first stmt fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(stmt,s)=(r,t) ->YaW r ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros Check M N Qs Run Flow.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
set(Q:=rj_inv o ev rec tail l bs tx msg fence first).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E D B;exact(YTE o x y root stack ev rec tail l bs tx msg fence first N E D B)).
assert(Calls:forall site f args,YcH f=true ->YN site f args ->YcE stmt s Q site f args).
{ intros site f args Se Here x p ls rt r0 z At(Lx&Cx&Ox)Enter Body Fl.
destruct(YfIp stmt s root stack ev rec tail l bs tx msg fence first M N site f args Se Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Yj7 stmt s o ev rec site f args M Fr Gap Se Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
exact(Yup stmt s Q Transfer _(YoW stmt s Q Transfer YcH Calls M fuel)M stmt Check s r t(reached_root _ _)Qs Run Flow).
Qed.


Import Qyx Qd8 Qav QbM QyK QjE Qk5 Qon QhY Qkd Qbg Qe8 Qkw Qx6 Qi7 QbU QeF Qbw QaK Qbc QhP Qo2 Qh2 Qa2.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YfYU {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->
xinv ev rec tail l s ->Ycp s bs tx msg fence first((ev,rec)::tail) ->Yeb o s ev rec ->
xinv ev rec tail l t/\Ycp t bs tx msg fence first((ev,rec)::tail) /\Yeb o t ev rec.
Proof.
intros N Gl Dom Be Kp(Sx&Px&Plx&L88)Cs Os.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcD s ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Xt:xinv ev rec tail l t).
{ split;[|split].
- apply(YfYM s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in*;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- destruct(YQL s ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&_).
apply(YR5 s t root stack ev rec tail hp N Px Hp Dom).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a A;apply Kp.
destruct(YfAo s ev rec hp a(YeK s ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];
[left;lia|left;exact(proj2 X)|right;right;exists 88;split;[cbn;tauto|reflexivity]|right;right;exists 136;split;[cbn;tauto|reflexivity]].
+intros a A;apply Kp;right;left;exact A.
+intros pp q b len In Rs a Cw.
destruct(YGR s pp q b len a(YeK s pp q(Tl pp q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yz)with scratchStart in Hb.
apply Kp;left;lia.
- split;[intros b0 c0 B0 C0;apply Plx;unfold Yj in*;[rewrite<-(Kp(ev+n2w 8)%w ltac:(right;right;exists 8;split;[cbn;tauto|reflexivity]));exact B0|rewrite<-(Kp(ev+n2w 232)%w ltac:(right;right;exists 232;split;[cbn;tauto|reflexivity]));exact C0]|].
unfold Yj in*;rewrite(Kp(ev+n2w 88)%w ltac:(right;right;exists 88;split;[cbn;tauto|reflexivity]));exact L88. }
split;[exact Xt|split].
- apply(YfYN s t root stack ev rec tail bs tx msg fence first N Px Gl Dom Be);[intros a A;apply Kp;left;lia| |exact Cs].
intros pp q I tab T.
destruct I as[E|I].
+injection E as E1 E2;subst pp q.
pose proof Px as(Act&_).
pose proof Act as(tab0&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
rewrite T in P136;injection P136 as<-.
pose proof Order as(O1&O2&O3&O4&O5).
split;[apply Kp;right;right;exists 136;split;[cbn;tauto|reflexivity]|].
intros i Ii;apply Kp;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+destruct(Ylv _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof Px as(_&Tl&_).
pose proof(YeK s pp q(Tl pp q I))as(tq&ok&on&oo&oc&sz&st&Q136&_&Oq&_&Rq&_).
rewrite T in Q136;injection Q136 as<-.
pose proof Oq as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roofq&_);change scratchEnd with 2965299200 in Roofq.
split;[apply Kp;right;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply Kp;right;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off&L& ->)|Hi] &_);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.

Definition rjb {F}(o:state 64 F)ev rec tail l bs tx msg fence first(x:state 64 F):=
rj_inv o ev rec tail l bs tx msg fence first x/\Yad x ev/\Y8 x.

Lemma YfYV {F}(o x y:state 64 F)root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
rjb o ev rec tail l bs tx msg fence first x ->rjb o ev rec tail l bs tx msg fence first y.
Proof.
intros N E D B(Ix&Bf&Ba);split;[exact(YTE o x y root stack ev rec tail l bs tx msg fence first N E D B Ix)|split].
- exact(Yen x y ev E Bf).
- unfold Y8,YaL in*;rewrite(f_equal snd E:globals y=globals x);exact Ba.
Qed.

Lemma YfYW {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->
rjb o ev rec tail l bs tx msg fence first s ->rjb o ev rec tail l bs tx msg fence first t.
Proof.
intros N Gl D B Kp((Lx&Cx&Ox) &Bf&Ba).
destruct(YfYU s t o root stack ev rec tail l bs tx msg fence first N Gl D B Kp Lx Cx Ox)as(Lt&Ct&Ot).
split;[exact(conj Lt(conj Ct Ot))|split].
- apply(YiL s t ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yj;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
- unfold Y8,YaL in*;rewrite Gl;exact Ba.
Qed.

Lemma YfYX {F}(x z o:state 64 F)root stack ev rec tail l bs tx msg fence first a e r:
Yvn[72;184]a e=true ->nested_frames root stack((ev,rec)::tail) ->
rjb o ev rec tail l bs tx msg fence first x ->evaluate(panLang.Store a e,x)=(r,z) ->YaW r ->rjb o ev rec tail l bs tx msg fence first z.
Proof.
intros Sq N Ix Run Flow.
pose proof Ix as((Lx&_) &_);pose proof(proj1(proj1(proj1 Lx)))as Ev.
destruct(YaM _ _ _ N)as((Fe&_) &_).
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B0&_).
apply(YfYW x z o root stack ev rec tail l bs tx msg fence first N(proj2(Ybj _ _ _ _ Run))D B0);[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j&J&E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia
|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.

Lemma YfYY {F}(start x z o:state 64 F)site root stack ev rec tail l bs tx msg fence first args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->
nested_frames root stack((ev,rec)::tail) ->rjb o ev rec tail l bs tx msg fence first x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
rjb o ev rec tail l bs tx msg fence first z.
Proof.
intros Cs Root Here Mx N((Lx&Cx&Ox) &Bf&Ba)Enter Body Fl.
destruct(YfQh start x site root stack ev rec tail l bs tx msg fence first Cs Root Mx N site args Here x p ls rt r z(reached_root _ _)(conj(conj Lx Cx)(conj Bf Ba))Enter Body Fl)as((Lz&Cz) &Bz&Az).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fe Gap Ba Bf(proj1 Lx)Arg Small Body)as(_&_&_&_&Hz&_).
split;[split;[exact Lz|split;[exact Cz|]]|exact(conj Bz Az)].
intros a A;rewrite(Hz a);[exact(Ox a A)|..].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(YcD x ev rec(proj1 Lx));lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

 
Definition Ywq f:=YHp f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2") ||
bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked") ||Ydr YhW f.
Definition Ypt(p:prog 64):=match p with panLang.Store a e=>Yvn[72;184]a e|_=>false end.
Example launch_prefix_checked:
Yj3 Ypt(effect_function Ywq 5)(YdK(Yh guestFn_op_staticcall))=true/\
Yj3 Ypt(effect_function Ywq 5)(YdK(Yh guestFn_op_delegatecall))=true.
Proof. vm_compute;split;reflexivity. Qed.
Example launch_readers:forallb(arithmetic_reader 5)YcNT=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem YfYZ {F}(start e y o:state 64 F)f0 root stack ev rec tail l bs tx msg fence first r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
nested_frames root stack((ev,rec)::tail) ->
(forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjb o ev rec tail l bs tx msg fence first)site f args) ->
rjb o ev rec tail l bs tx msg fence first e ->evaluate(YdK(Yh f0),e)=(r,y) ->YaW r ->
rjb o ev rec tail l bs tx msg fence first y.
Proof.
intros Kind Cs Root M N Writers Ie Run Flow.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(Q:=rjb o ev rec tail l bs tx msg fence first).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E D B;exact(YfYV o x z root stack ev rec tail l bs tx msg fence first N E D B)).
assert(Check:Yj3 Ypt(effect_function Ywq 5)(YdK(Yh f0))=true)
by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(YAa _ e Q T _(YoW _ _ Q T Ywq _ M 5)M Ypt _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Lx&Cx&Ox) &Bf&Ba).
pose proof(proj1(proj1(proj1 Lx)))as Ev.
unfold Ywq in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
destruct(YfIp _ e root stack ev rec tail l bs tx msg fence first M N site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Yj7 _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
destruct(Yvs _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj(proj1 Lx)(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj(conj Lz(conj Cz Oz))(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
destruct(YfIp _ e root stack ev rec tail l bs tx msg fence first M N site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Yj7 _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
destruct(Yvs _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj(proj1 Lx)(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj(conj Lz(conj Cz Oz))(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(YfYW x z o root stack ev rec tail l bs tx msg fence first N Gl D B0);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Wr Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgI Yg6 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YfYY start x z o site' root stack ev rec tail l bs tx msg fence first args p ls rt r0 Cs Root' Here' Mx N Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YfYX x z o root stack ev rec tail l bs tx msg fence first _ _ r0 Sp N Ix Body Fl).
Qed.


Import Q7S QDW QaN QoU.

Local Opaque Yi guestAst evaluate dispatcher.
 
Theorem YfYa {F}(start e t:state 64 F)f0 root stack ev rec tail l bs tx msg fence first ret:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
nested_frames root stack((ev,rec)::tail) ->
(forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjb e ev rec tail l bs tx msg fence first)site f args) ->
xinv ev rec tail l e ->Ycp e bs tx msg fence first((ev,rec)::tail) ->Yad e ev ->Y8 e ->
evaluate(Yh f0,e)=(Some(panSem.Return ret),t) ->
exists en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en/\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl7 en/\
rjb e ev rec tail l bs tx msg fence first en/\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
(flag<>ValWord(n2w 1) ->rj_inv e ev rec tail l bs tx msg fence first t).
Proof.
intros Kind Cs Root M N Writers Lx Cx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Ykw(Yh f0))=fst(Ykw(Yot op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target Yg6[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yh f0)))QDW.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct(YfSm op _ e t ret Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&Inner&Call&Qg&One&Fp&Mp&Tail&End).
assert(Ie:rjb e ev rec tail l bs tx msg fence first e)by(split;[split;[exact Lx|split;[exact Cx|intros a _;reflexivity]]|exact(conj Bf Ba)]).
pose proof(YfYZ start e pre e f0 root stack ev rec tail l bs tx msg fence first None Kind Cs Root M N Writers Ie Pre Logic.I)as Ipre.
assert(Ien:rjb e ev rec tail l bs tx msg fence first en).
{ apply(YfYV e pre en root stack ev rec tail l bs tx msg fence first N(eq_sym Data));
[rewrite(Qbi.YbD _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Pre));reflexivity
|rewrite(Qbh.reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Pre))));reflexivity|exact Ipre]. }
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact One|]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Len&Cen&Oen) &_).
destruct(YfYT en mid root stack ev rec tail l bs tx msg fence first flag Men N Len Cen Call Rej)as(_&Lm&Cm&Om).
assert(Im:rj_inv e ev rec tail l bs tx msg fence first mid)by(split;[exact Lm|split;[exact Cm|intros a A;rewrite(Om a A);exact(Oen a A)]]).
assert(Ipost:rj_inv e ev rec tail l bs tx msg fence first post).
{ apply(YTE e mid post root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 F)Fp)|exact(f_equal(@be 64 F)Fp)|exact Im].
unfold Yy;rewrite(f_equal(@memory 64 F)Fp:memory post=memory mid),(f_equal(@globals 64 F)Fp:globals post=globals mid);reflexivity. }
pose proof(Ytc post fin e root stack ev rec tail l bs tx msg fence first QDW.after_started 1 _ started_tail_checked Mp N Ipost Tail Logic.I)as Ifin.
apply(YTE e fin t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 F)End)|exact(f_equal(@be 64 F)End)|exact Ifin].
unfold Yy;rewrite(f_equal(@memory 64 F)End:memory t=memory fin),(f_equal(@globals 64 F)End:globals t=globals fin);reflexivity.
Qed.


Import QbDM QeN QbDC QkM.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qe8.
Local Example refund_quiet_r:evm_free YeH Ypu=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma YfYb {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first rv:
mapped s ->nested_frames root stack((ev,rec)::tail) ->
rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(YPE,s)=(Some(Exception evm_tag rv),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Is Run;rewrite reject_refund_shape in Run.
destruct(YFx(Yux 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YFx(Yux 72 "reservoir")_ u t rv(proj1(YQ _ _ _ _ A M))eq_refl Rest)as(v&B&End).
destruct(YFx Ypu _ v t rv(proj1(YQ _ _ _ _ B(YQ _ _ _ _ A M)))refund_quiet_r End)as(w&Cond&Push).
pose proof(YfYP s u o root stack ev rec tail l bs tx msg fence first(Yfn(strlit "ev")64)(Op Add[Yba(strlit "ev")64;Var Local(strlit "gas")])eq_refl N Is A)as Iu.
pose proof(YfYP u v o root stack ev rec tail l bs tx msg fence first(Yfn(strlit "ev")72)(Op Add[Yba(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl N Iu B)as Iv.
pose proof(YQ _ _ _ _ B(YQ _ _ _ _ A M))as Mv.
pose proof(YfYQ v w o root stack ev rec tail l bs tx msg fence first Mv N Iv Cond)as Iw.
exact(YfYR w t o root stack ev rec tail l bs tx msg fence first _(YQ _ _ _ _ Cond Mv)N Iw Push eq_refl).
Qed.

 
Lemma YfYc {F}(x y o:state 64 F)root stack ev rec tail l bs tx msg fence first fp sp m:
nested_frames root stack((ev,rec)::tail) ->Y8 x ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n m ->w2n m<=w2n sp ->w2n sp<=w2n rec ->
globals y=globals x|+ (strlit "scratch_ptr",ValWord m) ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory y a=memory x a) ->
rj_inv o ev rec tail l bs tx msg fence first x ->rj_inv o ev rec tail l bs tx msg fence first y.
Proof.
intros N Ga Fp Sp Lo Hi SpR G D B Keep((Sx&Px&Pl&L88) &Cx&Ox).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Ga as(hp&fp' &sp' & (Hpg&Fpg&Spg) & (HpLo&HpHi&FpLo&FS&SpHi&_)).
rewrite Fp in Fpg;injection Fpg as<-;rewrite Sp in Spg;injection Spg as<-.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ro:forall i,i<64 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hk:forall a,w2n sp<=w2n a ->memory y a=memory x a)by(intros a A;apply Keep;right;exact A).
assert(Kev:forall i,i<=232 ->memory y(ev+n2w i)%w=memory x(ev+n2w i)%w)by(intros i I;apply Hk;rewrite Off by lia;lia).
assert(Krec:forall i,i<64 ->memory y(rec+n2w i)%w=memory x(rec+n2w i)%w)by(intros i I;apply Hk;rewrite Ro by lia;lia).
assert(Gk:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
assert(Sm:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord m)).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity]. }
pose proof Sx as((E&Cur&Em&Plc) &Bk&Rc).
assert(Ev':YF y ev)by(unfold YF in*;rewrite Gk by discriminate;exact E).
assert(Cur':FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gk by discriminate;exact Cur).
assert(Xs:Yay y ev rec).
{ split;[split;[exact Ev'|split;[exact Cur'|split;[unfold Ybh in*;rewrite Gk by discriminate;exact Em|]]]|split].
- destruct Plc as(b&h&c&fp2&top&Bb&H&C&Size&Limit&Floor&Fit&Top&Fpp&Lo2&Order&End).
rewrite Fp in Fpp;injection Fpp as<-.
exists b,h,c,fp,m;unfold Yj in*;rewrite !Kev by lia;rewrite(Gk(strlit "frame_mem_ptr"))by discriminate;rewrite Sm.
repeat split;try assumption;try reflexivity;lia.
- destruct Bk as(base&cap&top' &B8&C232&T&TR&Side).
exists base,cap,m;unfold Yj in*;rewrite !Kev by lia;repeat split;try assumption;lia.
- destruct Rc as(e' &r' &A&C&Fe&Lr&Gr&V).
unfold YF in A,E;rewrite E in A;injection A as<-;rewrite Cur in C;injection C as<-.
exists ev,rec;split;[exact Ev'|split;[exact Cur'|split;[exact Fe|split;[exact Lr|split;[exact Gr|]]]]].
destruct V as[V|V];[left;unfold Yj in*;rewrite Krec by lia;exact V|right;unfold Yaa in*;rewrite !Krec by lia;exact V]. }
assert(Hpx:Yo x hp)by exact Hpg.
assert(Grow:forall low,YaJ low(globals x) ->YaJ low(globals y)).
{ intros low(h&H&L);exists h;split;[rewrite Gk by discriminate;exact H|exact L]. }
pose proof Px as(Act&Tl&_).
assert(Own:forall a,Yec x ev a ->memory y a=memory x a).
{ intros a A;destruct(YfAo x ev rec hp a(YeK x ev rec Act)Fr Hpx A)as[X|[X|[-> | ->]]];
[apply Keep;left;lia|apply Hk;lia|apply Kev;lia|apply Kev;lia]. }
split;[split;[exact Xs|split;[|split]]|split].
- apply(YR5 x y root stack ev rec tail hp N Px Hpx D Grow Own).
+intros a A;apply Hk;lia.
+intros pp q b len In Rs a Cw.
destruct(YGR x pp q b len a(YeK x pp q(Tl pp q In))Rs Cw)as(h&_&Lo3&Hb).
change(w2n Yz)with scratchStart in Hb.
apply Keep;left;lia.
- intros b0 c0 B0 C0;apply Pl;unfold Yj in*;[rewrite<-(Kev 8 ltac:(lia));exact B0|rewrite<-(Kev 232 ltac:(lia));exact C0].
- unfold Yj in*;rewrite(Kev 88 ltac:(lia));exact L88.
- apply(YfIc x y bs tx msg fence first _ Cx);[|exact D|exact B| |intros a A;apply Keep;left;lia|].
+intros p r[E0|I];[injection E0 as<- <-;exact Act|exact(Tl p r I)].
+intros k I;apply Gk;intro E0;subst k;vm_compute in I;intuition discriminate.
+intros p r I a A;apply Keep.
destruct(YfA8 x p r hp(YeK x p r(ltac:(destruct I as[E0|I];[injection E0 as<- <-;exact Act|exact(Tl p r I)])))Hpx
ltac:(destruct I as[E0|I];[injection E0 as<- <-;exact Fr|exact(proj2(Ylv _ _ _ _ _ N p r I))])a A)as[L3|H3];[left;lia|right].
destruct I as[E0|I];[injection E0 as E1 E2;subst p r;lia|pose proof(proj1(Ylv _ _ _ _ _ N p r I));lia].
- intros a A;rewrite Hk;[exact(Ox a A)|].
destruct A as([(off&L& ->)|Hh] &_);[rewrite Ro by lia;lia|lia].
Qed.

Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QbDN QdX QRT Qjs Qwe Qe8 QbDO QjP Qbh Qpm QDx Qd8.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma YfYd {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first err:
mapped s ->nested_frames root stack((ev,rec)::tail) ->Y8 s ->child_arena s rec ->
rj_inv o ev rec tail l bs tx msg fence first s ->
evaluate(snd YxF,s)=(Some(Exception evm_tag err),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Ga Ar Is Run.
assert(Tr:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->rj_inv o ev rec tail l bs tx msg fence first x ->rj_inv o ev rec tail l bs tx msg fence first y)
by(intros x y E D B;exact(YTE o x y root stack ev rec tail l bs tx msg fence first N E D B)).
destruct(YDo _ _ _ QCg.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(v&last&Path&Here&Bind)].
{ destruct(evaluate_invariants _ _ _ _ Early)as(D&_&B&_).
exact(Tr s t(Yf5 _(@Yd53 F)_ child_prefix_is_read_only s t _(proj1 M)Early)D B Is). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(w&Prefix&Data).
pose proof(Yf5 _(@Yd53 F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep0.
pose proof(path_mapped _ _ _ _ M Here)as Mv.
assert(MGv:Yy v=Yy s)by exact(eq_trans(eq_sym Data)Keep0).
assert(Iv:rj_inv o ev rec tail l bs tx msg fence first v).
{ apply(Tr s v MGv);[rewrite(proj2 Mv),(proj2 M);reflexivity|exact(Qbh.reached_byte_order _ _ _ _ Here)|exact Is]. }
assert(Cv:code v=Yi)by(rewrite(Yll _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybn in Bind,Here;rewrite Yaox in Bind,Here.
assert(Avoid:@Y83 F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YJa x vs p ls rt Look)as(-> &_).
exact(Yjw(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Yd7w true _ _ _ _(strlit "cm")One(strlit "child_message")Yaow launch_tail err Cv Avoid Here Bind)
as(vs&b&ls&rt&val&mid&fin&Args&Look&R&Body&Launch&Tail&End).
rewrite Cv in Look;destruct(YJa(dec_clock v)vs b ls rt Look)as(-> &gas&bank&Typed).
destruct Ar as(fp&sp&Fp&Sp&Ofs).
assert(Gv:globals v=globals s)by exact(f_equal snd MGv).
assert(Fpv:FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gv;exact Fp).
assert(Spv:FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gv;exact Sp).
destruct(YP7(set_locals ls(dec_clock v))mid fp sp val Cv Spv Fpv ltac:(lia)Body)as(m& -> &Lo&Hi&Gm).
destruct(YVK(set_locals ls(dec_clock v))mid fp sp gas bank(ValWord m)Cv Spv Fpv ltac:(lia)Typed Body)as(region&Rlo&Rhi&Outside).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in*end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(Yll _ _ _ _ Launch);exact(proj1 M)).
pose proof(YfSr site fin m err Cs Cm Tail)as Same.
pose proof(path_mapped _ _ _ _ M Launch)as Ms.
assert(Isite:rj_inv o ev rec tail l bs tx msg fence first site).
{ apply(YfYc v site o root stack ev rec tail l bs tx msg fence first fp sp m N);
[unfold Y8,YaL in*;rewrite Gv;exact Ga|exact Fpv|exact Spv|exact Lo|lia|lia|exact Gm
|rewrite(proj2 Ms),(proj2 Mv);reflexivity|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body))))| |exact Iv].
intros a A;apply Outside;unfold Yxa;lia. }
destruct(evaluate_invariants _ _ _ _ Tail)as(Df&_&Bf&_).
pose proof(Tr site fin Same Df Bf Isite)as Ifin.
pose proof(eq_trans Exit End)as SF.
apply(Tr fin t);[|exact(f_equal(@memaddrs 64 F)SF)|exact(f_equal(@be 64 F)SF)|exact Ifin].
unfold Yy;rewrite(f_equal(@memory 64 F)SF:memory t=memory fin),(f_equal(@globals 64 F)SF:globals t=globals fin);reflexivity.
Qed.

 
Lemma YfYe {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first err:
mapped s ->nested_frames root stack((ev,rec)::tail) ->Y8 s ->child_arena s rec ->
rj_inv o ev rec tail l bs tx msg fence first s ->
evaluate(Ybn,s)=(Some(Exception evm_tag err),t) ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Ga Ar Is Run.
pose proof Is as(Lx&Cx&Ox).
pose proof(proj1(proj1 Lx))as(Ev&Cur& (empty&Empty) &_).
destruct(YfSo s t ev empty err(proj1 M)Ev Empty Run)as(u&last&branch&Cases&At&Branch&End&Gl&Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:rj_inv o ev rec tail l bs tx msg fence first u).
{ destruct(YfYO s u o root stack ev rec tail l bs tx msg fence first N Gl ltac:(now rewrite(proj2 Mu),(proj2 M))
(Qbh.reached_byte_order _ _ _ _ At)
ltac:(intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjv List.In]in*;tauto)Lx Cx Ox)as(L1&C1&O1).
exact(conj L1(conj C1 O1)). }
assert(Il:rj_inv o ev rec tail l bs tx msg fence first last).
{ destruct Cases as[-> | ->].
- exact(YfYb u last o root stack ev rec tail l bs tx msg fence first err Mu N Iu Branch).
- apply(YfYd u last o root stack ev rec tail l bs tx msg fence first err Mu N);[| |exact Iu|exact Branch].
+unfold Y8,YaL in*;rewrite Gl;exact Ga.
+unfold child_arena in*;rewrite Gl;exact Ar. }
apply(YTE o last t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 F)End)|exact(f_equal(@be 64 F)End)|exact Il].
unfold Yy;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.
End QqH.

Module QbEM.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QbDQ QaiI QbM QQN Qj3 QoU Qac Qag QadS QBc QdX Qfv Qb3z QdB QbDC QeN QbDS QbP QoN QcA QoQ Qap QiU Qgp Qsk Qbi QU8.
Open Scope N_scope.
Import QbDT Qxm QjU Qmi QsJ Q48 Qjt QaS QbDV Qj4 QdG QaU QN QT QJ Qah Qce Qaa Qab Qao QbBO Qsk QqG QbDW QBp Qkl QQ Qk4.

 
Import Qba QbY QwG QfN Qet Qzg QkN QbDX QWI QeN QRN Qb3 QaF QbDP.

 
Theorem YfYf {F}(start t:state 64 F)child cr old lc bs tx msg fence first:
YSI start t ->YaK t child cr old ->
Ycp t bs tx msg fence first((child,cr)::old) ->
Yct t child cr ->Yyw t old ->YfAZ t child old ->
YCn t child cr lc ->Yj t child 88=panSem.Word lc ->parked_packets t old ->
Yvh start t bs tx msg fence first.
Proof.
intros B Cc Ct Fp Tf Sep Bk L88 Pk.
pose proof B as(ev0&rec0&tail0&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof Cc as(E&R&Ch).
destruct(proj1 Live)as(V&Cur&_);unfold YF in V;rewrite E in V;injection V as<-;rewrite R in Cur;injection Cur as<-.
assert(Same:forall ev rec tail,YaK t ev rec tail ->ev=child/\rec=cr/\tail=old).
{ intros ev rec tail(E' &R' &C').
rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(Yls t child cr _ Ch _ C')as Eq;injection Eq as<-;auto. }
split;[split;[exact B|]|].
- intros ev rec tail C';destruct(Same ev rec tail C')as(-> & -> & ->).
split;[exists lc;split;[exact Live|split;[exact(conj Fp(conj Tf Sep))|exact(conj Bk L88)]]|exact Pk].
- exact(YfTO t child cr old bs tx msg fence first Ct Cc).
Qed.

Import QbDW QqH.

 
Theorem YfYg input ctxt s0 k(e t en mid:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start Ybn en ->Yjf ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
rjb e ev rec tail l bs tx msg fence first en ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->mapped t ->
(forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
Yec entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->Ywz en a) ->
(forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) ->
(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue en site u ->YN site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yaf r ->
YDd u bs tx msg fence first((ev,rec)::tail) ->YDd t' bs tx msg fence first((ev,rec)::tail)) ->
exists child cr,
FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
YH child/\w2n cr+104<=w2n child/\scratchStart<=w2n cr/\
Ycp t bs tx msg fence first((child,cr)::(ev,rec)::tail) /\
(forall p r,List.In(p,r)((ev,rec)::tail) ->Yct t p r/\w2n child+280<=w2n r+104) /\Yct t child cr/\
(forall a,Yec t child a ->scratchStart<=w2n a) /\
exists l',YCn t child cr l' /\Yj t child 88=panSem.Word l'.
Proof.
intros D start At Geo N((Lx&Cx&_) &_&Ar)Run Ft Mt P1 P2.
pose proof Lx as(Sx&Px&_).
pose proof(proj1(proj1 Sx))as Ev.
assert(Ca:child_arena en rec).
{ destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sx))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Rp:YDd en bs tx msg fence first((ev,rec)::tail)).
{ split;[exact Cx|intros p r[E|I];[injection E as<- <-;exact(proj1 Px)|exact(proj1(proj2 Px)p r I)]]. }
destruct(YfTN input ctxt s0 k en mid ev rec tail root stack bs tx msg fence first D At Ev Ar Ca Geo N Rp P1 P2 Run)
as(final&child&cr&MG&Mf&Bf&Evf&Crf&Frc&Gc&Lc&Cf&Pkf&Pcf&Scr& (l' &Bk&L88)).
assert(MGt:Yy t=Yy final)by(rewrite<-MG;exact(f_equal(@Yy _)Ft)).
assert(Mem:memory t=memory final)by exact(f_equal fst MGt).
assert(G:globals t=globals final)by exact(f_equal snd MGt).
assert(Dom:memaddrs t=memaddrs final)by(rewrite(proj2 Mt),(proj2 Mf);reflexivity).
assert(Be:be t=be final)by(rewrite<-Bf;exact(f_equal(@be _ _)Ft)).
assert(Mono:forall low,YaJ low(globals final) ->YaJ low(globals t))by(intros low A;unfold YaJ in*;rewrite G;exact A).
assert(Keep:forall a,memory t a=memory final a)by(intro a;rewrite Mem;reflexivity).
exists child,cr;split;[rewrite G;exact Evf|split;[rewrite G;exact Crf|split;[exact Frc|split;[exact Gc|split;[exact Lc|]]]]].
split;[exact(Yko final t _ _ _ _ _ _ Mem G Dom Be Cf)|split;[|split;[|split]]].
- intros p r I;destruct(Pkf p r I)as(Pk&Lt);split;[exact(Ynl final t p r Pk Dom Mono(fun a _=>Keep a))|exact Lt].
- exact(Ynl final t child cr Pcf Dom Mono(fun a _=>Keep a)).
- intros a A;apply Scr.
unfold Yec,QDa.YxS,QEk.YP2,Yj in*;rewrite Mem in A;exact A.
- exists l';split;[intros b c Bb Cc;unfold Yj in*;rewrite Mem in Bb,Cc;exact(Bk b c Bb Cc)|unfold Yj in*;rewrite Mem;exact L88].
Qed.

Import QN2 QzA QWH Qyy QAw QVT QRq QdM QaH QaS Qae.
 
Lemma YfYh {F}(t:state 64 F)child cr old:
Yct t child cr ->Yyw t old ->(forall a,Yec t child a ->scratchStart<=w2n a) ->YfAZ t child old.
Proof.
intros(tab&ok&on&oo&oc&size&stride&T136&Rdy&Ord&_)Tf Scr tab' stride' T' _ _ p r b len In Rs a Cw.
rewrite T136 in T';injection T' as<-.
pose proof(YGR t p r b len a(YeK t p r(Tf p r In))Rs Cw)as(h&H&Lo&Hi).
change(w2n Yz)with scratchStart in Hi.
destruct Rdy as(keys&nodes&ord&pos&next&root&tag&cap& (_&Head&Lay&_) &_&_&_&_&_&_&Cap&_&_&_&_&_&_&Case).
destruct Lay as(_&_&_&_&_&_&_&_&S32&S40&_&S48).
intros keys' nodes' ord' cap' K N O _ _.
rewrite(proj2 S32)in K;injection K as<-;rewrite(proj2 S40)in N;injection N as<-;rewrite(proj2 S48)in O;injection O as<-.
destruct Case as[(-> & -> & -> & -> &_)|(SB&KN&NO&Al)].
- destruct Ord as(O1&O2&O3&O4&O5);unfold Ys3;lia.
- exfalso.
destruct Al as(h2&H2&Lo2&Hi2);change(w2n Yz)with scratchStart in Hi2.
apply(YfIa t child keys(w2n ord+(cap+1)*8-w2n keys)Scr).
exists tab,keys,nodes,ord,cap;split;[exact T136|split;[exact(proj2 S32)|split;[exact(proj2 S40)|split;[exact(proj2 S48)|]]]].
split;[exact(proj2(Head 80(n2w cap)(or_intror(or_intror(or_introl eq_refl)))))|split;[exact Cap|split;[lia|split;[reflexivity|lia]]]].
Qed.









Import QdH QQC QSo Qmw QdX QUU QU7 QSy QVb QSp QAC Qi8 Qjv Qqi QPs QpU QBl Qad4 QGi Qgl QkM QbA9 Q5f QGK.







Import QBo QGQ Qzm Qrb QwR QbI QaG Qce QnO QBk QbZ Qbn Qb4 QNm QA5 Qkn Qd9 QJp QLg QkA Qcz Qai QcO QbB QG Qau Qa4 Qaj Qcm Qbe QHT QO6 QN4 Qym QtZ Qkw QqE QJg Qtn QPM QbAA Qaql QCs Qgy Qd3 QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq Qep QaL QJ Qac.
Import QkF QaA QcW Qbp Qah ProtectedGlobal QbX Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ Qaqc QHS QwY Qcg Qqm QtM Qro Qbz Qqx Qbc QQ QN2 QaS Qad Qb3 QU8 QFh QkN QgA Qav QaX Qc4 Qj8 Qfb QbY Qba Qh7 QAf QcZ QjZ QoN QfN QwG QiP Qkm Qaq QRN Qet QbDP QbP.
 
Lemma YfYi {F}(s t:state 64 F)root stack p r older:
nested_frames root stack((p,r)::older) ->Yct s p r ->Yyw s older ->YfAZ s p older ->
(forall a,w2n r+104<=w2n a ->(w2n a+8<=w2n p+144 \/w2n p+224<=w2n a) ->memory t a=memory s a) ->YfAZ t p older.
Proof.
intros N Act Tl Sep High tab stride T136 T8 Sb q u b len In Rt a Cw.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct(Ylv _ _ _ _ _ N q u In)as(Above&Fq).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&P136&R0&O0&_&Rb&_).
pose proof O0 as(O1&O2&O3&O4&O5).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(E136:Yj t p 136=Yj s p 136)by(unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite E136,P136 in T136;injection T136 as<-.
assert(Hdr:forall i,i<88 ->Yj t tab0 i=Yj s tab0 i)
by(intros i I;unfold Yj;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Hdr in T8 by lia.
pose proof(YeK s q u(Tl q u In))as(tab' &ok&on&oo&oc&size' &stride' &Q136&R' &Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall i,i<=136 ->Yj t tab' i=Yj s tab' i/\Yj t q i=Yj s q i).
{ intros i I;unfold Yj;split;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rs:Yev s q b len).
{ destruct Rt as(tb&k&n&o&c&R136&K32&N40&O48&C80&Cb&Low& -> &Len).
rewrite(proj2(KH 136 ltac:(lia)))in R136;rewrite Q136 in R136;injection R136 as<-.
rewrite(proj1(KH 32 ltac:(lia)))in K32;rewrite(proj1(KH 40 ltac:(lia)))in N40;
rewrite(proj1(KH 48 ltac:(lia)))in O48;rewrite(proj1(KH 80 ltac:(lia)))in C80.
exists tab',k,n,o,c;repeat split;first[assumption|reflexivity|lia]. }
exact(YfAK s t tab0 stride a Hdr(Sep tab0 stride P136 T8 Sb q u b len In Rs a Cw)).
Qed.

 
Lemma YfYj {F}(s t:state 64 F)root stack ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->parked_packets s tail ->
(forall a,w2n rec+104<=w2n a ->(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory t a=memory s a) ->
parked_packets t((ev,rec)::tail).
Proof.
intros N(Sx& (Fp&Tl&Sep) &Pl&L88)Pk Keep.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec+104<=w2n a ->(w2n a+8<=w2n ev+144 \/w2n ev+224<=w2n a) ->memory t a=memory s a).
{ intros a A B;apply Keep;[exact A|intros off I E;subst a;rewrite Off in B by(cbn in I;intuition lia);cbn in I;intuition lia]. }
assert(Kp:forall i,i<=232 ->(i+8<=144 \/224<=i) ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I J;apply High;rewrite Off by lia;lia).
split;[|split].
- exists l;split;[intros b c Bb Cc;unfold Yj in Bb,Cc;rewrite Kp in Bb,Cc by lia;exact(Pl b c Bb Cc)|unfold Yj;rewrite Kp by lia;exact L88].
- exact(YfYi s t root stack ev rec tail N Fp Tl Sep High).
- apply(YfSu s t root stack ev rec tail N Tl Pk);intros a A;apply High;lia.
Qed.


 
Theorem YfYk input ctxt s0 k(e t en mid:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start Ybn en ->Yjf ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
rjb e ev rec tail l bs tx msg fence first en ->parked_packets en tail ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->mapped t ->
(forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
Yec entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->Ywz en a) ->
(forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) ->
(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue en site u ->YN site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yaf r ->
YDd u bs tx msg fence first((ev,rec)::tail) ->YDd t' bs tx msg fence first((ev,rec)::tail)) ->
(forall a,w2n rec+104<=w2n a ->(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory t a=memory en a) ->
(forall child cr,FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->
YSI start t/\spill_chain t child cr((child,cr)::(ev,rec)::tail)) ->
Yvh start t bs tx msg fence first.
Proof.
intros D start At Geo N Ien Pk Run Ft Mt P1 P2 Keep Bank.
destruct(YfYg input ctxt s0 k e t en mid root stack ev rec tail l bs tx msg fence first D At Geo N Ien Run Ft Mt P1 P2)
as(child&cr&Evc&Crc&Frc&Gc&Lc&Cc&Pkc&Pcc&Scr& (lc&Bk&L88)).
destruct(Bank child cr Evc Crc)as(B&Sp).
pose proof Ien as((Lx&_&_) &_).
apply(YfYf start t child cr((ev,rec)::tail)lc bs tx msg fence first B(conj Evc(conj Crc Sp))Cc Pcc).
- intros p r I;exact(proj1(Pkc p r I)).
- exact(YfYh t child cr((ev,rec)::tail)Pcc(fun p r I=>proj1(Pkc p r I))Scr).
- exact Bk.
- exact L88.
- exact(YfYj en t root stack ev rec tail l N Lx Pk Keep).
Qed.
End QbEM.

Module QbEN.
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
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll QFo QvU Qa5s QQt QQ.
Definition child_arena {F} (s:state 64 F) (e:word 64):=exists fp sp,
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n e.
Import Qk4 Qa64.
End QbEN.

Module Q81.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qam QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition dispatch_cell_callee f:=YbSa f||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:YeR(Ylx YbSa)dispatch_cell_callee Ykh=true.
Proof. vm_compute;reflexivity. Qed.
Import QLR.
Theorem YfYl input ctxt initial k mid ev a r last:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)Ykh mid ->
FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->
scratchStart<=w2n a ->YeTB ev a ->
evaluate(Ykh,mid)=(r,last) ->YaW r ->
memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YP _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yy t=Yy s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:YdW Ykh mid P Ykh).
{ refine(Yyl _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(Yf5 _ YbSc p Q s t rr(YP _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YP _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbSc _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(Yg8,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args Yg8 ls rt)by(exists vs;auto).
split.
*pose proof(Yz8 _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:YmA(strlit "run_precompile")=true))as B.
rewrite(Yap _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*rewrite(YfHu input ctxt initial k p s args ls rt ev a rr t D
(Yn _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside(Y1m a Floor)Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End Q81.

Module QoB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qak Qj3 QY Q81.
Local Opaque guestAst.
Import QLR.
Theorem YfYm input ctxt initial k en ev msg a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->
scratchStart<=w2n a ->YeTB ev a ->
Yj en ev 112=panSem.Word msg ->Yiw en msg ->
evaluate(prologue,en)=(r,t) ->Yaf r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YP _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(Yd9w en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(Yays en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(YWs en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Yba(strlit "ev")112)(Seq YuK Ykh):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq YuK Ykh)(YCK en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Ykh mid).
{ eapply Yn;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(YfYl input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.

Theorem YfYn input ctxt initial k en ev msg a r t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)prologue en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->
scratchStart<=w2n a ->(w2n a<w2n ev \/w2n ev+280<=w2n a) ->
Yj en ev 112=panSem.Word msg ->Yiw en msg ->
evaluate(prologue,en)=(r,t) ->Yaf r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
exact(YfYm input ctxt initial k en ev msg a r t D Site Active Record Floor(or_introl Outside)Ptr Quiet Run Flow).
Qed.
End QoB.

Module QbEO.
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
Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QbDQ QaiI QbM QQN Qj3 QoU Qac Qag QadS QBc QdX Qfv Qb3z QdB QbDC QeN QbDS QbP QoN QcA QoQ Qap QiU Qgp Qsk Qbi QU8.
Open Scope N_scope.

 
Import QpC Qgl Qa1 QhR Qc0 QwW QBz Qmd QiG QaK Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 QaN Qbr Qch QcD QBN Qk4 Qa7 Qaw QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qbz QcA QgM QiT QnE QCg Qqa QMT QoU QO1 Qj3 QadS QiP QfN QsJ QDa QEk Qyy QGK QeN QbBO QoN QoA Qbi Qsk QU8 Qgp.







Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq Qep QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QN6 Qk1 Qmi QW4 QDk QcZ Qeh Qgy QlL QNg QmD QlN Qda Qmr Qkh Qax QkS QNf Qbq Qag Qb7 Qdv QdG QbAw.
Local Opaque Yi guestAst evaluate dispatcher.
Local Example child_start_cap_k:
excludes_site YCT neutral(Yh guestFn_frame_start)=true/\
check_live false(Yh guestFn_frame_start)=true/\Yqc(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Theorem YfYo {F}(start s t:state 64 F)ev rec tail root stack ret:
mapped s ->Yay s ev rec ->nested_frames root stack((ev,rec)::tail) ->spill_chain s ev rec((ev,rec)::tail) ->
launch_chain start s root rec stack ->parked_banks(memory s)tail=true ->
(forall a,Yevc ev a \/YNB ev rec a ->
forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
evaluate(prologue,en)=(r,z) ->Yaf r ->memory z a=memory en a) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
Yeb s t ev rec/\Yay t ev rec/\spill_chain t ev rec((ev,rec)::tail) /\
launch_chain start t root rec stack/\parked_banks(memory t)tail=true.
Proof.
intros M(Head&Bank&Record)Nest Spill Launch Banks Protect Run.
pose proof Head as(E&Cur&Empty&Placed);unfold YF in E.
destruct(YaM _ _ _ Nest)as((Fr&Gap&Rest) &_).
assert(Keep:forall a,Yevc ev a \/YNB ev rec a ->memory t a=memory s a).
{ intros a A;assert(Away:YeC ev rec a).
{ destruct A as[Field|(Watched&Done)];[exact(proj1(Yevd ev rec a Fr Gap Field))|].
split;[|exact Done];intros i I;apply YTL;[exact(Y9V ev rec a Gap Watched)| |].
- destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;intuition lia. }
exact(proj2(Y0e s t ev rec a ret M Empty E Cur Fr Gap Away(Protect a A)Run)). }
assert(Obs:Yeb s t ev rec)by(intros a O;exact(Keep a(or_intror O))).
assert(Fields:YfBO s t ev)by(intros a O;exact(Keep a(or_introl O))).
pose proof Placed as(base&height&cap&fp&top&_&_&_&_&_&_&_&Top&Fp&Floor&Order&_).
destruct Bank as(b&n&old&B&Cap&Old&Bound&Side);rewrite Top in Old;injection Old as<-.
destruct child_start_cap_k as(Ex&Live&CapSafe).
assert(Init:Yd7(w2n rec)(globals s))by(exists fp,top;auto).
destruct(YYC _ s t _ _(proj1 M)Ex Live CapSafe Init Run Logic.I)as(f&sp&Fptr&Sp&Range).
pose proof Fptr as Fpost;change(FLOOKUP(globals t)YXk=Some(ValWord f))in Fptr;rewrite(Yb6C(Yh guestFn_frame_start)s t _(proj1 M)eq_refl Run)in Fptr;unfold YXk in Fptr;rewrite Fp in Fptr;injection Fptr as<-.
assert(Next:Ya3 t ev rec).
{ split;[unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(Yh guestFn_frame_start,s)(proj1 M)eq_refl _ _ Run);exact E|split].
- rewrite(Yap _ _(proj2 active_writer_table)(Yh guestFn_frame_start,s)(proj1 M)eq_refl _ _ Run);exact Cur.
- split;[exact(Ytf _ s t _ _ Empty Run)|].
apply(YfBL s t ev Placed Fields);exists fp,sp;intuition lia. }
assert(NewBank:Yuo t ev rec).
{ exists b,n,sp;assert(W:forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i)by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia. }
destruct(YUV start s t root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Run)Obs)as(S&L).
assert(R:Y0W t).
{ destruct Record as(c&r&A&C&_&Low&_&Valid).
unfold YF in A;rewrite E in A;injection A as<-;rewrite Cur in C;injection C as<-.
exists ev,rec;split;[exact(proj1 Next)|split;[exact(proj1(proj2 Next))|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Cell:forall i,i<64 ->i<>32 ->Yj t rec i=Yj s rec i).
{ intros i Small Skip;apply Obs,(Y4B ev rec rec i Gap(or_introl eq_refl)Small Skip). }
destruct Valid as[Tag|Safe];[left;now rewrite Cell by lia|right].
change(YYh(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !Cell by lia. }
split;[exact Obs|split;[exact(conj Next(conj NewBank R))|split;[exact S|split;[exact L|]]]].
rewrite(YfFu s t root stack ev rec tail Nest);[exact Banks|].
intros a A;apply Obs;split;[now right|];intro Eq;rewrite Eq,Yq in A by(pose proof(w2n_lt ev);lia);lia.
Qed.


















Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq Qep QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QN6 Qk1 Qmi QW4 QDk QcZ QbAv QOa Qgu QaM QbT.

Local Opaque Yi guestAst evaluate dispatcher.
 
Theorem YfYp {F}(start s entry:state 64 F)lower
root stack child rec parent prev tail kind msg:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
lower<=clock entry<=clock s ->kind<>n2w 0 ->
Ya3 s child rec ->Yuo s child rec ->
nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail) ->
spill_chain s parent prev((parent,prev)::tail) ->launch_chain start s root prev stack ->
parked_banks(memory s)((parent,prev)::tail)=true ->
globals entry=globals s ->YiQ entry rec parent prev kind msg ->YbLt start entry rec ->
(forall a,~YIK rec a ->memory entry a=memory s a) ->
Yay entry child rec/\nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail) /\
spill_chain entry child rec((child,rec)::(parent,prev)::tail) /\launch_chain start entry root rec(rec::stack) /\
parked_banks(memory entry)((parent,prev)::tail)=true.
Proof.
intros M Addr U P(Cut&Time)NZ(Ev&R&Empty&Placed)Bank Nest Parent Past Park G Link New Keep.
inversion Nest as[|? ? ? ? ? ? ? Older Fr Below Gap];subst.
assert(Above:forall a,w2n child<=w2n a ->memory entry a=memory s a).
{ intros a A;apply Keep;intros(i&I& ->);rewrite Yq in A by(pose proof(w2n_lt child);lia);lia. }
assert(Fields:forall i,List.In i[8;16;232] ->Yj entry child i=Yj s child i).
{ intros i I;apply Above;exact(proj2(Yevd child rec _ Fr Gap(ex_intro _ i(conj I eq_refl)))). }
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&End).
assert(Stack:Ygq entry child).
{ exists b,h,c,fp,top;rewrite !Fields by(cbn;auto);rewrite G;auto 12. }
destruct Bank as(base&cap&top' &B' &C' &T&Le&Side).
assert(Bank:Yuo entry child rec).
{ exists base,cap,top';rewrite !Fields by(cbn;auto);rewrite G;auto. }
assert(Low:scratchStart<=w2n rec)by(rewrite Top in T;injection T as<-;lia).
assert(E:YF entry child)by(unfold YF in*;now rewrite G).
assert(Cur:FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite G).
assert(Live:Yay entry child rec).
{ split;[unfold Ya3,Ybh in*;rewrite G;auto|split;[exact Bank|]].
exists child,rec;split;[exact E|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|right]]]]].
exact(YfG3 start entry lower rec M Addr U P Cut New). }
destruct(YaM _ _ _ Older)as((_&Pgap&_) &_).
assert(Obs:Yeb s entry parent prev).
{ intros a([ (i&I& ->) |Hi] &_);apply Above;[rewrite Yq by(pose proof(w2n_lt parent);lia)|];lia. }
destruct(YUV start s entry root stack parent prev tail Older Parent Past Time Obs)as(Chain&Launch).
split;[exact Live|split;[exact Nest|split]].
- exact(spill_child entry child rec parent prev kind msg _ NZ Link Chain).
- split;[destruct Link as(_&Prev&K&_);exact(launch_child start entry root rec prev kind stack Prev K NZ New Launch)|].
rewrite(YfFw s entry root stack parent prev tail(w2n child)Older ltac:(lia)Above);exact Park.
Qed.

Theorem YfYq {F}(start s t:state 64 F)lower
root stack child rec parent prev tail kind msg sp fp ret:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start YmC s ->lower<=clock t ->kind<>n2w 0 ->
Ya3 s child rec ->Yuo s child rec ->
nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail) ->
spill_chain s child rec((child,rec)::(parent,prev)::tail) ->launch_chain start s root prev stack ->
parked_banks(memory s)((parent,prev)::tail)=true ->YiQ s rec parent prev kind msg ->
Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->
YiP s(strlit "csnap"::YfD) ->YbLp start s sp fp ->
evaluate(YmC,s)=(Some(panSem.Return ret),t) ->
exists entry final out,reached QG.entry_call start(Yh guestFn_frame_start)entry/\
YF entry child/\clock t<=clock final/\evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yy t=Yy final/\(forall a,~YIK rec a ->memory entry a=memory s a) /\
Yay entry child rec/\nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail) /\
spill_chain entry child rec((child,rec)::(parent,prev)::tail) /\launch_chain start entry root rec(rec::stack) /\
parked_banks(memory entry)((parent,prev)::tail)=true.
Proof.
intros M Addr U P Path Cut NZ Stack Bank Nest Spill Past Park Link Smark Fmark Args Pair Run.
pose proof(path_mapped _ _ _ _ M Path)as Ms;pose proof Stack as(Ev&Cur&_).
destruct(YfG5 QG.entry_call start s t rec parent prev kind msg sp fp ret
Path Ms Cur Link Smark Fmark Args Pair Run)
as(en&fin&out&Site&_&After&Time&G&Head&New&Keep&Body&Last).
destruct Link as(Parent&Prev&Kind&_).
assert(Anc:spill_chain s parent prev((parent,prev)::tail)).
{ inversion Spill;subst;unfold YiQ in*;repeat match goal with H:_/\ _|- _=>destruct H end;
repeat match goal with H: ?x=Word ?a,K:?x=Word ?b|- _=>first[constr_eq a b;fail 1|rewrite H in K;injection K as<-]end;assumption. }
exists en,fin,out;split;[exact Site|split;[unfold YF in*;now rewrite G|split;[exact After|split;[exact Body|split;[exact Last|split;[exact Keep|]]]]]].
exact(YfYp start s en lower root stack child rec parent prev tail kind msg
M Addr U P ltac:(lia)NZ Stack Bank Nest Anc Past Park G Head New Keep).
Qed.

Import QlL Qqx.
 



Import QMS Qbz QuA Qy3 Qav Qnc Qda Qd4 Qqm Qap QZ QY Qba Qac.
Import QAf QoQ QiT Qgp Qkg Qqi QbP Qcg Qa3 QcZ QaO QT QQ QN Qa6 QbF Qkn QBk Qd9 Qbn Qjv Qj7 QaF QJ ProtectedGlobal QaG QU QcA QbI.

Local Opaque evaluate Yi.
 
Theorem YfYr {F}(start s t:state 64 F)root stack parent prev tail kind msg ret:
mapped s ->Y8 s ->Ya3 s parent prev ->Yuo s parent prev ->
Yiq s parent ->nested_frames root stack((parent,prev)::tail) ->
spill_chain s parent prev((parent,prev)::tail) ->launch_chain start s root prev stack ->
parked_banks(memory s)tail=true ->kind<>n2w 0 ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->w2n msg+176<=dimword 64 ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child/\Ya3 t child rec/\Yuo t child rec/\
nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail) /\
spill_chain t child rec((child,rec)::(parent,prev)::tail) /\launch_chain start t root prev stack/\
parked_banks(memory t)((parent,prev)::tail)=true/\YiQ t rec parent prev kind msg/\
(forall a,w2n msg<=w2n a ->memory t a=memory s a) /\Yj t child 112=panSem.Word msg/\w2n child+280<=w2n msg.
Proof.
intros M A(Ev&R&Empty&Placed)Bank Fits Nest Spill Launch Old NZ K Msg Where Room Run.
pose proof Bank as(base&cap&top&_&_&Top&Below&Side).
pose proof A as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
rewrite Sp in Top;injection Top as<-.
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by(rewrite Sp in Where;injection Where as Eq;right;rewrite Eq;lia).
pose proof(YGi s t parent msg fp sp _ ret M Ev Msg Fp Sp Order Sep Room(Ybp s msg 120)Run)as Len.
set(Cont:=ex_intro _ prev R:Yqb s).
destruct(YS1 s t parent kind msg fp sp _ _ _ ret M Ev Cont K Msg Fp Sp Order Sep Room
(Ybp s msg 120)Len(Ybp s msg 40)(Ybp s msg 48)Run)
as(child&Keep&Ret&Et&Cut&C112&_);specialize(Keep Empty).
assert(SpM:sp=msg)by(rewrite Sp in Where;injection Where as E0;exact E0).
assert(KeepM:forall a,w2n msg<=w2n a ->memory t a=memory s a)by(intros a Aa;apply Keep;rewrite SpM;exact Aa).
assert(CutM:w2n child+280<=w2n msg)by(rewrite<-SpM;exact Cut).
destruct(YdzD s t root stack parent prev tail kind msg sp ret M A Ev R K Msg Sp Below Nest Run)
as(c&rec&Rt&E&Cur&Young);rewrite Ret in Rt;injection Rt as<-.
destruct(YTp s t parent kind msg fp sp _ ret M Empty Ev Cont K Msg Fp Sp Order Sep Room(Ybp s msg 120)Len Run
(YGM s t _ M A Run Logic.I))as(c&r&Rt&_&Ct&Lo&Gap&Stack&_).
rewrite Ret in Rt;injection Rt as<-;rewrite Cur in Ct;injection Ct as<-.
destruct(Ydh4 s t parent kind msg fp sp _ ret M Empty Ev Cont K Msg Fp Sp Order Sep Room(Ybp s msg 120)Len Run)
as(c&r&Rt&Ct&ChildBank);rewrite Ret in Rt;injection Rt as<-;rewrite Cur in Ct;injection Ct as<-.
destruct(Y2U s t parent prev kind msg ret(proj1 M)Ev R K Msg Run)as(c&r&Rt&_&Ct&Link).
rewrite Ret in Rt;injection Rt as<-;rewrite Cur in Ct;injection Ct as<-.
destruct(YaM _ _ _ Nest)as(Geo&Root&Older).
pose proof(YbTx _ _ _ _ Geo Below)as Above.
assert(OldSpill:spill_chain t parent prev((parent,prev)::tail)).
{ refine(Yaxa s t parent prev _ _ Spill _ Keep);intros f I;exact(proj2(Above f I)). }
assert(Past:launch_chain start t root prev stack).
{ apply(YbM7 start s t root prev stack Launch(evaluate_clock _ _ _ _ Run)).
assert(Cell:forall r off,YcMO parent prev r ->off<64 ->w2n sp<=w2n(r+n2w off)%w).
{ intros r i[->|(Hi&Fit)]Small;destruct Geo as(_&G&_);rewrite Yq by(pose proof(w2n_lt parent);lia);lia. }
split;[apply Keep,Cell;[exact Root|lia]|intros r I i J;apply Keep,Cell;[exact(Older r I)|cbn[List.In]in J;intuition lia]]. }
assert(Parked:parked_banks(memory t)((parent,prev)::tail)=true).
{ destruct Geo as(_&G&_);rewrite(YfFw s t root stack parent prev tail(w2n sp)Nest ltac:(lia)Keep).
cbn[parked_banks];rewrite(YfFv s root stack parent prev tail Nest Placed Bank Fits),Old;reflexivity. }
exists child,rec;split;[exact Ret|split].
- exact(conj Et(conj Cur(conj(Ytf _ s t _ _ Empty Run)Stack))).
- exact(conj ChildBank(conj Young(conj(spill_child t child rec parent prev kind msg _ NZ Link OldSpill)(conj Past(conj Parked(conj Link(conj KeepM(conj C112 CutM)))))))).
Qed.

Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq Qep QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qbe QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QN6 Qk1 Qmi QW4 QDk QcZ QbAv QOa Qgu QaM QbT Qeh QAe Qiu Qyl Qdt QkY QaZ QZ Qag Qav Qa1 Qjv Qj3 QQN.
Local Opaque Yi guestAst evaluate dispatcher.
 
Theorem YfYs {F}(R:state 64 F->word 64->Prop)(start s t:state 64 F)lower parent prev tail root stack kind msg sp fp ret:
(forall(x y:state 64 F)m,w2n m+176<=dimword 64 ->memaddrs y=memaddrs x ->(forall a,w2n m<=w2n a ->memory y a=memory x a) ->R x m ->R y m) ->
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start YfE s ->lower<=clock t ->kind<>n2w 0 ->
YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "cm")msg ->Ya s(strlit "kind")kind ->
YiP s(strlit "csnap"::YfD) ->Ya s(strlit "child_mark")sp ->
Ya s(strlit "child_mem_mark")fp ->YbLp start s sp fp ->
Y8 s ->Yiq s parent ->
Yay s parent prev ->nested_frames root stack((parent,prev)::tail) ->spill_chain s parent prev((parent,prev)::tail) ->
launch_chain start s root prev stack ->parked_banks(memory s)tail=true ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->w2n msg+176<=dimword 64 ->R s msg ->
(forall entry child cr cm,reached QG.entry_call start(Yh guestFn_frame_start)entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->R entry cm ->
forall a,Yevc child a \/YNB child cr a ->
forall en z r,reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
evaluate(prologue,en)=(r,z) ->Yaf r ->memory z a=memory en a) ->
evaluate(YfE,s)=(Some(panSem.Return ret),t) ->
exists child cr,Yay t child cr/\nested_frames root(cr::stack)((child,cr)::(parent,prev)::tail) /\
spill_chain t child cr((child,cr)::(parent,prev)::tail) /\launch_chain start t root cr(cr::stack) /\
parked_banks(memory t)((parent,prev)::tail)=true/\(forall a,w2n msg<=w2n a ->memory t a=memory s a).
Proof.
intros Rtrans M Addr U P Site Cut NZ Ev R0 Cm K Keys Sp Fp Pair Arena Fits(St&Bank&_)Nest Spill L Park Sep Room Qs Busy Run.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
change(evaluate(Seq(discard "frame_open" Y3j)YmC,s)=(Some(panSem.Return ret),t))in Run.
destruct(Yql _ _ _ _ _ _ Run)as(vs&b&ls&sh&value&opened&Args&Lookup&Open&After).
pose proof(YdAd _ _ _ _ _ _ _ _ _ _ _ _ Run Args Lookup Open)as Fall.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Fall))as Ready.
pose proof(evaluate_clock _ _ _ _ Fall)as Earlier.
cbn[Y3j extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as<-.
unfold lookup_code in Lookup;rewrite(proj1 Ms),Yadf in Lookup;
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate].
lazymatch type of Open with evaluate(_,?x)=_=>set(entry:=x)in*end.
lazymatch type of After with evaluate(_,?x)=_=>set(ready:=x)in*end.
destruct(YUV start s entry root stack parent prev tail Nest Spill L ltac:(change(clock s-1<=clock s);lia)ltac:(intros;reflexivity))as(SpillEn&La).
destruct(YfYr start entry opened root stack parent prev tail kind msg value Ms Arena St Bank Fits
Nest SpillEn La Park NZ eq_refl eq_refl Sep Room Open)
as(child&rec&Ret&Young&B&N&Ch&Old&Banks&Link&KeepO&C112o&Cut280).
assert(ChReady:spill_chain ready child rec((child,rec)::(parent,prev)::tail)).
{ apply(Yaxa opened ready child rec _(fun _=>True)Ch);[intros f H i J;exact Logic.I|intros;reflexivity]. }
assert(OldReady:launch_chain start ready root prev stack).
{ apply(YbM7 start opened ready root prev stack Old);[change(clock opened<=clock opened);lia|split;intros;reflexivity]. }
assert(Marks:YbLp start ready sp fp).
{ destruct Pair as(p&site&args&At&Called&Time&Words);exists p,site,args.
split;[exact At|split;[exact Called|split;[change(clock opened<=clock site);change(clock opened<=clock s)in Earlier;lia|exact Words]]]. }
destruct(YfYq start ready t lower root stack child rec parent prev tail kind msg sp fp ret
M Addr U P Ready Cut NZ Young B N ChReady OldReady Banks Link Sp Fp Keys Marks After)
as(en&fin&out&At&A&End&Body&Data&Kres&Xs&Nn&Sn&Ln&Pn).
pose proof(path_mapped _ _ _ _ M At)as Men.
pose proof Xs as((Ec&Cc&_) &_).
destruct(YaM _ _ _ Nn)as((Frc&Gapc&_) &_).
pose proof Frc as(_&Rfc&_);change scratchEnd with 2965299200 in Rfc.
pose proof Xs as(_&_& (e' &r' &A' &C' &_&Lr&_)).
unfold YF in A',Ec;rewrite Ec in A';injection A' as<-;rewrite Cc in C';injection C' as<-.
assert(NotRes:forall a,w2n child<=w2n a ->~YIK rec a).
{ intros a Aa(off&O& ->);rewrite Yq in Aa by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(path_mapped _ _ _ _ M Ready)as Mr.
assert(Dom2:memaddrs en=memaddrs ready)by(rewrite(proj2 Men),(proj2 Mr);reflexivity).
assert(Qo:R opened msg).
{ apply(Rtrans entry opened msg Room);[exact(proj1(evaluate_invariants _ _ _ _ Open))|exact KeepO|exact(Rtrans s entry msg Room eq_refl(fun _ _=>eq_refl)Qs)]. }
assert(Qen:R en msg).
{ apply(Rtrans ready en msg Room Dom2);[|exact(Rtrans opened ready msg Room eq_refl(fun _ _=>eq_refl)Qo)].
intros a Aa;apply Kres,NotRes;lia. }
assert(C112en:Yj en child 112=panSem.Word msg).
{ unfold Yj;rewrite Kres;[exact C112o|apply NotRes;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
destruct(YfYo start en fin child rec((parent,prev)::tail)root(rec::stack)out Men Xs Nn Sn Ln Pn
(Busy en child rec msg At Ec Cc Frc Lr Gapc C112en Qen)Body)as(Ob&Xf&Sf&Lf&Pf).
pose proof(f_equal fst Data:memory t=memory fin)as Mem.
destruct(YUV start fin t root(rec::stack)child rec((parent,prev)::tail)Nn Sf Lf End ltac:(intros;now rewrite Mem))as(St' &Lt').
assert(Kmsg:forall a,w2n msg<=w2n a ->memory t a=memory s a).
{ intros a Aa;rewrite Mem.
assert(Ol:YNB child rec a).
{ split;[right;lia|intro E0;subst a;rewrite Yq in Aa by(change(dimword 64)with 18446744073709551616;lia);lia]. }
rewrite(Ob a Ol),Kres by(apply NotRes;lia);exact(KeepO a Aa). }
exists child,rec;split;[exact(Yer fin t child rec Data Xf)|split;[exact Nn|split;[exact St'|split;[exact Lt'|split;[rewrite Mem;exact Pf|exact Kmsg]]]]].
Qed.

Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq Qep QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qbe QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QN6 Qk1 Qmi QW4 QDk QcZ QbAv QOa Qgu QaM QbT Qeh QAe Qiu Qyl Qdt QkY QaZ QZ Qag Qav Qay Qwg QcK.

Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfYt {F} root(start s t:state 64 F)msg ret:
reached root start(Yh guestFn_start_child)s ->Ya s(strlit "cm")msg ->
Ya s(strlit "kind")(n2w 1) ->YiP s YfD ->
evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
let u:=set_var(strlit "csnap")(ValWord(n2w 0))s in exists last,reached root start YfE u/\evaluate(YfE,u)=(Some(panSem.Return ret),last) /\
clock t=clock last/\Yy t=Yy last/\
Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1) /\YiP u(strlit "csnap"::YfD).
Proof.
intros Site M K Scalars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last& [= <-] &Body& ->).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
assert(Mu:Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1))
by(unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(P:evaluate(Yge,u)=(None,u)).
{ rewrite evaluate_eqn;cbn[Yge Yh guestFn_start_child body evaluate_body eval];rewrite(proj2 Mu).
change(negb(bool_decide((if bool_decide(n2w 1=n2w 2:>word 64)then n2w 1 else n2w 0)=n2w 0:>word 64)))with false.
rewrite evaluate_eqn;reflexivity. }
destruct(Ydq Yge _ u last ret(fun a b x Bad=>Yio Yge eq_refl a b _ Bad)Body)
as(z&First&Guard);rewrite P in First;injection First as<-.
lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>pose proof(YcQp g q _ _ _ eq_refl Guard)as Pass end.
destruct(YLZ _ _ _ _ _ _ _ Guard)as(_&Tail).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists last;split.
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Pass)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ P)].
eapply reached_child;[exact Site|apply dec_run;reflexivity].
- split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(proj1 Mu)|split;[exact(proj2 Mu)|]]]]].
intros key[<-|In].
+exists(n2w 0);unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Scalars key In)as(w&Val);exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Diff];[subst key;cbn[YfD List.map List.In]in In;intuition discriminate|exact Val].
Qed.

Definition YfYu {F}(start s:state 64 F)ev rec tail root stack:=
Yay s ev rec/\nested_frames root stack((ev,rec)::tail) /\spill_chain s ev rec((ev,rec)::tail) /\
launch_chain start s root rec stack/\parked_banks(memory s)tail=true.
Lemma YfYv {F}(start s t:state 64 F)ev rec tail root stack:
Yy t=Yy s ->clock t<=clock s ->YfYu start s ev rec tail root stack ->YfYu start t ev rec tail root stack.
Proof.
intros D Time(S&N&Ch&L&B).
pose proof(f_equal fst D:memory t=memory s)as Mem.
destruct(YUV start s t root stack ev rec tail N Ch L Time ltac:(intros;now rewrite Mem))as(C&A).
split;[exact(Yer s t ev rec D S)|split;[exact N|split;[exact C|split;[exact A|rewrite Mem;exact B]]]].
Qed.
Lemma YfYw {F}(start s:state 64 F)ev rec tail root stack:YfYu start s ev rec tail root stack ->YSI start s.
Proof. intros(S&N&C&L&B);exists ev,rec,tail,root,stack;auto. Qed.
Definition YfYx {F}(R:state 64 F->word 64->Prop)(start:state 64 F):=forall(entry:state 64 F)child cr cm,reached QG.entry_call start(Yh guestFn_frame_start)entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->R entry cm ->
forall a,Yevc child a \/YNB child cr a ->
forall en z r,reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
evaluate(prologue,en)=(r,z) ->Yaf r ->memory z a=memory en a.

 
Theorem YfYy {F}(R:state 64 F->word 64->Prop)(start s t:state 64 F)lower parent prev tail root stack msg sp fp ret:
(forall(x y:state 64 F)m,w2n m+176<=dimword 64 ->memaddrs y=memaddrs x ->(forall a,w2n m<=w2n a ->memory y a=memory x a) ->R x m ->R y m) ->
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start(Yh guestFn_start_child)s ->lower<=clock t ->
YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "cm")msg ->Ya s(strlit "kind")(n2w 1) ->
YiP s YfD ->Ya s(strlit "child_mark")sp ->
Ya s(strlit "child_mem_mark")fp ->YbLp start s sp fp ->
Y8 s ->Yiq s parent ->YfYu start s parent prev tail root stack ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->w2n msg+176<=dimword 64 ->R s msg ->
YfYx R start ->evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists child cr,YfYu start t child cr((parent,prev)::tail)root(cr::stack) /\(forall a,w2n msg<=w2n a ->memory t a=memory s a).
Proof.
intros Rtrans M Addr U P Site Cut Ev Cur Cm K Keys Sp Fp Pair Arena Fit Bank Sep Room Qs Busy Run.
destruct(YfYt QG.entry_call start s t msg ret Site Cm K Keys Run)
as(last&At&Open&Time&Data&Cm' &K' &Keys').
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
pose proof(YfYv start s u parent prev tail root stack eq_refl(N.le_refl _)Bank)as(Xu&Nu&Su&Lu&Pu).
assert(Sp':Ya u(strlit "child_mark")sp/\Ya u(strlit "child_mem_mark")fp).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact(conj Sp Fp). }
destruct(YfYs R start u last lower parent prev tail root stack(n2w 1)msg sp fp ret Rtrans
M Addr U P At ltac:(lia)ltac:(discriminate)Ev Cur Cm' K' Keys'(proj1 Sp')(proj2 Sp')
Pair Arena Fit Xu Nu Su Lu Pu Sep Room(Rtrans s u msg Room eq_refl(fun _ _=>eq_refl)Qs)Busy Open)as(child&cr&X1&X2&X3&X4&X5&Ko).
exists child,cr;split;[exact(YfYv start last t child cr _ root _ Data ltac:(lia)(conj X1(conj X2(conj X3(conj X4 X5)))))|].
intros a A;rewrite(f_equal fst Data:memory t=memory last);exact(Ko a A).
Qed.

Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq Qep QaL QaX QJ Qac.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 QkW Qd4 QiV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qbe QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QN6 Qk1 Qmi QW4 QDk QcZ QbAv QOa Qgu QaM QbT Qeh QAe Qiu Qyl Qdt QkY QaZ QZ Qag Qav.
Import Qq7 Ql5 Qa1 QxO QEW QxI MessageFields.

Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfYz {F}(s:state 64 F)vs b ls rt msg:
code s=Yi ->Ya s(strlit "cm")msg ->
extra.OPT_MMAP(eval s)launch_args=Some vs ->lookup_code(code s)(strlit "start_child")vs=Some(b,(ls,rt)) ->
Ya(set_locals ls(dec_clock s))(strlit "cm")msg/\Ya(set_locals ls(dec_clock s))(strlit "kind")(n2w 1).
Proof.
intros C Cm Args Lookup.
cbn[launch_args launch_tail local_arg extra.OPT_MMAP eval]in Args.
change(eval s(Var Local(strlit "cm")))with(FLOOKUP(locals s)(strlit "cm"))in Args;rewrite Cm in Args.
repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)eqn:? in Args;[|discriminate Args]end.
injection Args as<-;unfold lookup_code in Lookup;rewrite C,Yb6G in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as _<- _|discriminate].
split;reflexivity.
Qed.
 
Theorem YfZ0 {F}(R:state 64 F->word 64->Prop)(start s t:state 64 F)lower parent prev tail root stack msg ret:
(forall(x y:state 64 F)m,w2n m+176<=dimword 64 ->memaddrs y=memaddrs x ->(forall a,w2n m<=w2n a ->memory y a=memory x a) ->R x m ->R y m) ->
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start launch_tail s ->lower<=clock t ->
YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "cm")msg ->
Y8 s ->Yiq s parent ->YfYu start s parent prev tail root stack ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->w2n msg+176<=dimword 64 ->R s msg ->
YfYx R start ->evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->
exists child cr,YfYu start t child cr((parent,prev)::tail)root(cr::stack) /\(forall a,w2n msg<=w2n a ->memory t a=memory s a).
Proof.
intros Rtrans M Addr U P At Cut Ev Cur Cm Arena Fits Bank Sep Room Qs Busy Run.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t))in Run.
destruct(Yql _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&last&Args&Lookup&Body&Exit).
pose proof(YdAd _ _ _ _ _ _ _ _ _ _ _ _ Run Args Lookup Body)as Normal.
pose proof(Yet9 _ _ _ _ _ Normal)as Tick.
assert(Site:reached QG.entry_call start(discard "start_child" launch_args)s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Enter:QJ.entry_call s(strlit "start_child")launch_args b ls rt)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Enter))as Child.
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof(Yb6H _ _ _ _ _ C Lookup)as Keys.
destruct(Yb6P start _ _(proj1 M)Site)as(mode&Checked&Seen).
change(admissible mode(strlit "start_child")launch_args=true)in Checked.
destruct(Yb6Q _ _ Checked)as(-> &_).
destruct Seen as(old&sp&fp&_&_&_&_&W&V).
set(en:=set_locals ls(dec_clock s))in*.
assert(Pair:YbLp start en sp fp).
{ exists(discard "start_child" launch_args),s,launch_args;split;[exact Site|split;[split;reflexivity|split;[change(clock s-1<=clock s);lia|auto]]]. }
pose proof(Yb6R s _ _ _ _ _ _ _ _ _ _ _ _ C W V Args Lookup)as(S&Fm).
destruct(YfYz s vs b ls rt msg C Cm Args Lookup)as(CmEn&KindEn).
pose proof(Yai s _ _ _ _ _ _ _ _ C Yb6G Lookup)as Bdy.
rewrite Bdy in Child,Body.
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;injection Exit as _<-.
destruct(YfYy R start en last lower parent prev tail root stack msg sp fp val Rtrans M Addr U P Child Cut Ev Cur
CmEn KindEn Keys S Fm Pair Arena Fits(YfYv start s en parent prev tail root stack eq_refl ltac:(change(clock s-1<=clock s);lia)Bank)
Sep Room(Rtrans s en msg Room eq_refl(fun _ _=>eq_refl)Qs)Busy Body)as(child&cr&X&Ko).
exists child,cr;split;[exact(YfYv start last(empty_locals(set_locals(locals s)last))child cr _ root _ eq_refl(N.le_refl _)X)|exact Ko].
Qed.

Import QbT QaM Qy3 Qd4 Qro.
 
Theorem YfZ1 {F}(R:state 64 F->word 64->Prop)(start s t:state 64 F)lower ev rec tail root stack empty:
(forall(x y:state 64 F)m,w2n m+176<=dimword 64 ->memaddrs y=memaddrs x ->(forall a,w2n m<=w2n a ->memory y a=memory x a) ->R x m ->R y m) ->
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Ybn s ->lower<=clock t ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->child_arena s rec ->Yjf ev rec tail ->
Y8 s ->Yiq s ev ->YfYu start s ev rec tail root stack ->
(forall site m,(Yl7 s ->Yiw site m) ->R site m) ->
YfYx R start ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists child cr,YfYu start t child cr((ev,rec)::tail)root(cr::stack) /\
(forall a,w2n rec+104<=w2n a ->(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory t a=memory s a).
Proof.
intros Rtrans M Addr U P Site Cut Empty Ar Geo Ga Fits(X&Nest&Spill&L&Park)Rsite Busy Run.
pose proof X as((E&Cur&Em&Pl) &Bk&Rc).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof Ar as Ar0.
destruct(YfST s t ev rec tail empty(proj1 Ms)E Empty Ar Geo Run)
as(site&last&m&fp&sp&Reach&Rest&Cm&Valid&Sp&Fp&B1&B2&G&_&_&St&Keep&Qt).
pose proof(Yn _ _ _ _ _ _ Site Reach)as Rsite0.
pose proof(path_mapped _ _ _ _ M Rsite0)as Msite.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Ar0 as(fp2&sp2&Fp2&Sp2&O2);rewrite Fp in Fp2;injection Fp2 as<-;rewrite Sp in Sp2;injection Sp2 as<-.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ro:forall i,i<64 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:forall a,w2n sp<=w2n a ->(forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w) ->memory site a=memory s a)
by(intros a A Na;apply Keep;right;exact(conj A Na)).
assert(Kev:forall i,List.In i[8;16;232] ->memory site(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i I;apply Hi;[rewrite Off by(cbn in I;intuition lia);lia|intros off J Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Off in Eq by(cbn in I,J;intuition lia);cbn in I,J;intuition lia]. }
assert(Krec:forall i,i<64 ->memory site(rec+n2w i)%w=memory s(rec+n2w i)%w).
{ intros i I;apply Hi;[rewrite Ro by lia;lia|intros off J Eq;apply(f_equal(@w2n 64))in Eq;rewrite Ro,Off in Eq by(cbn in J;intuition lia);cbn in J;intuition lia]. }
assert(Gk:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals site)k=FLOOKUP(globals s)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
assert(Sm:FLOOKUP(globals site)(strlit "scratch_ptr")=Some(ValWord m)).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity]. }
assert(Ev':YF site ev)by(unfold YF in*;rewrite Gk by discriminate;exact E).
assert(Cur':FLOOKUP(globals site)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gk by discriminate;exact Cur).
assert(Xs:Yay site ev rec).
{ split;[split;[exact Ev'|split;[exact Cur'|split;[unfold Ybh in*;rewrite Gk by discriminate;exact Em|]]]|split].
- destruct Pl as(b&h&c&fp' &top&B&H&C&Size&Limit&Floor&Fit&Top&Fpp&Lo&Order&End).
rewrite Fp in Fpp;injection Fpp as<-.
exists b,h,c,fp,m;unfold Yj in*;rewrite !Kev by(cbn;tauto);rewrite(Gk(strlit "frame_mem_ptr"))by discriminate;rewrite Sm.
repeat split;try assumption;try reflexivity;lia.
- destruct Bk as(base&cap&top' &B8&C232&T&TR&Side).
exists base,cap,m;unfold Yj in*;rewrite !Kev by(cbn;tauto);repeat split;try assumption;lia.
- destruct Rc as(e' &r' &A&C&Fe&Lr&Gr&V).
unfold YF in A,E;rewrite E in A;injection A as<-;rewrite Cur in C;injection C as<-.
exists ev,rec;split;[exact Ev'|split;[exact Cur'|split;[exact Fe|split;[exact Lr|split;[exact Gr|]]]]].
destruct V as[V|V];[left;unfold Yj in*;rewrite Krec by lia;exact V|right;unfold Yaa in*;rewrite !Krec by lia;exact V]. }
assert(Obs:Yeb s site ev rec).
{ intros a([(i&I& ->)|Hh] &_);apply Hi.
- rewrite Ro by lia;lia.
- intros off J Eq;apply(f_equal(@w2n 64))in Eq;rewrite Ro,Off in Eq by(cbn in J;intuition lia);cbn in J;intuition lia.
- lia.
- intros off J Eq;subst a;rewrite Off in Hh by(cbn in J;intuition lia);cbn in J;intuition lia. }
destruct(YUV start s site root stack ev rec tail Nest Spill L(YaE _ _ _ _ Reach)Obs)as(Ssite&Lsite).
assert(Psite:parked_banks(memory site)tail=true).
{ rewrite(YfFu s site root stack ev rec tail Nest);[exact Park|].
intros a A;apply Hi;[lia|intros off J Eq;subst a;rewrite Off in A by(cbn in J;intuition lia);cbn in J;intuition lia]. }
assert(Fsite:Yiq site ev).
{ unfold Yiq,Ybi in*;unfold Yj in*;rewrite !Kev by(cbn;tauto);exact Fits. }
assert(Gsite:Y8 site).
{ destruct Ga as(hp&fp' &sp' & (Hp&Fp' &Sp') &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
assert(Align:aligned 3 m=true)by(apply YLF;rewrite(proj2 Ms)in Valid;exact Valid).
exists hp,fp,m;split;[unfold YaL;rewrite(Gk(strlit "heap_ptr")),(Gk(strlit "frame_mem_ptr"))by discriminate;exact(conj Hp(conj Fp Sm))|].
destruct Order as(O1&O3&O4&O5&O6&H1&F1&_).
unfold YbI;repeat split;assumption||lia. }
pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Run Rest)as Tl.
destruct(YfZ0 R start site last lower ev rec tail root stack m _ Rtrans M Addr U P Rsite0 ltac:(lia)Ev' Cur' Cm Gsite Fsite
(conj Xs(conj Nest(conj Ssite(conj Lsite Psite))))Sm ltac:(pose proof(w2n_lt sp);lia)(Rsite site m Qt)Busy Rest)as(child&cr&Xl&Kl).
exists child,cr;split;[apply(YfYv start last t child cr _ root _);[|exact Tl|exact Xl]|].
2:{ intros a A Na;rewrite(f_equal(@memory 64 F)St:memory t=memory last),(Kl a ltac:(lia));exact(Hi a ltac:(lia)Na). }
unfold Yy;rewrite(f_equal(@memory 64 F)St:memory t=memory last),(f_equal(@globals 64 F)St:globals t=globals last);reflexivity.
Qed.


Import QpC Qa1 QhR Qc0 QwW QBz Qmd QiG QaK Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qq7 QaN Qbr Qch QcD QBN Qa7 Qaw QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 QgM QiT QnE QCg Qqa QtD QEr QDF QCq Qkg Qbj QwC QCD QDB QhE Qb8 QDw Qas Qa5 Qfi Qcp QbDQ QaiI QbM QQN QoU QadS QBc Qfv Qb3z QbDC QbDS QcA QoQ QiU Qgp Qbi QbDT Qxm QjU Qmi QsJ Q48 Qjt QbDV Qj4 QdG QbBO Qsk QqG QBp Qkl Qk4 Qzg QbDX.

Import QzA QWH Qyy QAw QVT QRq QdM QaH.








Import QdH QQC QSo Qmw QdX QUU QU7 QSy QVb QSp QAC Qi8 Qjv Qqi QPs QpU QBl Qad4 QGi Qgl QkM QbA9 Q5f QGK.







Import QBo QGQ Qzm Qrb QwR QbI QaG Qce QnO QBk QbZ Qbn Qb4 QNm QA5 Qkn Qd9 QJp QLg QkA Qcz Qai QcO QbB QG Qau Qa4 Qaj Qcm Qbe QHT QO6 QN4 Qym QtZ Qkw QqE QJg Qtn QPM QbAA Qaql QCs Qgy Qd3 QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq Qep QaL QJ Qac.
Import QkF QaA QcW Qbp Qah ProtectedGlobal QbX Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ Qaqc QHS QwY Qcg Qqm QtM Qro Qbz Qqx Qbc QQ QN2 QaS Qad Qb3 QU8 QFh QkN QgA Qav QaX Qc4 Qj8 Qfb QbY Qba Qh7 QAf QcZ QjZ QoN QfN QwG QiP Qkm Qaq QRN Qet QbP QbEM QqH QbDP QbDW QWI QeN QbEN QoB QLR Qj3 Qk1.
 
Lemma YfZ2 input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
forall(entry:state 64 HostMemory.HostMemory)child cr cm,reached QG.entry_call start(Yh guestFn_frame_start)entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->Yiw entry cm ->
forall a,Yevc child a \/YNB child cr a ->
forall en z r,reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
evaluate(prologue,en)=(r,z) ->Yaf r ->memory z a=memory en a.
Proof.
intros D start entry child cr cm Re Ev Cur Fr Lo Gap C112 Q a A en z r Rp Ef Run Fl.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n child)in Pf.
assert(Mem:memory en=memory entry)by exact(f_equal(@memory 64 HostMemory.HostMemory)Ef).
assert(Gl:globals en=globals entry)by exact(f_equal(@globals 64 HostMemory.HostMemory)Ef).
assert(Dom:memaddrs en=memaddrs entry)by exact(f_equal(@memaddrs 64 HostMemory.HostMemory)Ef).
assert(Sts:structs en=structs entry)by exact(f_equal(@structs 64 HostMemory.HostMemory)Ef).
assert(Scr:scratchStart<=w2n a/\YeTB child a).
{ unfold YeTB;destruct A as[(i&I& ->)|([(off&L& ->)|Hi] &_)].
- rewrite Yq by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia).
split;[lia|right;exists i;split;[cbn in I;intuition|reflexivity]].
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|left;left;lia].
- split;[lia|left;right;exact Hi]. }
apply(YfYm input ctxt s0 k en child cm a r z D(Yn _ _ _ _ _ _ Re Rp));
[rewrite Gl;exact Ev|exact Fr|exact(proj1 Scr)|exact(proj2 Scr)|unfold Yj;rewrite Mem;exact C112| |exact Run|exact Fl].
destruct Q as(flag&F136&Q);exists flag;split;[unfold Yj in*;rewrite Mem;exact F136|].
rewrite Dom,Mem,Sts;exact Q.
Qed.

Lemma YfZ3 {F}(x y:state 64 F)m:w2n m+176<=dimword 64 ->memaddrs y=memaddrs x ->(forall a,w2n m<=w2n a ->memory y a=memory x a) ->Yiw x m ->Yiw y m.
Proof. intros Room D K Q;exact(YdEp x y m(w2n m)Room(N.le_refl _)D K Q). Qed.

 
Theorem YfZ4 input ctxt s0 k(e t en mid:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first lower empty:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start Ybn en ->Yjf ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
rjb e ev rec tail l bs tx msg fence first en ->parked_packets en tail ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->mapped t ->clock t<=clock mid ->
(forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
Yec entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->Ywz en a) ->
(forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) ->
(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue en site u ->YN site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yaf r ->
YDd u bs tx msg fence first((ev,rec)::tail) ->YDd t' bs tx msg fence first((ev,rec)::tail)) ->
base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->lower<=clock t ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yiq en ev ->YfYu start en ev rec tail root stack ->
Yl7 en ->
Yvh start t bs tx msg fence first.
Proof.
intros D start At Geo N Ien Pk Run Ft Mt Tm P1 P2 Addr U Pw Cut Empty Fits Xb Qg.
pose proof(YfZ2 input ctxt s0 k D:YfYx Yiw start)as Prot.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof Ien as((Lx&Cx&_) &_&Ar).
pose proof Lx as(Sx&Px&_).
pose proof(proj1(proj1 Sx))as Ev.
assert(Ca:child_arena en rec).
{ destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sx))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Rp:YDd en bs tx msg fence first((ev,rec)::tail)).
{ split;[exact Cx|intros p r[E|I];[injection E as<- <-;exact(proj1 Px)|exact(proj1(proj2 Px)p r I)]]. }
assert(MGt:Yy t=Yy mid).
{ unfold Yy;rewrite(f_equal(@memory 64 HostMemory.HostMemory)Ft:memory t=memory mid),(f_equal(@globals 64 HostMemory.HostMemory)Ft:globals t=globals mid);reflexivity. }
destruct(YfZ1 Yiw start en mid lower ev rec tail root stack empty(@YfZ3 _)Ms Addr U Pw At ltac:(lia)Empty Ca Geo Ar Fits Xb(fun site m H=>H Qg)Prot Run)
as(child' &cr' &Xm&Km).
apply(YfYk input ctxt s0 k e t en mid root stack ev rec tail l bs tx msg fence first D At Geo N Ien Pk Run Ft Mt P1 P2).
- intros a A Na;rewrite(f_equal fst MGt:memory t=memory mid);exact(Km a A Na).
- intros child cr Ec Cc.
pose proof(YfYv start mid t child' cr' _ root _ MGt Tm Xm)as Xt.
pose proof Xt as(((E' &C' &_) &_) &_&Sp' &_).
unfold YF in E';rewrite Ec in E';injection E' as<-;rewrite Cc in C';injection C' as<-.
exact(conj(YfYw start t child cr _ root _ Xt)Sp').
Qed.

 
Theorem YfZ5 input ctxt s0 k(e t en mid:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first lower empty:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start Ybn en ->Yjf ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
rjb e ev rec tail l bs tx msg fence first en ->parked_packets en tail ->
evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->mapped t ->clock t<=clock mid ->
(forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
Yec entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->Ywz en a) ->
(forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) ->
(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue en site u ->YN site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yaf r ->
YDd u bs tx msg fence first((ev,rec)::tail) ->YDd t' bs tx msg fence first((ev,rec)::tail)) ->
base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->lower<=clock t ->
FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->Yiq en ev ->YfYu start en ev rec tail root stack ->
YfYx(fun _ _=>True)start ->
Yvh start t bs tx msg fence first.
Proof.
intros D start At Geo N Ien Pk Run Ft Mt Tm P1 P2 Addr U Pw Cut Empty Fits Xb Prot.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof Ien as((Lx&Cx&_) &_&Ar).
pose proof Lx as(Sx&Px&_).
pose proof(proj1(proj1 Sx))as Ev.
assert(Ca:child_arena en rec).
{ destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sx))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Rp:YDd en bs tx msg fence first((ev,rec)::tail)).
{ split;[exact Cx|intros p r[E|I];[injection E as<- <-;exact(proj1 Px)|exact(proj1(proj2 Px)p r I)]]. }
assert(MGt:Yy t=Yy mid).
{ unfold Yy;rewrite(f_equal(@memory 64 HostMemory.HostMemory)Ft:memory t=memory mid),(f_equal(@globals 64 HostMemory.HostMemory)Ft:globals t=globals mid);reflexivity. }
destruct(YfZ1(fun _ _=>True)start en mid lower ev rec tail root stack empty(fun _ _ _ _ _ _ _=>I)Ms Addr U Pw At ltac:(lia)Empty Ca Geo Ar Fits Xb(fun _ _ _=>I)Prot Run)
as(child' &cr' &Xm&Km).
apply(YfYk input ctxt s0 k e t en mid root stack ev rec tail l bs tx msg fence first D At Geo N Ien Pk Run Ft Mt P1 P2).
- intros a A Na;rewrite(f_equal fst MGt:memory t=memory mid);exact(Km a A Na).
- intros child cr Ec Cc.
pose proof(YfYv start mid t child' cr' _ root _ MGt Tm Xm)as Xt.
pose proof Xt as(((E' &C' &_) &_) &_&Sp' &_).
unfold YF in E';rewrite Ec in E';injection E' as<-;rewrite Cc in C';injection C' as<-.
exact(conj(YfYw start t child cr _ root _ Xt)Sp').
Qed.



Import QbI QjE Qk5 Qbw Qet QbM Qav.
 
Theorem YfZ6 input ctxt s0 k(e t:state 64 HostMemory.HostMemory)f0 root stack ev rec tail l bs tx msg fence first ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
reached QG.entry_call start(Yh f0)e ->mapped e ->
nested_frames root stack((ev,rec)::tail) ->Yjf ev rec tail ->
(forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjb e ev rec tail l bs tx msg fence first)site f args) ->
xinv ev rec tail l e ->Ycp e bs tx msg fence first((ev,rec)::tail) ->Yad e ev ->Y8 e ->
parked_packets e tail ->YfYu start e ev rec tail root stack ->
(forall en,reached(Yh f0)e(Yh guestFn_generic_call)en ->Yiq en ev) ->
(forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
Yec entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->Ywz en a) ->
(forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) ->
(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue en site u ->YN site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yaf r ->
YDd u bs tx msg fence first((ev,rec)::tail) ->YDd t' bs tx msg fence first((ev,rec)::tail)) ->
base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->lower<=clock t ->
evaluate(Yh f0,e)=(Some(panSem.Return ret),t) ->
rj_inv e ev rec tail l bs tx msg fence first t \/Yvh start t bs tx msg fence first.
Proof.
intros D start Kind Root M N Geo Writers Le Ce Bfe Bae Pke Xbe Fits P1 P2 Addr U Pw Cut Run.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YfYa start e t f0 root stack ev rec tail l bs tx msg fence first ret Kind Cs Root M N Writers Le Ce Bfe Bae Run)
as(en&mid&flag&Inner&Call&Qg&Ien&One&Rej).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1];[right|left;exact(Rej F1)].
subst flag.
assert(At:reached QG.entry_call start Ybn en)by exact(Yn _ _ _ _ _ _ Root Inner).
pose proof(One eq_refl)as Ft.
pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ya6 _ _ _ _ _ _ _ _ Inner Run Call)as Tm.
pose proof Ien as((Len&_&Oen) &_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(High:forall a,w2n ev+280<=w2n a ->memory en a=memory e a).
{ intros a A;apply Oen;split;[right;exact A|intro E;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia]. }
pose proof Le as(_& (_&Tl&_) &_).
pose proof(YfSu e en root stack ev rec tail N Tl Pke High)as Pken.
destruct Xbe as(_&_&Sp&La&Pb).
destruct(YUV start e en root stack ev rec tail N Sp La(YaE _ _ _ _ Inner)Oen)as(Spn&Lan).
assert(Xbn:YfYu start en ev rec tail root stack).
{ split;[exact(proj1 Len)|split;[exact N|split;[exact Spn|split;[exact Lan|]]]].
rewrite(YfFu e en root stack ev rec tail N High);exact Pb. }
destruct(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D At(or_introl eq_refl))as(empty&Empty).
exact(YfZ4 input ctxt s0 k e t en mid root stack ev rec tail l bs tx msg fence first lower empty
D At Geo N Ien Pken Call Ft Mt Tm P1 P2 Addr U Pw Cut Empty(Fits en Inner)Xbn Qg).
Qed.



Import Q7S.
 
Theorem YfZ7 {F}(start e t:state 64 F)f0 root stack ev rec tail l bs tx msg fence first exn:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
nested_frames root stack((ev,rec)::tail) ->
(forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))e(rjb e ev rec tail l bs tx msg fence first)site f args) ->
xinv ev rec tail l e ->Ycp e bs tx msg fence first((ev,rec)::tail) ->Yad e ev ->Y8 e ->
evaluate(Yh f0,e)=(Some(Exception(strlit "EvmErr")exn),t) ->
rj_inv e ev rec tail l bs tx msg fence first t.
Proof.
intros Kind Cs Root M N Writers Lx Cx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Ykw(Yh f0))=fst(Ykw(Yot op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op&Op&Args).
assert(Cut:prefix_target Yg6[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ykw(Yh f0)))QDW.after_started))
by(destruct Kind as[->| ->];reflexivity).
assert(Ie:rjb e ev rec tail l bs tx msg fence first e)by(split;[split;[exact Lx|split;[exact Cx|intros a _;reflexivity]]|exact(conj Bf Ba)]).
destruct(YfSn op _ e t exn Op Args Cut M Run)as[Early|(pre&en&mid&Prefix&Data&Inner&_&Throw&End)].
- exact(proj1(YfYZ start e t e f0 root stack ev rec tail l bs tx msg fence first _ Kind Cs Root M N Writers Ie Early eq_refl)).
- pose proof(YfYZ start e pre e f0 root stack ev rec tail l bs tx msg fence first None Kind Cs Root M N Writers Ie Prefix Logic.I)as Ipre.
assert(Ien:rjb e ev rec tail l bs tx msg fence first en).
{ apply(YfYV e pre en root stack ev rec tail l bs tx msg fence first N(eq_sym Data));
[rewrite(Qbi.YbD _ _ _ _ Inner),(proj1(evaluate_invariants _ _ _ _ Prefix));reflexivity
|rewrite(Qbh.reached_byte_order _ _ _ _ Inner),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Prefix))));reflexivity|exact Ipre]. }
pose proof Ien as((Len&Cen&_) &_&Aen).
pose proof Len as(Sx&_).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le&_)).
destruct(proj1(proj2 Sx))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
pose proof(YfYe en mid e root stack ev rec tail l bs tx msg fence first exn(path_mapped _ _ _ _ M Inner)N Aen Ca(proj1 Ien)Throw)as Im.
apply(YTE e mid t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 F)End)|exact(f_equal(@be 64 F)End)|exact Im].
unfold Yy;rewrite(f_equal(@memory 64 F)End:memory t=memory mid),(f_equal(@globals 64 F)End:globals t=globals mid);reflexivity.
Qed.

Import Qzg Qba.
 
Theorem YfZ8 {F}(start s t:state 64 F)bs tx msg fence first:
Yl t=Yl s ->clock t<=clock s ->
Yvh start s bs tx msg fence first ->Yvh start t bs tx msg fence first.
Proof.
intros SF Time((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&Banks).
pose proof(proj1 L)as(E&Cur&_).
assert(Cs:YaK s ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &Pk).
pose proof(CR ev rec tail Cs)as Cc.
assert(Mem:memory t=memory s)by exact(f_equal(@memory 64 F)SF).
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)SF).
assert(Dom:memaddrs t=memaddrs s)by exact(f_equal(@memaddrs 64 F)SF).
assert(Be:be t=be s)by exact(f_equal(@be 64 F)SF).
assert(MG:Yy t=Yy s)by(unfold Yy;rewrite Mem,G;reflexivity).
destruct(YfYv start s t ev rec tail root stack MG Time(conj L(conj Nest(conj Spill(conj Launch Banks)))))as(Lt&Nt&St&Lat&Bt).
pose proof(Yhg s t root stack ev rec tail l Nest MG Dom Xs)as Xt.
pose proof Xs as(_& (_&Tl&_) &_).
pose proof(YfSv s t root stack ev rec tail Nest Tl Mem Pk)as Pkt.
pose proof(Yko s t _ _ _ _ _ _ Mem G Dom Be Cc)as Ct.
pose proof(proj1 Lt)as(Et&Crt&_).
assert(Ct':YaK t ev rec tail)by exact(conj Et(conj Crt St)).
split;[split|].
- exists ev,rec,tail,root,stack;split;[exact Lt|split;[exact Nest|split;[exact St|split;[exact Lat|exact Bt]]]].
- intros ev' rec' tail'(E' &R' &C').
unfold YF in Et;rewrite Et in E';injection E' as<-;rewrite Crt in R';injection R' as<-.
pose proof(Yls t ev rec _ St _ C')as Eq2;injection Eq2 as<-.
exact(conj(ex_intro _ l Xt)Pkt).
- exact(YfTO t ev rec tail bs tx msg fence first Ct Ct').
Qed.
End QbEO.

Module QbEP.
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
Open Scope N_scope.
Import Parameters.
Import Qam QU QJ QT QN QaD QQ Qac QDS QXd Qyl Qdt Qbm QaJ QaX Qf5 QAM Qaa QdQ Qb4.
Local Opaque evaluate Yi.
Lemma YfZ9 {F} root(start s z:state 64 F)op exn:
op=244 \/op=250 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->
reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")exn),z) ->
exists en t,reached root start(Yh(Yaz op))en/\
Yl en=Yl s/\evaluate(Yh(Yaz op),en)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Ygc(n2w op)dispatcher=Some(n,Some(handler_leaf(YYy op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YFy _ _ _ _ _ _ _ R O At)as Leaf.
destruct(Yk4 _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
unfold handler_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite C in Run.
destruct(lookup_code(a:=64)Yi(YYy op) [])as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Fn:FLOOKUP Yi(YYy op)=Some([], (Yh(Yaz op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Entry:QJ.entry_call s(YYy op)[]p ls sh)by(exists[];rewrite C;auto).
assert(B:p=Yh(Yaz op)).
{ assert(Look:lookup_code(code s)(YYy op)[]=Some(p,(ls,sh)))by(now rewrite C).
exact(Yai _ _ _ _ _ _ _ _ _ C Fn Look). }
subst p.
set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh(Yaz op),en))as[[res|]u]eqn:Body in Run;
[destruct res as[| | | |v|tag payload|evt]|];try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-.
exists en,u;split.
+eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
+exact(conj eq_refl(conj Body eq_refl)).
Qed.
End QbEP.

Module QbEQ.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp Qah ProtectedGlobal QbX Qae.
Import QdB Qak QeV QjR Qkr QkD QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QbF Qlu Qbq Qag Qj7 QkW QiV.

Import QdH QQC QSo Qmw QdX QUU QU7 QSy QVb QSp QAC Qi8 Qjv Qqi QPs QpU QBl Qad4 QGi Qgl QkM QbA9 Q5f QGK Qd4 QdL QBo QGQ Qnr Qzm Qrb QwR QbI QaG Qce QnO QBk QbZ Qbn Qb4 QNm QA5 Qkn Qd9 QJp QLg QkA QcO Qaf Qau Qa4 Qcm Qbe QHT QO6 QN4 Qym QtZ Qkw QqE QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qgy Qd3 QaJ Qat QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ Qaqc QHS QwY Qcg Qqm QtM Qro Qbz.

Import Qbc QN2 QaS Qad Qb3 QU8 QaX Qc4 Qj8 Qfb QAf QcZ QjZ QoN QfN QwG QiP Qkm Qaq QRN QbP Qet QbDP QFh QkN QgA Qav QbY Qba Qh7 Qqx QbB Qcz Qai QG Qaa Qaj QQ QaE Qzg QeN QqG.
Import SourceSemantics.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QaE QfU QsB QJ QQB.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA QbY.

Import QHT Qoy QdB Qkf Qeo QxW QV9 QcZ QVu QIu QPs QI8 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qcg Qd4 Qqm QkD QpU QaU QeV QjR QaF.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QkM QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q0Z Qyx Q50 QbD8.
Import Qiw Qd8 QRN Qet QwG QPM QoN QfN QbD7 QbCy Qa3 QbU QEo QCd Qo2 Qae QbJ Qjd Qel Qbg Qbw QbD6 QbCx QbAJ QyK Qhw Qm6 Qa2 Qbq QJs Qj8 Qh7 Qqx Qfb Qx6 Qi7 QDe QlH Qh2 QbM QeF QD8 Qng QUX QtM Qb3 QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QeN Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QDw ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QbDQ QaiI QbM QQN Qj3 QoU Qac Qag QadS QBc QdX Qfv Qb3z QdB QbDC QbDS QbP QoN QcA QoQ Qap QiU Qgp Qbi QU8 QbDT Qxm QjU Qmi QsJ Q48 Qjt QaS QbDV Qj4 QdG QaU QN QT QJ Qah Qce QaF Qaa Qab Qao QbBO Qsk QqG QbDW QBp Qkl QeN QfN QRN QQ Qk4.
Open Scope N_scope.
Import QbEO QqH Q7S QbEM QWI QbDX Qiu QbEP QaJ QnH Qbn QbT QaM Qzg Qb4 QaX Qbm Qps Qjo QaD Qf5.
Local Opaque Yi guestAst evaluate dispatcher.

Local Lemma YfZA op:(op=244 \/op=250) ->
exists f,(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) /\Yh(Yaz op)=Yh f.
Proof. intros[->| ->];[exists guestFn_op_delegatecall|exists guestFn_op_staticcall];auto. Qed.

 
Lemma YfZB {F}(a u out:state 64 F)root stack ev rec tail l bs tx msg fence first exn:
mapped u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l u ->Ycp u bs tx msg fence first((ev,rec)::tail) ->
Yeb a u ev rec ->FLOOKUP(locals u)(strlit "err")=Some exn ->evaluate(YvR,u)=(None,out) ->
xinv ev rec tail l out/\Ycp out bs tx msg fence first((ev,rec)::tail) /\Yeb a out ev rec.
Proof.
intros Mu N Xu Cz Oz Er Handler.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YfBH u out root stack ev rec tail l exn Mu N Xu Er Handler)as Xo.
destruct(Yhs u out exn(proj1 Mu)Er Handler)as(err&ls&u' &v& -> &Arg&Body&End).
set(entry':=set_locals ls(dec_clock u))in*.
pose proof Xu as(((Evu&Curu&Emu&_) &_&_) &_).
destruct(YnI entry' u' ev rec err v(map strlit["heap_ptr";"bs";"ts"])ltac:(vm_compute;reflexivity)Mu Emu Evu Curu Fe Gap Arg Body)as(Keys&Keep).
pose proof(YcD u ev rec(proj1 Xu))as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Gen:forall x,(w2n x<w2n rec \/(w2n rec+104<=w2n x/\w2n x<w2n ev) \/w2n ev+280<=w2n x \/x=(ev+n2w 136)%w) ->YeC ev rec x).
{ intros x X;split;[intros i I E;subst x;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];
(destruct X as[X|[X|[X|X]]];[rewrite Off in X by lia;lia|rewrite Off in X by lia;lia|rewrite Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite !Off in X by lia;lia])|].
intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(MemO:memory out=memory u')by exact(f_equal(@memory 64 F)End).
assert(GO:globals out=globals u')by exact(f_equal(@globals 64 F)End).
assert(DomO:memaddrs out=memaddrs u')by exact(f_equal(@memaddrs 64 F)End).
assert(BeO:be out=be u')by exact(f_equal(@be 64 F)End).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom' &_&Be' &_).
split;[exact Xo|split].
+apply(Yko u' out _ _ _ _ _ _ MemO GO DomO BeO).
destruct Cz as(owns&Rt&Res).
pose proof Rt as(hz&_&_&_&Hz&Ahz&Hiz&_).
change(w2n Yz)with scratchStart in Hiz.
exists owns;split.
*apply(YFz u u' bs tx msg fence first hz hz owns Rt Hz);
[unfold Yo in*;rewrite(Keys(strlit "heap_ptr")ltac:(cbn;tauto));exact Hz|exact Ahz|change scratchStart with(w2n Yz)in Hiz;lia
|exact(Keys(strlit "bs")ltac:(cbn;tauto))|exact(Keys(strlit "ts")ltac:(cbn;tauto))|exact Dom'|exact Be'|].
intros c A;apply Keep;apply Gen;left;lia.
*intros p r I b len Seg.
pose proof Xu as(_& (ActU&TlU&_) &_).
destruct I as[E|I].
-- injection E as E1 E2;subst p r.
pose proof ActU as(tab&keys&nodes&ord&cp&size&stride&P136&_&Order&_&Rb&_).
pose proof Order as(O1&O2&O3&O4&O5).
apply(Res ev rec(or_introl eq_refl)b len);apply(YBJ u u' ev tab b len P136);[|intros i Ii|exact Seg].
++apply Keep;apply Gen;right;right;right;reflexivity.
++apply Keep;apply Gen;right;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
-- destruct(Ylv _ _ _ _ _ N p r I)as(Above&Frq).
pose proof(YeK u p r(TlU p r I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
apply(Res p r(or_intror I)b len);apply(YBJ u u' p tab' b len Q136);[|intros i Ii|exact Seg].
++apply Keep;apply Gen;right;right;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
++apply Keep;apply Gen;right;right;left;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
+pose proof(Ye1E entry' u' ev rec err v Mu Fe Gap(proj1(proj1 Xu))Arg Body)as Ou.
intros c A;rewrite MemO,(Ou c A);exact(Oz c A).
Qed.


Import QjE Qk5 Qbw QbU Qy3 Qbn QbM Qet QbDP Qba QbY QgA QaJ Qat QaE.
Local Opaque Yi guestAst evaluate dispatcher.
Import QxX Qcz Qcm.
Local Opaque Yi guestAst evaluate dispatcher.
 
Theorem launch_step input ctxt s0 k lower bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall s,reached QG.entry_call start Yca s ->mapped s ->Yaya s) ->
(forall(h:state 64 HostMemory.HostMemory)f0 ev rec tail l,reached QG.entry_call start(Yh f0)h ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
forall site f args,Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(YdK(Yh f0))h(rjb h ev rec tail l bs tx msg fence first)site f args) ->
(forall(h:state 64 HostMemory.HostMemory)f0 en ev,reached QG.entry_call start(Yh f0)h ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->YF h ev ->
reached(Yh f0)h(Yh guestFn_generic_call)en ->Yiq en ev) ->
(forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
Yec entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->Ywz en a) ->
(forall ev rec tail(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) ->
(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue en site u ->YN site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yaf r ->
YDd u bs tx msg fence first((ev,rec)::tail) ->YDd t' bs tx msg fence first((ev,rec)::tail)) ->
forall(x y:state 64 HostMemory.HostMemory)j pc(b:word 8),reached QG.entry_call start Yca x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->lower+1<=clock y ->Yvh start x bs tx msg fence first ->
source_work YI YV(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
(w2n b=244 \/w2n b=250) ->(forall ev,YF(dec_clock x)ev ->Yad(dec_clock x)ev) ->
Yvh start y bs tx msg fence first.
Proof.
intros D start U P Layout Writers Fits P1 P2 x y j pc b Loop On Step Time Live W NC Pc Fetch Op Placed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Cs0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeQ x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YV(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(evaluate_clock _ _ _ _ Step)as Clk;change(clock y<=clock x-1)in Clk.
pose proof(YfYE start x bs tx msg fence first Live)as Rd.
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&Banks).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaK(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &Pk).
pose proof(CR ev rec tail Cs)as Cc.
assert(Geo:Yjf ev rec tail).
{ apply(Layout x Loop(path_mapped _ _ _ _ M Loop));exact(conj Ev(conj Cur(Yip(dec_clock x)x ev rec _ eq_refl Spill))). }
destruct(YnJ(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Ykv(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybm(Ya5(dec_clock x))pc)in*.
assert(Bn:eval en Yaq=Some(ValWord(n2w(w2n b))))by(change(eval en Yaq=Some(ValWord(n2w(w2n byte))))in B0;rewrite<-Eq in B0;exact B0).
assert(Men:mapped en)by exact Mx.
pose proof(YlR YV(dec_clock x)(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Step W NC Pc)as SiteL.
destruct(YaN YI YA en)as(kk&W2).
pose proof(YiO _(dec_clock x)en u _(proj1 Men)SiteL Bn Call)as DL.
assert(Hop:Ya(Ya0 en(n2w(w2n b)))(strlit "op")(n2w(w2n b))).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
pose proof(Ymq start x Yca(lower+1)M(Yae _ _ _ D)U P eq_refl Loop ltac:(lia))as Arena.
pose proof(Placed ev Ev)as Buf.
pose proof Xs as(_& (_&Tl&_) &_).
assert(Facts:forall h,Yl h=Yl(Ya0 en(n2w(w2n b))) ->clock h<=clock(dec_clock x) ->
mapped h/\YF h ev/\memory h=memory(dec_clock x) /\xinv ev rec tail l h/\Ycp h bs tx msg fence first((ev,rec)::tail) /\
Yad h ev/\Y8 h/\parked_packets h tail/\YfYu start h ev rec tail root stack).
{ intros h En Ch.
assert(Mem:memory h=memory(dec_clock x))by exact(f_equal(@memory 64 _)En).
assert(Gl:globals h=globals(dec_clock x))by exact(f_equal(@globals 64 _)En).
assert(Dom:memaddrs h=memaddrs(dec_clock x))by exact(f_equal(@memaddrs 64 _)En).
assert(Bh:be h=be(dec_clock x))by exact(f_equal(@be 64 _)En).
assert(MG:Yy h=Yy(dec_clock x))by(unfold Yy;rewrite Mem,Gl;reflexivity).
assert(Cdh:panSem.code h=panSem.code(dec_clock x))by exact(f_equal(@panSem.code 64 _)En).
split;[split;[rewrite Cdh;exact(proj1 Mx)|rewrite Dom;exact(proj2 Mx)]|].
split;[unfold YF in*;rewrite Gl;exact Ev|split;[exact Mem|split;[exact(Yhg(dec_clock x)h root stack ev rec tail l Nest MG Dom Xs)|]]].
split;[exact(Yko(dec_clock x)h _ _ _ _ _ _ Mem Gl Dom Bh Cc)|split;[exact(Yen(dec_clock x)h ev MG Buf)|]].
split;[unfold Y8,YaL in*;rewrite Gl;exact Arena|split;[exact(YfSv(dec_clock x)h root stack ev rec tail Nest Tl Mem Pk)|]].
exact(YfYv start(dec_clock x)h ev rec tail root stack MG Ch(conj L(conj Nest(conj Spill(conj Launch Banks))))). }
destruct(Yhj en u _ kk(proj1 Men)Bn Call W2)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- destruct(Yet8 YV(dec_clock x)(Ya0 en(n2w(w2n b)))z(w2n b)rv Op(proj1 Men)Hop DL Run)as(h&t&value&AtH&En&HRun&HEnd).
destruct(YfZA(w2n b)Op)as(f0&Kind&Fb).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Iter AtH)as RootG.
destruct(Facts h En(YaE _ _ _ _ AtH))as(Mh&Evh&Mem&Xh&Chn&Bfh&Bah&Pkh&Xbh).
pose proof(Ya6 _ _ _ _ _ _ _ _ AtH Step HRun)as Ty.
assert(SF:Yl y=Yl t)by(rewrite End;exact HEnd).
destruct(YfZ6 input ctxt s0 k h t f0 root stack ev rec tail l bs tx msg fence first value lower D Kind RootG Mh Nest Geo
(Writers h f0 ev rec tail l RootG Kind)Xh Chn Bfh Bah Pkh Xbh(fun en' R=>Fits h f0 en' ev RootG Kind Evh R)P1(P2 ev rec tail)
(Yae _ _ _ D)U P ltac:(lia)HRun)as[Rj|Full].
+destruct Rj as(Xt&Ct&Ot).
assert(MGy:Yy y=Yy t)by(unfold Yy;rewrite(f_equal(@memory 64 _)SF:memory y=memory t),(f_equal(@globals 64 _)SF:globals y=globals t);reflexivity).
pose proof(Yhg t y root stack ev rec tail l Nest MGy(f_equal(@memaddrs 64 _)SF)Xt)as Xy.
pose proof(Yko t y _ _ _ _ _ _(f_equal fst MGy)(f_equal snd MGy)(f_equal(@memaddrs 64 _)SF)(f_equal(@be 64 _)SF)Ct)as Cy.
assert(Oy:Yeb(dec_clock x)y ev rec)by(intros a A;rewrite(f_equal fst MGy:memory y=memory t),(Ot a A);exact(f_equal(fun mm=>mm a)Mem)).
exact(YfYG start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy).
+exact(YfZ8 start t y bs tx msg fence first SF ltac:(lia)Full).
- destruct(YfZ9 YV(dec_clock x)(Ya0 en(n2w(w2n b)))z(w2n b)exn Op(proj1 Men)Hop DL Run)as(h&t&AtH&En&HRun&HEnd).
destruct(YfZA(w2n b)Op)as(f0&Kind&Fb).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Iter AtH)as RootG.
destruct(Facts h En(YaE _ _ _ _ AtH))as(Mh&Evh&Mem&Xh&Chn&Bfh&Bah&Pkh&Xbh).
destruct(YfZ7 start h t f0 root stack ev rec tail l bs tx msg fence first exn Kind Cs0 RootG Mh Nest
(Writers h f0 ev rec tail l RootG Kind)Xh Chn Bfh Bah HRun)as(Xt&Ct&Ot).
lazymatch type of Handler with evaluate(_,?st)=_=>set(uu:=st)in*end.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Run Men).
assert(Mu:mapped uu)by exact Mz.
assert(MGu:Yy uu=Yy t).
{ exact(f_equal(@Yy _)HEnd). }
assert(Du:memaddrs uu=memaddrs t)by exact(f_equal(@memaddrs 64 _)HEnd).
assert(Bu:be uu=be t)by exact(f_equal(@be 64 _)HEnd).
pose proof(Yhg t uu root stack ev rec tail l Nest MGu Du Xt)as Xu.
pose proof(Yko t uu _ _ _ _ _ _(f_equal fst MGu)(f_equal snd MGu)Du Bu Ct)as Cu.
assert(Ou:Yeb(dec_clock x)uu ev rec)by(intros a A;rewrite(f_equal fst MGu:memory uu=memory t),(Ot a A);exact(f_equal(fun mm=>mm a)Mem)).
assert(Er:FLOOKUP(locals uu)(strlit "err")=Some exn).
{ unfold uu;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(YfZB(dec_clock x)uu u root stack ev rec tail l bs tx msg fence first exn Mu Nest Xu Cu Ou Er Handler)as(Xo&Co&Oo).
assert(MGy:Yy y=Yy u)by exact(f_equal(@Yy _)End).
pose proof(Yhg u y root stack ev rec tail l Nest MGy(f_equal(@memaddrs 64 _)End)Xo)as Xy.
pose proof(Yko u y _ _ _ _ _ _(f_equal fst MGy)(f_equal snd MGy)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Co)as Cy.
assert(Oy:Yeb(dec_clock x)y ev rec)by(intros a A;change(memory(Yl y)a=memory(dec_clock x)a);rewrite End;exact(Oo a A)).
exact(YfYG start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy).
Qed.









Import QdH QQC QSo Qmw QdX QUU QU7 QSy QVb QSp QAC Qi8 Qjv Qqi QPs QpU QBl Qad4 QGi Qgl QkM QbA9 Q5f QGK.







Import QBo QGQ Qzm Qrb QwR QbI QaG Qce QnO QBk QbZ Qb4 QNm QA5 Qkn Qd9 QJp QLg QkA QcO Qau Qa4 Qcm QHT QO6 QN4 Qym QtZ Qkw QqE QJg Qtn QPM QbAA Qaql QCs Qgy Qd3 QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QaF Qjq Qep QaL QJ.
Import QkF QaA QcW Qbp Qah ProtectedGlobal QbX Qae.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ Qaqc QHS QwY Qqm QtM Qro Qbz.

Import Qbc QN2 QaS Qad QU8 Qfb QjZ QfN QwG QiP Qkm Qaq QRN QbP QbY Qba Qqx QbB Qai QG Qaa Qaj QQ QaE Qzg QeN QqG Q3k Qbn QiN Qcg QcZ Qc4 Qpd Qb8 QIg QUL QkN QYE QJN Qb3 QoN QAt Qh7 QFh QaX Qet Qj8 QgF QxX QSN QAf QbDP QgA QbDX QPb QKI QnH Qbe QbDa Q4m QwH QaR QmS QIi Q5m QTS QbDb QSk Qaz Qnt QTL QCi QbM Qav Qcz Qnz QE0 QCZ Qi7 QiR Qng QTj QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv Qa2 Qac.
Local Opaque Yi guestAst evaluate dispatcher.






 
End QbEQ.

Module QbER.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.


Import QY Qc0 Q5L Qac QaD QdU.
Local Opaque Yi.


Import Qa61.
Definition YfZC:=strlit "new_account_charged".










Fixpoint fee_test(p:prog 64):bool:=match p with
|panLang.Skip=>true
|If _ a b=>fee_test a&&fee_test b
|DecCall k _ _ _ q=>bool_decide(k<>YfZC) &&fee_test q
|Seq(Assign Local k(Const one)) (Call(Some(None,None))f[Const amount])=>
bool_decide(k=YfZC) &&bool_decide(one=n2w 1) &&bool_decide(f=strlit "charge_state_gas") &&bool_decide(amount=n2w 183600)
|_=>false end.




Fixpoint new_account_test(p:prog 64):option(prog 64):=
match p with
|Dec k _ e q=>if bool_decide(k=YfZC)then
match e,q with Const w,Seq test _=>if bool_decide(w=n2w 0)then Some test else None|_,_=>None end
else new_account_test q
|DecCall _ _ _ _ q|Seq _ q=>new_account_test q
|_=>None end.
End QbER.

Module QxQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.


Import QY Qc0 Q5L Qac QaD QdU.
Local Opaque Yi.


Import Qa61 QbER QaN Qhu QJ Qaf Qig Qbi.
Definition call_root:=Yh guestFn_op_call.
Definition fee_mark(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=YfZC)|_=>false end.


Definition Yzr:exp 64:=Cmp NotEqual(Var Local(strlit "insufficient")) (Const(n2w 0)).
Definition YbX(p:prog 64):=match p with Seq(If(Cmp NotEqual(Var Local k)_)_ _)_=>bool_decide(k=strlit "insufficient")|_=>false end.
















Import Qa5x Ql5 Qgu QQ Qat QaE.
End QxQ.

Module Q2y.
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
Import Qa7c Qa7e Q2N Qa6 QaK QaG Qa7f Qgs Qhq Qwl Q3M QfU Qav QU5 QTv Qay QKJ Qa7g Q8y QrC QbD QmJ Qa7h Qa7i Qa7k Q71 Qa7l Q6s Qa3K Qy5 Qbr Qbv QmP Qb3A QcH QaP.

Definition YfZD(x:mlstring)(e:exp 64)(lo hi:N):option(N*N):=
match e with
|panLang.Const c=>Some(w2n c,w2n c)
|Op asm.Add[Var Local y;panLang.Const c]=>if bool_decide(y=x) && (hi+w2n c<?dimword 64)then Some(lo+w2n c,hi+w2n c)else None
|_=>None end.
Fixpoint vrange(x:mlstring)(p:prog 64)(lo hi:N){struct p}:option(N*N):=
match p with
|Seq a b=>match vrange x a lo hi with Some(l,h)=>vrange x b l h|None=>None end
|If _ a b=>match vrange x a lo hi,vrange x b lo hi with Some(l1,h1),Some(l2,h2)=>Some(N.min l1 l2,N.max h1 h2)|_,_=>None end
|Dec y _ _ b=>if bool_decide(y=x)then None else vrange x b lo hi
|DecCall y _ _ _ b=>if bool_decide(y=x)then None else vrange x b lo hi
|Assign Local y e=>if bool_decide(y=x)then YfZD x e lo hi else Some(lo,hi)
|_=>if QaP.framed x p then Some(lo,hi)else None
end.
 
Fixpoint pvrange(x:mlstring)(mk:prog 64->bool)(p:prog 64)(lo hi:N){struct p}:option(N*N):=
if mk p then Some(lo,hi)else match p with
|Seq a b=>match vrange x a lo hi with Some(l,h)=>pvrange x mk b l h|None=>None end
|Dec y _ e b=>if bool_decide(y=x)then match e with panLang.Const c=>pvrange x mk b(w2n c)(w2n c)|_=>None end else pvrange x mk b lo hi
|DecCall y _ _ _ b=>if bool_decide(y=x)then None else pvrange x mk b lo hi
|_=>None end.

Lemma YfZE {F}(s t:state 64 F)k y:k<>y ->FLOOKUP(locals(YcQ s t k))y=FLOOKUP(locals t)y.
Proof. intros N;unfold YcQ;cbn[set_locals locals];rewrite YcLP;destruct(decide(k=y));[contradiction|reflexivity]. Qed.
Lemma YfZF(y x:mlstring):bool_decide(y=x)=false ->y<>x.
Proof. intros B E;subst;rewrite(proj2(bool_decide_spec(x=x))eq_refl)in B;discriminate B. Qed.



Lemma YfZG {F}(s:state 64 F)x e lo hi l h v:
YfZD x e lo hi=Some(l,h) ->eval s e=Some v ->(forall w,Ya s x w ->lo<=w2n w<=hi) ->
forall w,v=ValWord w ->l<=w2n w<=h.
Proof.
intros A Ev Pre w ->;destruct e;cbn[YfZD]in A;try discriminate A.
- injection A as<- <-;cbn[eval]in Ev;injection Ev as Ew;subst;lia.
- repeat(lazymatch type of A with context[match ?z with _=>_ end]=>destruct z eqn:?;try discriminate A end).
match goal with B:(bool_decide(_=x) &&_)%bool=true|- _=>apply andb_true_iff in B as(B1&B2)end.
apply bool_decide_spec in B1;subst;apply N.ltb_lt in B2.
injection A as<- <-.
cbn[eval extra.OPT_MMAP]in Ev;destruct(FLOOKUP(locals s)x)as[[[w1]| |]|]eqn:X;cbn in Ev;try discriminate Ev.
injection Ev as Ew;rewrite(proj1 WORD_ADD_0)in Ew;subst w.
pose proof(Pre w1 X)as R;lazymatch goal with|- _<=w2n(w1+?c)%w<=_=>
pose proof(Yq w1(w2n c)ltac:(lia))as Q;rewrite n2w_w2n in Q;rewrite Q;lia end.
Qed.

Ltac range_fallback x V E Pre:=
cbn[vrange]in V;destruct(QaP.framed x _)eqn:Fr in V;[injection V as<- <-|discriminate V];
intros w W;apply Pre;unfold Ya in*;rewrite<-(QaP.Ybk _ _ Fr _ _ _ E Logic.I);exact W.

Lemma YfZH {F} x:forall p(s t:state 64 F)lo hi l h,vrange x p lo hi=Some(l,h) ->evaluate(p,s)=(None,t) ->
(forall w,Ya s x w ->lo<=w2n w<=hi) ->forall w,Ya t x w ->l<=w2n w<=h.
Proof.
induction p as[|m sh e b IHp|vk m e|m po es|e1 e2|e1 e2|e1 e2|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e b IHp| | |r f es|m sh f es b IHp|f a1 a2 a3 a4|ei e|e|os vk m e|os e1 e2| |m1 m2];
intros s t lo hi l h V E Pre.
all:try(range_fallback x V E Pre;fail).
-   cbn[vrange]in V;destruct(bool_decide(m=x))eqn:B in V;[discriminate V|apply YfZF in B].
destruct(YdU _ _ _ _ _ _ E)as(v&u&_&Run& ->).
intros w W;unfold Ya in W;rewrite YfZE in W by exact B.
apply(IHp _ u lo hi l h V Run);[|exact W].
intros w' W';apply Pre;unfold Ya in*;rewrite Ygt in W' by exact B;exact W'.
-   destruct vk.
+cbn[vrange]in V;destruct(bool_decide(m=x))eqn:B in V.
*apply bool_decide_spec in B;subst m;destruct(YcX _ _ _ _ E)as(v&Ev& ->).
intros w W;unfold Ya in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W.
destruct(decide(x=x))as[_|N];[|contradiction N;reflexivity];injection W as ->.
exact(YfZG s x e lo hi l h _ V Ev Pre w eq_refl).
*injection V as<- <-;apply YfZF in B;destruct(YcX _ _ _ _ E)as(v&Ev& ->).
intros w W;apply Pre;unfold Ya in*;rewrite Ygt in W by exact B;exact W.
+range_fallback x V E Pre.
-   cbn[vrange]in V;destruct(vrange x p1 lo hi)as[[l1 h1]|]eqn:V1 in V;[|discriminate V].
destruct(Ya4 _ _ _ _ E)as(u&E1&E2);exact(IHp2 u t l1 h1 l h V E2(IHp1 s u lo hi l1 h1 V1 E1 Pre)).
-   cbn[vrange]in V;destruct(vrange x p1 lo hi)as[[l1 h1]|]eqn:V1 in V;[|discriminate V].
destruct(vrange x p2 lo hi)as[[l2 h2]|]eqn:V2 in V;[|discriminate V];injection V as<- <-.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w0]| |]|];try discriminate E;destruct(negb _).
+intros w W;pose proof(IHp1 s t lo hi l1 h1 V1 E Pre w W);lia.
+intros w W;pose proof(IHp2 s t lo hi l2 h2 V2 E Pre w W);lia.
-   cbn[vrange]in V;destruct(bool_decide(m=x))eqn:B in V;[discriminate V|apply YfZF in B].
destruct(Yhk _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&u&_&_&_&Body& ->).
intros w W;unfold Ya in W;rewrite YfZE in W by exact B.
apply(IHp _ u lo hi l h V Body);[|exact W].
intros w' W';apply Pre;unfold Ya in*;rewrite Ygt in W' by exact B;cbn[set_locals locals]in W';exact W'.
Qed.

Lemma YfZI {F} x mk target(u:state 64 F)p s:caller_path mk target u p s ->forall lo hi l h,
pvrange x mk p lo hi=Some(l,h) ->(forall w,Ya s x w ->lo<=w2n w<=hi) ->forall w,Ya u x w ->l<=w2n w<=h.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros lo hi l h V Pre;cbn[pvrange]in V.
- destruct target;cbn[pvrange]in V;rewrite Mk in V;injection V as<- <-;exact Pre.
- rewrite Mk in V;destruct(bool_decide(k=x))eqn:B in V.
+apply bool_decide_spec in B;subst k;destruct e;try discriminate V.
apply(IH _ _ l h V);intros w1 W;unfold Ya in W;cbn[set_var set_locals locals]in W;rewrite FLOOKUP_UPDATE in W.
destruct(decide(x=x))as[_|N];[|contradiction N;reflexivity];injection W as ->.
cbn[eval]in Ev;injection Ev as ->;lia.
+apply YfZF in B;apply(IH _ _ l h V);intros w W;apply Pre;unfold Ya in*;rewrite Ygt in W by exact B;exact W.
- rewrite Mk in V;destruct(vrange x a lo hi)as[[l1 h1]|]eqn:V1 in V;[|discriminate V].
exact(IH l1 h1 l h V(YfZH x a s mid lo hi l1 h1 V1 Ev Pre)).
- rewrite Mk in V;destruct(bool_decide(k=x))eqn:B in V;[discriminate V|apply YfZF in B].
apply(IH _ _ l h V);intros w W;apply Pre;unfold Ya in*;rewrite Ygt in W by exact B;cbn[set_locals locals]in W;exact W.
Qed.

 
Fixpoint spine_framed(x:mlstring)(mk:prog 64->bool)(p:prog 64):bool:=if mk p then true else match p with
|Seq a b=>QaP.framed x a&&spine_framed x mk b|Dec k _ _ b=>negb(bool_decide(k=x)) &&spine_framed x mk b
|DecCall k _ _ _ b=>negb(bool_decide(k=x)) &&spine_framed x mk b|_=>true end.
Lemma YfZJ {F} x mk target(u:state 64 F)p s:caller_path mk target u p s ->spine_framed x mk p=true ->
FLOOKUP(locals u)x=FLOOKUP(locals s)x.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros K;[reflexivity| | |];cbn[spine_framed]in K;rewrite Mk in K;apply andb_true_iff in K as(K1&K2).
- rewrite(IH K2);apply Ygt;apply YcLR in K1;congruence.
- rewrite(IH K2);exact(QaP.Ybk x a K1 _ _ _ Ev Logic.I).
- rewrite(IH K2);rewrite Ygt;[reflexivity|apply YcLR in K1;congruence].
Qed.
End Q2y.

Module QD5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Open Scope N_scope.
Import QdU Qdt QfG Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 QfU QsB QQB.


Import Q4S Q5j Qjc QaCn QeX Qlw Qgv QdI QiZ QaH Qn8 QaD QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM Qec QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qoe Quy Qb9T QVT QlA Q58 QcN Q59 QyE Qku QOI QJA Qyy QKS QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA QbY.

Import QHT Qbu Qbm QdQ Qi3 QaO Qjq Qep QaL QaX QkF QcW Qbp Qah QbX Qf4.

Import Qhz Qao Qa8 QhL QeY Qlu QkW QiV Qnr QlJ QdH QQC QSo.

Import QUU QU7 QVb QA5 Qi8 Qjv Qqi Qd9.

Import Qoy Qkf Qeo QxW QV9 QcZ QVu QIu QPs QI8 QwY QoQ Qj7 Qmw Qae6 QSp QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qqm QkD QpU QaU QeV QjR.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q50 QbD8.
Import Qiw QRN Qet QwG QPM QoN QfN QbD7 QbCy QEo QCd Qae QbJ Qjd Qel QbD6 QbCx QbAJ Qhw Qm6 Qbq Qh7 Qqx Qfb QDe QlH QD8 Qng QUX QtM Qb3 QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QbDF QbDJ QbDL Q0y Qro QbDK QFZ Qa62 Qa3 Qe2 QbDI Qrj Q0Z QJs Qj8 QaB Qyx QbM Qk5 Qon QhY Qkd Qkw Qx6 Qi7 QeF Qbw Qbc QhP Qo2 Qh2 Qa2 Q7S QDW QoU QbDM QeN QbDC QkM.

Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qbr Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QbDN QdX QRT Qjs Qwe Qe8 QbDO QjP Qbh Qpm QDx Qd8 QqH QxQ QyK QjE Qbg QaN Qch QbU.
Local Opaque Yi guestAst evaluate dispatcher.
Definition cc_bnd f:=Ywq f||bool_decide(f=strlit "u256_is_zero") ||bool_decide(f=strlit "u256_lt") ||bool_decide(f=strlit "get_account").
Example cc_prefix_checked:
Yj3 Ypt(effect_function cc_bnd 5)(before_mark YbX(Yh guestFn_op_callcode))=true.
Proof. vm_compute;reflexivity. Qed.

 



Definition YRr:=match prefix_target YbX[] (Yh guestFn_op_callcode)with Some q=>q|None=>panLang.Skip end.
Definition YyZ:=match YRr with Seq(If _ a _)_=>a|_=>panLang.Skip end.

Import Qog Qay Qkw Qe8 QqE Qwe Qa9c.
Local Opaque Yi guestAst evaluate dispatcher.
 
Definition YfZK(p:prog 64):bool:=match p with
|panLang.Call(Some(None,None))f[Var Local k;Const c]=>bool_decide(f=strlit "set_retdata") &&bool_decide(k=strlit "empty") &&bool_decide(c=n2w 0)
|_=>false end.
Lemma YfZL p:YfZK p=true ->p=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");Const(n2w 0)].
Proof.
unfold YfZK;intro H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
rewrite !Bool.andb_true_iff in H;destruct H as((H1&H2) &H3);apply bool_decide_spec in H1,H2,H3;subst;reflexivity.
Qed.

Lemma YfZM {F}(x z o:state 64 F)root stack ev rec tail l bs tx msg fence first r:
mapped x ->nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");Const(n2w 0)],x)=(r,z) ->YaW r ->
rj_inv o ev rec tail l bs tx msg fence first z.
Proof.
intros Mx N(Lx&Cx&Ox)Run Flow.
pose proof(proj1(proj1 Lx))as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YDu F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YAd _(Ym7 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");Const(n2w 0)])Ck). }
assert(NR:Qay.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbC _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y6L entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(YfYO x(set_locals(locals x)u)o root stack ev rec tail l bs tx msg fence first N G D B
ltac:(intros a Away;apply Keep;intros i In;apply Away;cbn[Yjv List.In]in*;tauto)Lx Cx Ox)as(L1&C1&O1).
exact(conj L1(conj C1 O1)).
Qed.

Definition YfZN(p:prog 64):bool:=YfZK p||match p with panLang.Store a e=>Yvn Yjv a e|_=>false end.



 



Definition cc_pay:=match YRr with Seq(If _ _ b)_=>b|_=>panLang.Skip end.
Definition YfZO:=match YRr with Seq _ q=>q|_=>panLang.Skip end.
Example cc_tail_shape:YfZO=QDW.after_started.
Proof. vm_compute;reflexivity. Qed.


Import Qel QlW QaKt Q2y Qa7b QjP.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma YfZP {F} root(start s t:state 64 F)k sh a q:
code s=Yi ->reached root start(DecCall k sh(strlit "sat_word")a q)s ->evaluate(DecCall k sh(strlit "sat_word")a q,s)=(None,t) ->
exists en last,reached root start q en/\Yy en=Yy s/\code en=Yi/\evaluate(q,en)=(None,last) /\t=YcQ s last k.
Proof.
intros C R Run.
destruct(YcHi _ _ _ _ _ _ _ Run)as(en&last&Child&Rq& ->).
assert(Rd:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
assert(MC:Yy en=Yy s/\code en=Yi).
{ inversion Child;subst;[split;[reflexivity|exact C]|].
destruct(YBi s u(strlit "sat_word")a body ls _ _ Rd C H7 H8)as(Mz&Gz).
split;[transitivity(Yy u);[reflexivity|unfold Yy;rewrite Mz,Gz;reflexivity]
|transitivity(code u);[reflexivity|rewrite(evaluate_code_invariant _ _ _ _ H8);exact C]]. }
exists en,last;split;[exact(reached_child _ _ _ _ _ _ R Child)|split;[exact(proj1 MC)|split;[exact(proj2 MC)|split;[exact Rq|reflexivity]]]].
Qed.

Import QC2.
Definition dc_q(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition dc_sh(p:prog 64):=match p with DecCall _ sh _ _ _=>sh|_=>One end.
Definition dc_a(p:prog 64):=match p with DecCall _ _ _ a _=>a|_=>[]end.
Definition call_args(p:prog 64):=match p with panLang.Call _ _ a=>a|_=>[]end.
Example cc_pay_shape:
cc_pay=DecCall(strlit "is")(dc_sh cc_pay)(strlit "sat_word")(dc_a cc_pay)(dc_q cc_pay) /\
dc_q cc_pay=DecCall(strlit "isz")(dc_sh(dc_q cc_pay))(strlit "sat_word")(dc_a(dc_q cc_pay))(dc_q(dc_q cc_pay)) /\
dc_q(dc_q cc_pay)=DecCall(strlit "os")(dc_sh(dc_q(dc_q cc_pay)))(strlit "sat_word")(dc_a(dc_q(dc_q cc_pay)))(dc_q(dc_q(dc_q cc_pay))) /\
dc_q(dc_q(dc_q cc_pay))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q cc_pay))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q cc_pay))))(dc_q(dc_q(dc_q(dc_q cc_pay)))) /\
dc_q(dc_q(dc_q(dc_q cc_pay)))=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(call_args(dc_q(dc_q(dc_q(dc_q cc_pay))))).
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma YfZQ {F} root(start u m:state 64 F):
code u=Yi ->reached root start cc_pay u ->evaluate(cc_pay,u)=(None,m) ->
exists en flag mid,reached root start(Yh guestFn_generic_call)en/\Yy en=Yy u/\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid/\
FLOOKUP(locals m)(strlit "started")=Some flag.
Proof.
intros C R Run.
destruct cc_pay_shape as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(YfZP _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& ->).
rewrite E2 in R1,Run1;destruct(YfZP _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& ->).
rewrite E3 in R2,Run2;destruct(YfZP _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3&l3&R3&M3&C3&Run3& ->).
rewrite E4 in R3,Run3;destruct(YfZP _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4&l4&R4&M4&C4&Run4& ->).
rewrite E5 in R4,Run4.
destruct(Ydii _ _ _ e4 l4 Run4)as(b&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&_&Look&_);rewrite C4 in Look;apply Yaod in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yy e4=Yy u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
rewrite !YfZE by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
End QD5.

Module QQ1.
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
Import Parameters SourceSemantics.
Open Scope N_scope.








Import QtD QEr QDF QCq QwC QCD QDB QhE Qb8 QDw Qas Qa5 Qfi Qcp QbDQ QaiI QBc Qfv Qb3z QbDS QiU QMT QO1 QadS QoA.








Import QBo QGQ Qzm Qrb QwR QnO QbZ Qb4 QNm QJp QLg QkA Qcz Qai QcO QbB Qau Qcm Qbe Qcy Qh9 QW4 QDk.

Import QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QbAw QbAv QOa Qgu.

Import QlL QMS QuA Qnc Qda Qkg Qkn QBk.

Import Qeh QAe Qyl QkY.

Import QQN Qwg.

Import QxO QEW QxI.

Import QbT QaM Qy3 QbDT Qxm QjU Qmi Q48 Qjt QbDV Qj4 QdG Qce QbBO Qsk QBp QbDX.









Import QbA9 QO6 QN4 Qym QtZ QJg Qtn QbAA Qaql QCs QJa QJe QII QK3 QqB Qdy QKy Qaqc QHS.



Import QFh QkN Qc4 QAf QjZ.

Import QbEM QbDP QbDW QWI QbEN QoB QLR Qj3.


Import Qzg QdU Qdt QfG Qeg QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 QfU QsB QQB.


Import Q4S Q5j Qjc QaCn QeX Qlw Qgv QdI QiZ QaH Qn8 QaD QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM Qec QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qoe Quy Qb9T QVT QlA Q58 QcN Q59 QyE Qku QOI QJA Qyy QKS QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA QbY.

Import QHT Qbu Qbm QdQ Qi3 QaO Qjq Qep QaL QaX QkF QcW Qbp Qah QbX Qf4.

Import Qhz Qao Qa8 QhL QeY Qlu QkW QiV Qnr QlJ QdH QQC QSo.

Import QUU QU7 QVb QA5 Qi8 Qjv Qqi Qd9.

Import Qoy Qkf Qeo QxW QV9 QcZ QVu QIu QPs QI8 QwY QoQ Qj7 Qmw Qae6 QSp QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qqm QkD QpU QaU QeV QjR.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q50 QbD8.
Import Qiw QRN Qet QwG QPM QoN QfN QbD7 QbCy QEo QCd Qae QbJ Qjd QbD6 QbCx QbAJ Qhw Qm6 Qbq Qh7 Qqx Qfb QDe QlH QD8 Qng QUX QtM Qb3 QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QbDF QbDJ QbDL Q0y Qro QbDK QFZ Qa62 Qa3 Qe2 QbDI Qrj Q0Z QJs Qj8.

Import Qyx QbM Qk5 Qon QhY Qkd Qx6 Qi7 QeF Qbw Qbc QhP Qo2 Qh2 Qa2 QDW QoU QbDM QeN QbDC QkM.

Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP QqM Ql5 QaZ Qe5 Qx7 Qkl Qq7 Qbr Qag QcD QBN Qk4 Qbn Qa7 Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QJ QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QbDN QdX QRT Qjs QbDO Qpm QDx Qd8 QxQ QyK QjE Qbg QaN Qch QbU Qog Qay Qkw Qe8 QqE Qwe Qa9c Qel QlW QaKt Q2y Qa7b QjP QC2 QbEO QqH Q7S QD5 QcK QaB QbI Qbi Qbh.
Local Opaque Yi guestAst evaluate dispatcher.

Example cc_cut:prefix_target YbX[] (Yh guestFn_op_callcode)=Some YRr/\
YRr=Seq(If Yzr YyZ cc_pay)YfZO/\QcK.falls_through(If Yzr YyZ cc_pay)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 



Import QRT Qkw QqE Qwe Qa9c Qag Qbg QC2 QlW Qch QjP.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfZR {F} x f args(s w:state 64 F)tag ex:
evaluate(panLang.Call(Some(Some(Local,x),None))f args,s)=(Some(Exception tag ex),w) ->
exists b ls rt z,QJ.entry_call s f args b ls rt/\evaluate(b,set_locals ls(dec_clock s))=(Some(Exception tag ex),z) /\Yl w=Yl z.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag' exn|ev']|];try discriminate E.
- destruct(negb _)in E;[discriminate E|destruct(is_valid_value _ _ _ _);discriminate E].
- injection E as<- <- <-.
exists b,ls,rt,z;split;[exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Ck]]|split;[exact Bb|reflexivity]].
Qed.

Definition gen_mark(p:prog 64):bool:=match p with panLang.Call(Some(Some(Local,_),None))f _=>bool_decide(f=strlit "generic_call") |_=>false end.
Example cc_pay_cut:prefix_target gen_mark[]cc_pay=Some(dc_q(dc_q(dc_q(dc_q cc_pay)))) /\
evm_error_free(evm_safe_callee 16)(before_mark gen_mark cc_pay)=true/\arithmetic_read_only(arithmetic_reader 5)(before_mark gen_mark cc_pay)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma YfZS {F} root(start u m:state 64 F)err:
code u=Yi ->reached root start cc_pay u ->evaluate(cc_pay,u)=(Some(Exception evm_tag err),m) ->
exists en mid,reached root start(Yh guestFn_generic_call)en/\Yy en=Yy u/\
evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yl m=Yl mid.
Proof.
intros C R Run.
destruct cc_pay_cut as(CutG&Safe&RO).
destruct cc_pay_shape as(_&_&_&_&E5).
destruct(YDo _ _ _ CutG _ _ _ _ _ _ R Run)as[Early|(v&last&Path&Site&Bind)].
{ exfalso;exact(YAd _(Ym7 16)(before_mark gen_mark cc_pay)Safe u m err C Early). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Ydk _(YbQ 5)_ RO u pre None C Exec)as Keep.
rewrite E5 in Bind,Site.
destruct(YfZR _ _ _ v last _ _ Bind)as(b&ls&rt&zz&Entry&Body&SF).
assert(Cv:code v=Yi)by(rewrite(Yll _ _ _ _ Site),<-(Yll _ _ _ _ R);exact C).
pose proof Entry as(vs&_&Look&_);rewrite Cv in Look;apply Yaod in Look;subst b.
exists(set_locals ls(dec_clock v)),zz;split;[exact(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yy v=Yy u);rewrite<-Data;exact Keep|split;[exact Body|rewrite Exit;exact SF]].
Qed.

Lemma Y1Z {F}(s t:state 64 F)r:
Ya s(strlit "started")(n2w 1) ->evaluate(QDW.after_started,s)=(r,t) ->exists v,r=Some(panSem.Return v).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[QDW.after_started evaluate_body]in E.
rewrite ?fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya in H;rewrite H in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as<- _;eexists;reflexivity.
Qed.

 
End QQ1.

Module QT3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Open Scope N_scope.
Import QdU Qdt QfG Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 QfU QsB QQB.


Import Q4S Q5j Qjc QaCn QeX Qlw Qgv QdI QiZ QaH Qn8 QaD QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM Qec QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qoe Quy Qb9T QVT QlA Q58 QcN Q59 QyE Qku QOI QJA Qyy QKS QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA QbY.

Import QHT Qbu Qbm QdQ Qi3 QaO Qjq Qep QaL QaX QkF QcW Qbp Qah QbX Qf4.

Import Qhz Qao Qa8 QhL QeY Qlu QkW QiV Qnr QlJ QdH QQC QSo.

Import QUU QU7 QVb QA5 Qi8 Qjv Qqi Qd9.

Import Qoy Qkf Qeo QxW QV9 QcZ QVu QIu QPs QI8 QwY QoQ Qj7 Qmw Qae6 QSp QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qqm QkD QpU QaU QeV QjR.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q50 QbD8.
Import Qiw QRN Qet QwG QPM QoN QfN QbD7 QbCy QEo QCd Qae QbJ Qjd Qel QbD6 QbCx QbAJ Qhw Qm6 Qbq Qh7 Qqx Qfb QDe QlH QD8 Qng QUX QtM Qb3 QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QbDF QbDJ QbDL Q0y Qro QbDK QFZ Qa62 Qa3 Qe2 QbDI Qrj Q0Z QJs Qj8 QaB Qyx QbM Qk5 Qon QhY Qkd Qkw Qx6 Qi7 QeF Qbw Qbc QhP Qo2 Qh2 Qa2 Q7S QDW QoU QbDM QeN QbDC QkM.

Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qbr Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QbDN QdX QRT Qjs Qwe Qe8 QbDO QjP Qbh Qpm QDx Qd8 QqH QxQ QyK QjE Qbg QaN Qch QbU.
Local Opaque Yi guestAst evaluate dispatcher.
Import QD5.
Local Opaque Yi guestAst evaluate dispatcher.
Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QY QdU QxI Qam QxO Qgu QbI QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qac QaD.

Import QaU Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7.
Import Qa3 QQu ProtectedGlobal Q2t QBX Qa61 Q5L QBW Qag QbY QBu.

Import QD5 Q3O.
Local Opaque Yi guestAst evaluate dispatcher.
Definition YNc f:=cc_bnd f||bool_decide(f=strlit "is_account_alive") ||bool_decide(f=strlit "charge_state_gas").
Example call_prefix_checked:
Yj3 Ypt(effect_function YNc 5)(before_mark YbX(Yh guestFn_op_call))=true.
Proof. vm_compute;reflexivity. Qed.
Example credit_writes_checked:
List.forallb(YbNs(Ydr[strlit "min"])[64;72;192])[strlit "min"]=true/\
List.forallb(preserves_key(strlit "ev")4)[strlit "min"]=true/\
bound_frame_writes(Ydr[strlit "min"])[64;72;192](Yh guestFn_credit_state_gas_refund)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma YGl {F}(s t:state 64 F)ev body leaves r:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
List.forallb(YbNs(Ydr leaves)[64;72;192])leaves=true ->List.forallb(preserves_key(strlit "ev")4)leaves=true ->
bound_frame_writes(Ydr leaves)[64;72;192]body=true ->Ypk body=true ->evaluate(body,s)=(r,t) ->
forall addr,(forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr.
Proof.
intros C Ev Calls Globals Slots CW Run addr Far.
pose proof(YbNr _ s ev _ _ addr C Ev(YyU _ _ Globals)(YbNt _ _ Calls)Slots Far)as Safe.
exact(YgR _ _ _ C Safe(_,s)(reached_root _ _)CW _ _ Run).
Qed.

Example charge_cw:Ypk(Yh guestFn_charge_state_gas)=true.
Proof. vm_compute;reflexivity. Qed.
Example credit_cw:Ypk(Yh guestFn_credit_state_gas_refund)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma charge_lookup:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfZT:FLOOKUP Yi(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfZU {F}(x z:state 64 F)r:code x=Yi ->evaluate(Yh guestFn_charge_state_gas,x)=(r,z) ->globals z=globals x.
Proof. intros C Run;apply fmap_eq_flookup;intro k;exact(YbG k _(Ybx k 4)(Yh guestFn_charge_state_gas)ltac:(vm_compute;reflexivity)x z r C Run). Qed.
Lemma YfZV {F}(x z:state 64 F)r:code x=Yi ->evaluate(Yh guestFn_credit_state_gas_refund,x)=(r,z) ->globals z=globals x.
Proof. intros C Run;apply fmap_eq_flookup;intro k;exact(YbG k _(Ybx k 4)(Yh guestFn_credit_state_gas_refund)ltac:(vm_compute;reflexivity)x z r C Run). Qed.

 
Lemma YfZW {F} root(start o:state 64 F)rt0 stack ev rec tail l bs tx msg fence first f ps body sh leaves:
mapped start ->nested_frames rt0 stack((ev,rec)::tail) ->FLOOKUP Yi f=Some(ps,(body,sh)) ->
List.forallb(YbNs(Ydr leaves)[64;72;192])leaves=true ->List.forallb(preserves_key(strlit "ev")4)leaves=true ->
bound_frame_writes(Ydr leaves)[64;72;192]body=true ->Ypk body=true ->
(forall(x z:state 64 F)r,code x=Yi ->evaluate(body,x)=(r,z) ->globals z=globals x) ->
forall site args,YN site f args ->YcE root start(rjb o ev rec tail l bs tx msg fence first)site f args.
Proof.
intros M N Fn Calls Glob Slots CW GK site args Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof Ix as((Lx&_) &_);pose proof(proj1(proj1(proj1 Lx)))as Ev.
destruct(YaM _ _ _ N)as((Fe&_) &_).
pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(YGl(set_locals ls(dec_clock x))z ev body leaves r(proj1 Mx)Ev Calls Glob Slots CW Body)as Keep.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
apply(YfYW x z o rt0 stack ev rec tail l bs tx msg fence first N(GK(set_locals ls(dec_clock x))z r(proj1 Mx)Body)D B);[|exact Ix].
intros a A;apply Keep;intros i I E;subst a.
destruct A as[A|[A|(j&J&E)]];
[rewrite Off in A by(cbn in I;intuition lia);lia|rewrite Off in A by(cbn in I;intuition lia);cbn in I;intuition lia
|apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in I,J;intuition lia);cbn in I,J;intuition lia].
Qed.

 
Theorem YfZX {F}(start e y o:state 64 F)root stack ev rec tail l bs tx msg fence first r:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->
nested_frames root stack((ev,rec)::tail) ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_call))e(rjb o ev rec tail l bs tx msg fence first)site f args) ->
rjb o ev rec tail l bs tx msg fence first e ->evaluate(before_mark YbX(Yh guestFn_op_call),e)=(r,y) ->YaW r ->
rjb o ev rec tail l bs tx msg fence first y.
Proof.
intros Cs Root M N Writers Ie Run Flow.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(Q:=rjb o ev rec tail l bs tx msg fence first).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E D B;exact(YfYV o x z root stack ev rec tail l bs tx msg fence first N E D B)).
assert(Check:Yj3 Ypt(effect_function YNc 5)(before_mark YbX(Yh guestFn_op_call))=true)
by exact call_prefix_checked.
refine(YAa _ e Q T _(YoW _ _ Q T YNc _ M 5)M Ypt _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Lx&Cx&Ox) &Bf&Ba).
pose proof(proj1(proj1(proj1 Lx)))as Ev.
unfold YNc,cc_bnd,Ywq in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Al]|Cg].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YHp in Rd;apply Ymc in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Chg;subst f.
destruct(YfIp _ e root stack ev rec tail l bs tx msg fence first M N site(strlit "charge_gas")args eq_refl Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Yj7 _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
destruct(Yvs _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj(proj1 Lx)(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj(conj Lz(conj Cz Oz))(conj Bz Az)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YUm(set_locals ls(dec_clock x))z ev(Yaa(memory x)ev 32)rv(proj1 Mx)Ev(Ybp _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T x z);[unfold Yy;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(p,set_locals ls(dec_clock x))(proj1 Mx)(YrU x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;subst f.
destruct(YfIp _ e root stack ev rec tail l bs tx msg fence first M N site(strlit "stack_pop")args eq_refl Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Yj7 _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
destruct(Yvs _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj(proj1 Lx)(conj Bf Ba))Enter Body Fl)as(_&Bz&Az).
exact(conj(conj Lz(conj Cz Oz))(conj Bz Az)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Ym7 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YwW(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(YfYW x z o root stack ev rec tail l bs tx msg fence first N Gl D B0);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgI YbX _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
exact(YfYY start x z o site' root stack ev rec tail l bs tx msg fence first args p ls rt r0 Cs Root' Here' Mx N Ix Enter Body Fl).
+apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydr YhW(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account") ||bool_decide(strlit "get_account"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;left;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Al;subst f.
assert(Wa:(Ydr YhW(strlit "is_account_alive") ||bool_decide(strlit "is_account_alive"=strlit "get_account") ||bool_decide(strlit "is_account_alive"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "is_account_alive")args Wa ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
+apply bool_decide_spec in Cg;subst f.
exact(YfZW _ e o root stack ev rec tail l bs tx msg fence first(strlit "charge_state_gas")_ _ _ YbNy M N charge_lookup
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw YfZU site args Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YfYX x z o root stack ev rec tail l bs tx msg fence first _ _ r0 Sp N Ix Body Fl).
Qed.
End QT3.

Module QbES.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp Qah ProtectedGlobal QbX Qae.
Import QdB Qak QeV QjR Qkr QkD QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QbF Qlu Qbq Qag Qj7 QkW QiV.

Import QdH QQC QSo Qmw QdX QUU QU7 QSy QVb QSp QAC Qi8 Qjv Qqi QPs QpU QBl Qad4 QGi Qgl QkM QbA9 Q5f QGK Qd4 QdL QBo QGQ Qnr Qzm Qrb QwR QbI QaG Qce QnO QBk QbZ Qbn Qb4 QNm QA5 Qkn Qd9 QJp QLg QkA QcO Qaf Qau Qa4 Qcm Qbe QHT QO6 QN4 Qym QtZ Qkw QqE QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qgy Qd3 QaJ Qat QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ Qaqc QHS QwY Qcg Qqm QtM Qro Qbz.

Import Qbc QN2 QaS Qad Qb3 QU8 QaX Qc4 Qj8 Qfb QAf QcZ QjZ QoN QfN QwG QiP Qkm Qaq QRN QbP Qet QbDP QFh QkN QgA Qav QbY Qba Qh7 Qqx QbB Qcz Qai QG Qaa Qaj QQ QaE Qzg QeN QqG.
Import SourceSemantics.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QaE QfU QsB QJ QQB.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA QbY.

Import QHT Qoy QdB Qkf Qeo QxW QV9 QcZ QVu QIu QPs QI8 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qcg Qd4 Qqm QkD QpU QaU QeV QjR QaF.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QkM QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q0Z Qyx Q50 QbD8.
Import Qiw Qd8 QRN Qet QwG QPM QoN QfN QbD7 QbCy Qa3 QbU QEo QCd Qo2 Qae QbJ Qjd Qel Qbg Qbw QbD6 QbCx QbAJ QyK Qhw Qm6 Qa2 Qbq QJs Qj8 Qh7 Qqx Qfb Qx6 Qi7 QDe QlH Qh2 QbM QeF QD8 Qng QUX QtM Qb3 QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QeN Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QDw ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QbDQ QaiI QbM QQN Qj3 QoU Qac Qag QadS QBc QdX Qfv Qb3z QdB QbDC QbDS QbP QoN QcA QoQ Qap QiU Qgp Qbi QU8 QbDT Qxm QjU Qmi QsJ Q48 Qjt QaS QbDV Qj4 QdG QaU QN QT QJ Qah Qce QaF Qaa Qab Qao QbBO Qsk QqG QbDW QBp Qkl QeN QfN QRN QQ Qk4.
Open Scope N_scope.
Import QbEO QqH Q7S QbEM QWI QbDX Qiu QbEP QaJ QnH Qbn QbT QaM Qzg Qb4 QaX Qbm Qps Qjo QaD Qf5.
Local Opaque Yi guestAst evaluate dispatcher.

Import QbEQ QD5 QQ1 QbEP Qiu.

Import Qam QU QJ QT QN QaD QQ Qac QDS QXd Qyl Qdt Qbm QaJ QaX Qf5 QAM Qaa QdQ Qb4.
Local Opaque Yi guestAst evaluate dispatcher.

Import Qbu QdQ Qi3 QaO Qjq Qep QaL QkF QcW Qbp QbX.


Import Qhz Qe2 Qa8 QhL QeY Qlu QkW QiV.

Import QQC QSo.

Import QUU QU7 QVb Qi8 Qjv Qqi.

Import QbA9 QBo QGQ Qnr Qzm Qrb QwR QnO QBk.

Import QNm QA5 Qkn Qd9 QJp QLg QkA QcO Qau QO6 QN4 Qym QtZ Qkw QqE QJg Qtn QbAA Qaql QCs Qf4 QJa QJe QII QK3 QqB Qdy QKy QlJ Qaqc QHS.




Import QjZ QbB Qai.

Import QdU Qdt QfG Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 QfU QsB QQB.


Import Q4S Q5j Qjc QaCn QeX Qlw Qgv Qbc QdI QiZ QaH Qn8 QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM Qec QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qoe Quy Qb9T QVT QlA Q58 QcN Q59 QyE Qku QOI QJA Qyy QKS QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA.


Import QHT Qoy Qkf Qeo QxW QV9 QVu QIu QPs QI8 QwY Qj7 Qmw Qae6 QSp Qro QAC QSy QN2 QiP Qaq Qkr QBl Qad4 QGi QDa QGK QdL Qd4 Qqm QkD QpU QeV QjR.

Import Q5f Qkm QVx Qbd QaW QaA Qbb QaI Qd5 QR3 QkM QEk.

Import QbCw Q0Z Qyx Qiw Qd8 QwG QPM QbD7 QbCy QEo QCd Qo2 Qae QbJ Qjd Qel Qbg QbD6 QbCx QbAJ QyK Qhw Qm6 Qbq QJs Qqx Qfb Qx6 QDe QlH Qh2 QeF QD8 QUX QtM QbDA QeZ Qgy Qd3 Qu1 QpC Qgl Qak Qa1 QU QY QhR Qc0 QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qq7 QaN Qbr Qch QcD QBN Qa7 Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qbz QgM Qaj QZ QiT QbF QnE QG QbI QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 Qkg Qbj Qbh QwC QCD QDB QdH QhE QDw ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QbDQ QaiI QQN Qj3 QoU Qag QadS QBc QdX Qfv Qb3z QdB QbDC QbDS QbP QcA QoQ Qap QiU Qgp Qbi QU8 QbDT Qxm QjU Qmi QsJ Q48 Qjt QaS QbDV Qj4 QdG QaU QN QT QJ Qah Qce QaF Qaa Qab Qao QbBO Qsk QqG QbDW QBp Qkl QeN QfN QRN QQ Qk4 QbEO QqH Q7S QbEM QWI Qiu QbEP QbT QaM Qzg Qb4 Qbm Qps Qjo QaD Qf5 QjE Qk5 Qbw QbU Qy3 Qba QbY QaJ Qat QaE Qcm Q3k Qbn QiN Qcg QcZ Qc4 Qpd Qb8 QIg QUL QkN QYE QJN Qb3 QoN QAt Qh7 QFh QaX Qet Qj8 QgF QxX QSN QAf QbDP QgA QbDX QPb QKI QnH Qbe QbDa Q4m QwH QaR QmS QIi Q5m QTS QbDb QSk Qaz Qnt QTL QCi QbM Qav Qcz Qnz QE0 QCZ Qi7 QiR Qng QTj QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv Qa2 Qac.
Local Opaque Yi guestAst evaluate dispatcher.


Import QhR QwW QBz Qmd QiG Qe5 QcD QBN Qa7 QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 QnE QCg Qqa QtD QEr QDF QCq QwC QCD QDB QhE Qb8 QDw Qas Qa5 Qfi Qcp QbDQ QaiI QBc Qfv Qb3z QbDS QiU QMT QO1 QadS QoA.

Import Qbu Qbm QdQ Qi3 Qjq Qep QaL QkF QcW Qbp QbX.


Import Qhz Qam Qa8 QhL QeY Qlu QkW QiV QBo QGQ Qzm Qrb QwR QnO QbZ Qb4 QNm QJp QLg QkA Qcz Qai QcO QbB QG Qaf Qau Qaj Qcm Qbe Qcy Qh9 QW4 QDk.

Import QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QbAw QbAv QOa Qgu.

Import QlL QMS QuA Qnc Qda QiT Qgp Qkg QaO QbF Qkn QBk.

Import Qeh QAe Qyl QkY.

Import QQN Qwg.

Import Qq7 Ql5 Qa1 QxO QEW QxI.

Import QbT QaM Qy3 QbDT Qxm QjU Qmi Q48 Qjt QbDV Qj4 QdG Qah Qce Qao QbBO Qsk QBp QbDX.


Import Qnr QdH QQC QSo.

Import QUU QU7 QVb QA5 Qi8 Qjv Qqi Qd9.

Import QbA9 QO6 QN4 Qym QtZ QJg Qtn QbAA Qaql QCs Qf4 QJa QJe QII QK3 QqB Qdy QKy QlJ Qaqc QHS.



Import QFh QkN QaX Qc4 QAf QjZ.

Import QbEM QbDP QbDW QWI QbEN QoB QLR Qj3.


Import Qzg QdU Qdt QfG QgM QaP Qeg QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QfU QsB QJ QQB.


Import Q4S Q5j Qjc QaCn QeX Qlw Qgv Qak QU Qap QdI QiZ QaH QY Qa6 Qn8 QaZ QaD QN QT QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 Qa0 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM Qec QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qoe Quy Qb9T QVT QlA Q58 QcN Q59 QyE Qku QOI QJA Qyy QKS QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA QbY Qba.

Import QHT Qoy Qkf Qeo QxW QV9 QcZ Qk4 QVu QIu QpC QPs QI8 Qc0 QwY QoQ Qj7 Qmw Qae6 QSp QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qqm Qgl QkD QpU QaU QeV QjR.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q50 QbD8.
Import Qiw QRN Qet QwG QPM QoN QfN QbD7 QbCy QEo QCd Qae QbJ Qaw Qjd QQ QbD6 QbCx QbAJ Qhw Qm6 Qbq Qh7 Qqx Qfb QDe QlH QZ Qab Qaa QD8 Qng QUX QtM Qb3 QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QaE QbDF QbDJ QbDL Q0y Qkl Qx7 Qbz Qro QbDK QaG QFZ Qa62 Qa3 Qbn QcA Qe2 QbDI Qrj QqM Q0Z QJs Qj8.

Import Qyx Qav QbM Qk5 Qon QhY Qkd Qx6 Qi7 QeF Qbw QaK Qbc QhP Qo2 Qh2 Qa2 QDW QoU QbDM QeN QbDC QkM.

Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QbDN QdX Qjs QbDO Qpm QDx Qd8 QyK QjE QaN QbU Qog Qay Qe8 Qel QaKt Q2y Qa7b.

Import QbEO QqH Q7S QD5 QcK QaB QbI Qbi Qbh QRT Qkw QqE Qwe Qa9c Qag Qbg QC2 QlW Qch QjP QxQ Qbr.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YfZY {F} root(start s z:state 64 F)op ret:
op=241 \/op=242 \/op=244 \/op=250 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->
reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->
exists en t value,reached root start(Yh(Yaz op))en/\
Yl en=Yl s/\evaluate(Yh(Yaz op),en)=(Some(panSem.Return value),t) /\Yl z=Yl t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Ygc(n2w op)dispatcher=Some(n,Some(handler_leaf(YYy op)))).
{ destruct Op as[->|[->|[->| ->]]];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YFy _ _ _ _ _ _ _ R O At)as Leaf.
destruct(Yk4 _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
destruct(Yql _ _ _ _ _ _ Run)as(vs&p&ls&sh&val&t& [= <-] &L&Body&Post).
assert(Fn:FLOOKUP Yi(YYy op)=Some([], (Yh(Yaz op),One))).
{ destruct Op as[->|[->|[->| ->]]];vm_compute;reflexivity. }
assert(Tick:clock s<>0).
{ pose proof(YdAd _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(YYy op)[](Yh(Yaz op))ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _<-;reflexivity]].
Qed.

Lemma YfZZ {F} root(start s z:state 64 F)op exn:
op=241 \/op=242 \/op=244 \/op=250 ->code s=Yi ->Ya s(strlit "op")(n2w op) ->
reached root start dispatcher s ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")exn),z) ->
exists en t,reached root start(Yh(Yaz op))en/\
Yl en=Yl s/\evaluate(Yh(Yaz op),en)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t.
Proof.
intros Op C O At Run.
assert(Route:exists n,Ygc(n2w op)dispatcher=Some(n,Some(handler_leaf(YYy op)))).
{ destruct Op as[->|[->|[->| ->]]];eexists;reflexivity. }
destruct Route as(n&R).
pose proof(YFy _ _ _ _ _ _ _ R O At)as Leaf.
destruct(Yk4 _ _ _ R s O)as(_&Same&_);rewrite Same in Run.
unfold handler_leaf in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite C in Run.
destruct(lookup_code(a:=64)Yi(YYy op) [])as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Fn:FLOOKUP Yi(YYy op)=Some([], (Yh(Yaz op),One))).
{ destruct Op as[->|[->|[->| ->]]];vm_compute;reflexivity. }
assert(Entry:QJ.entry_call s(YYy op)[]p ls sh)by(exists[];rewrite C;auto).
assert(B:p=Yh(Yaz op)).
{ assert(Look:lookup_code(code s)(YYy op)[]=Some(p,(ls,sh)))by(now rewrite C).
exact(Yai _ _ _ _ _ _ _ _ _ C Fn Look). }
subst p.
set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh(Yaz op),en))as[[res|]u]eqn:Body in Run;
[destruct res as[| | | |v|tag payload|evt]|];try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-.
exists en,u;split.
+eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
+exact(conj eq_refl(conj Body eq_refl)).
Qed.

 








 
End QbES.

Module QJd.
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
Import Parameters SourceSemantics.
Open Scope N_scope.








Import QtD QEr QDF QCq QwC QCD QDB QhE Qb8 QDw Qas Qa5 Qfi Qcp QbDQ QaiI QBc Qfv Qb3z QbDS QiU QMT QO1 QadS QoA.








Import QBo QGQ Qzm Qrb QwR QnO QbZ Qb4 QNm QJp QLg QkA Qcz Qai QcO QbB Qau Qcm Qbe Qcy Qh9 QW4 QDk.

Import QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QbAw QbAv QOa Qgu.

Import QlL QMS QuA Qnc Qda Qkg Qkn QBk.

Import Qeh QAe Qyl QkY.

Import QQN Qwg.

Import QxO QEW QxI.

Import QbT QaM Qy3 QbDT Qxm QjU Qmi Q48 Qjt QbDV Qj4 QdG Qce QbBO Qsk QBp QbDX.









Import QbA9 QO6 QN4 Qym QtZ QJg Qtn QbAA Qaql QCs QJa QJe QII QK3 QqB Qdy QKy Qaqc QHS.



Import QFh QkN Qc4 QAf QjZ.

Import QbEM QbDP QbDW QWI QbEN QoB QLR Qj3.


Import Qzg QdU Qdt QfG Qeg QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 QfU QsB QQB.


Import Q4S Q5j Qjc QaCn QeX Qlw Qgv QdI QiZ QaH Qn8 QaD QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM Qec QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qoe Quy Qb9T QVT QlA Q58 QcN Q59 QyE Qku QOI QJA Qyy QKS QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA QbY.

Import QHT Qbu Qbm QdQ Qi3 QaO Qjq Qep QaL QaX QkF QcW Qbp Qah QbX Qf4.

Import Qhz Qao Qa8 QhL QeY Qlu QkW QiV Qnr QlJ QdH QQC QSo.

Import QUU QU7 QVb QA5 Qi8 Qjv Qqi Qd9.

Import Qoy Qkf Qeo QxW QV9 QcZ QVu QIu QPs QI8 QwY QoQ Qj7 Qmw Qae6 QSp QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qqm QkD QpU QaU QeV QjR.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q50 QbD8.
Import Qiw QRN Qet QwG QPM QoN QfN QbD7 QbCy QEo QCd Qae QbJ Qjd QbD6 QbCx QbAJ Qhw Qm6 Qbq Qh7 Qqx Qfb QDe QlH QD8 Qng QUX QtM Qb3 QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QbDF QbDJ QbDL Q0y Qro QbDK QFZ Qa62 Qa3 Qe2 QbDI Qrj Q0Z QJs Qj8.

Import Qyx QbM Qk5 Qon QhY Qkd Qx6 Qi7 QeF Qbw Qbc QhP Qo2 Qh2 Qa2 QDW QoU QbDM QeN QbDC QkM.

Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP QqM Ql5 QaZ Qe5 Qx7 Qkl Qq7 Qbr Qag QcD QBN Qk4 Qbn Qa7 Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QJ QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QbDN QdX QRT Qjs QbDO Qpm QDx Qd8 QxQ QyK QjE Qbg QaN Qch QbU Qog Qay Qkw Qe8 QqE Qwe Qa9c Qel QlW QaKt Q2y Qa7b QjP QC2 QbEO QqH Q7S QD5 QQ1 QT3 Q3O QcK QaB QbI Qbi Qbh.
Local Opaque Yi guestAst evaluate dispatcher.


Definition YRq:=match prefix_target YbX[] (Yh guestFn_op_call)with Some q=>q|None=>panLang.Skip end.
Definition YBw:=match YRq with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition YuT:=match YRq with Seq(If _ _ b)_=>b|_=>panLang.Skip end.
Definition YfZa:=match YRq with Seq _ q=>q|_=>panLang.Skip end.
Example call_tail_shape:YfZa=QDW.after_started.
Proof. vm_compute;reflexivity. Qed.
Import Qdt QfG Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 QfU QsB QQB.


Import Q4S Q5j Qjc QaCn QeX Qlw Qgv QdI QiZ QaH Qn8 QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM Qec QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qoe Quy Qb9T QVT QlA Q58 QcN Q59 QyE Qku QOI QJA Qyy QKS QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA.


Import QHT QdQ Qi3 QaO Qjq Qep QaL QkF QcW Qbp Qf4.

Import Qhz Qa8 QhL QeY Qlu QkW QiV Qnr QlJ QdH QQC QSo.

Import QUU QU7 QVb QA5 Qi8 Qqi.

Import Qoy Qkf Qeo QxW QV9 QVu QIu QPs QI8 QwY QoQ Qj7 Qmw Qae6 QSp QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qqm QkD QpU QeV QjR.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QEk.

Import QbCw Q5t QbCv Q50 QbD8 Qiw QRN Qet QwG QPM QoN QfN QbD7 QbCy QEo QCd Qae QbJ Qjd Qel QbD6 QbCx QbAJ Qhw Qm6 Qh7 Qqx Qfb QDe QlH QD8 Qng QUX QtM Qb3 QbDA Qiu QqG QeZ Qgy QU8 QgA Qd3 Qu1 QbDF QbDJ QbDL Q0y Qro QbDK QFZ Qa62 Qe2 QbDI Q0Z QJs Qj8 QaB Qyx QbM Qk5 Qon QhY Qkd Qkw Qx6 Qi7 QeF Qbw Qbc QhP Qo2 Qh2 Qa2 Q7S QDW QoU QbDM QeN QbDC QkM.

Import Qat QaE QpC Qgl Qa1 QwW QBz Qmd QiG QaK Qa6 Qa0 Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 Qbr QcD QBN Qk4 Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 Qab Qav Qbz QcA QgM Qaj QZ Qgp QiT QnE QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QbDN QdX QRT Qjs Qwe Qe8 QbDO QjP Qbh Qpm QDx Qd8 QqH QxQ QyK QjE Qbg QaN Qch.

Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QY QdU QxI Qam QxO Qgu QbI QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qac QaD.

Import QaU Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7.
Import Qa3 QQu ProtectedGlobal Q2t QBX Qa61 Q5L QBW Qag QbY QBu.

Import QD5 Q3O.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YfZb {F} root(start o:state 64 F)rt0 stack ev rec tail l bs tx msg fence first f ps body sh leaves:
mapped start ->nested_frames rt0 stack((ev,rec)::tail) ->FLOOKUP Yi f=Some(ps,(body,sh)) ->
List.forallb(YbNs(Ydr leaves)[64;72;192])leaves=true ->List.forallb(preserves_key(strlit "ev")4)leaves=true ->
bound_frame_writes(Ydr leaves)[64;72;192]body=true ->Ypk body=true ->
(forall(x z:state 64 F)r,code x=Yi ->evaluate(body,x)=(r,z) ->globals z=globals x) ->
forall site args,YN site f args ->YcE root start(rj_inv o ev rec tail l bs tx msg fence first)site f args.
Proof.
intros M N Fn Calls Glob Slots CW GK site args Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof Ix as(Lx&Cx&Ox);pose proof(proj1(proj1(proj1 Lx)))as Ev.
destruct(YaM _ _ _ N)as((Fe&_) &_).
pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(YGl(set_locals ls(dec_clock x))z ev body leaves r(proj1 Mx)Ev Calls Glob Slots CW Body)as Keep.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(Kp:forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory z a=memory(set_locals ls(dec_clock x))a).
{ intros a A;apply Keep;intros i I E;subst a.
destruct A as[A|[A|(j&J&E)]];
[rewrite Off in A by(cbn in I;intuition lia);lia|rewrite Off in A by(cbn in I;intuition lia);cbn in I;intuition lia
|apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in I,J;intuition lia);cbn in I,J;intuition lia]. }
destruct(YfYU x z o rt0 stack ev rec tail l bs tx msg fence first N(GK(set_locals ls(dec_clock x))z r(proj1 Mx)Body)D B Kp Lx Cx Ox)as(L1&C1&O1).
exact(conj L1(conj C1 O1)).
Qed.

Definition YfZc f:=YcH f||bool_decide(f=strlit "credit_state_gas_refund").
Example call_reject_checked:Yj3 YfZN(effect_function YfZc 5)YBw=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YfZd {F}(s t o:state 64 F)root stack ev rec tail l bs tx msg fence first r:
mapped s ->nested_frames root stack((ev,rec)::tail) ->
rj_inv o ev rec tail l bs tx msg fence first s ->evaluate(YBw,s)=(r,t) ->YaW r ->rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros M N Qs Run Flow.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
set(Q:=rj_inv o ev rec tail l bs tx msg fence first).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E D B;exact(YTE o x y root stack ev rec tail l bs tx msg fence first N E D B)).
assert(Calls:forall site f args,YfZc f=true ->YN site f args ->YcE YBw s Q site f args).
{ intros site f args Sb Here x p ls rt r0 z At Ix Enter Body Fl.
unfold YfZc in Sb;apply Bool.orb_true_iff in Sb as[Se|Cr].
2:{ apply bool_decide_spec in Cr;subst f.
exact(YfZb _ s o root stack ev rec tail l bs tx msg fence first(strlit "credit_state_gas_refund")_ _ _[strlit "min"]M N YfZT
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw YfZV site args Here x p ls rt r0 z At Ix Enter Body Fl). }
destruct Ix as(Lx&Cx&Ox).
destruct(YfIp YBw s root stack ev rec tail l bs tx msg fence first M N site f args Se Here x p ls rt r0 z At(conj Lx Cx)Enter Body Fl)as(Lz&Cz).
destruct(Yj7 YBw s o ev rec site f args M Fr Gap Se Here x p ls rt r0 z At(conj(proj1 Lx)Ox)Enter Body Fl)as(_&Oz).
exact(conj Lz(conj Cz Oz)). }
refine(YAa YBw s Q Transfer _(YoW YBw s Q Transfer YfZc Calls M 5)M YfZN _ YBw call_reject_checked s r t(reached_root _ _)Qs Run Flow).
intros q Sp x r0 z At Ix Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YfZN in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
- apply YfZL in Rc;subst q.
exact(YfZM x z o root stack ev rec tail l bs tx msg fence first r0 Mx N Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _;reflexivity. }
subst r0;exact(YfYP x z o root stack ev rec tail l bs tx msg fence first _ _ Sp N Ix Body).
Qed.

Example call_pay_shape:
YuT=DecCall(strlit "is")(dc_sh YuT)(strlit "sat_word")(dc_a YuT)(dc_q YuT) /\
dc_q YuT=DecCall(strlit "isz")(dc_sh(dc_q YuT))(strlit "sat_word")(dc_a(dc_q YuT))(dc_q(dc_q YuT)) /\
dc_q(dc_q YuT)=DecCall(strlit "os")(dc_sh(dc_q(dc_q YuT)))(strlit "sat_word")(dc_a(dc_q(dc_q YuT)))(dc_q(dc_q(dc_q YuT))) /\
dc_q(dc_q(dc_q YuT))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q YuT))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q YuT))))(dc_q(dc_q(dc_q(dc_q YuT)))) /\
dc_q(dc_q(dc_q(dc_q YuT)))=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(call_args(dc_q(dc_q(dc_q(dc_q YuT))))).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YfZe {F} root(start u m:state 64 F):
code u=Yi ->reached root start YuT u ->evaluate(YuT,u)=(None,m) ->
exists en flag mid,reached root start(Yh guestFn_generic_call)en/\Yy en=Yy u/\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid/\
FLOOKUP(locals m)(strlit "started")=Some flag.
Proof.
intros C R Run.
destruct call_pay_shape as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(YfZP _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& ->).
rewrite E2 in R1,Run1;destruct(YfZP _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& ->).
rewrite E3 in R2,Run2;destruct(YfZP _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3&l3&R3&M3&C3&Run3& ->).
rewrite E4 in R3,Run3;destruct(YfZP _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4&l4&R4&M4&C4&Run4& ->).
rewrite E5 in R4,Run4.
destruct(Ydii _ _ _ e4 l4 Run4)as(b&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&_&Look&_);rewrite C4 in Look;apply Yaod in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yy e4=Yy u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
rewrite !YfZE by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.

Example call_cut:prefix_target YbX[] (Yh guestFn_op_call)=Some YRq/\
YRq=Seq(If Yzr YBw YuT)YfZa/\QcK.falls_through(If Yzr YBw YuT)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example call_pay_cut:prefix_target gen_mark[]YuT=Some(dc_q(dc_q(dc_q(dc_q YuT)))) /\
evm_error_free(evm_safe_callee 16)(before_mark gen_mark YuT)=true/\arithmetic_read_only(arithmetic_reader 5)(before_mark gen_mark YuT)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YfZf {F} root(start u m:state 64 F)err:
code u=Yi ->reached root start YuT u ->evaluate(YuT,u)=(Some(Exception evm_tag err),m) ->
exists en mid,reached root start(Yh guestFn_generic_call)en/\Yy en=Yy u/\
evaluate(Yh guestFn_generic_call,en)=(Some(Exception evm_tag err),mid) /\Yl m=Yl mid.
Proof.
intros C R Run.
destruct call_pay_cut as(CutG&Safe&RO).
destruct call_pay_shape as(_&_&_&_&E5).
destruct(YDo _ _ _ CutG _ _ _ _ _ _ R Run)as[Early|(v&last&Path&Site&Bind)].
{ exfalso;exact(YAd _(Ym7 16)(before_mark gen_mark YuT)Safe u m err C Early). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Ydk _(YbQ 5)_ RO u pre None C Exec)as Keep.
rewrite E5 in Bind,Site.
destruct(YfZR _ _ _ v last _ _ Bind)as(b&ls&rt&zz&Entry&Body&SF).
assert(Cv:code v=Yi)by(rewrite(Yll _ _ _ _ Site),<-(Yll _ _ _ _ R);exact C).
pose proof Entry as(vs&_&Look&_);rewrite Cv in Look;apply Yaod in Look;subst b.
exists(set_locals ls(dec_clock v)),zz;split;[exact(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yy v=Yy u);rewrite<-Data;exact Keep|split;[exact Body|rewrite Exit;exact SF]].
Qed.

Theorem call_op input ctxt s0 k(e t:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->
nested_frames root stack((ev,rec)::tail) ->Yjf ev rec tail ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_call))e(rjb e ev rec tail l bs tx msg fence first)site f args) ->
xinv ev rec tail l e ->Ycp e bs tx msg fence first((ev,rec)::tail) ->Yad e ev ->Y8 e ->
parked_packets e tail ->YfYu start e ev rec tail root stack ->
(forall en,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en ->Yiq en ev) ->
(forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
Yec entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->Ywz en a) ->
(forall(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) ->
(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue en site u ->YN site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yaf r ->
YDd u bs tx msg fence first((ev,rec)::tail) ->YDd t' bs tx msg fence first((ev,rec)::tail)) ->
base_addr start=n2w sourceBase ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->lower<=clock t ->
YfYx(fun _ _=>True)start ->
evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return ret),t) ->
rj_inv e ev rec tail l bs tx msg fence first t \/Yvh start t bs tx msg fence first.
Proof.
intros D start Root M N Geo Writers Le Ce Bfe Bae Pke Xbe Fits P1 P2 Addr U Pw Cut Prot Run.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct call_cut as(Cut0&Sh&FT).
destruct(YgF _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u&last&Path&Site&_&Bind).
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Ie:rjb e ev rec tail l bs tx msg fence first e)by(split;[split;[exact Le|split;[exact Ce|intros a _;reflexivity]]|exact(conj Bfe Bae)]).
pose proof(YfZX start e pre e root stack ev rec tail l bs tx msg fence first None Cs Root M N Writers Ie Exec Logic.I)as Ipre.
assert(Iu:rjb e ev rec tail l bs tx msg fence first u).
{ apply(YfYV e pre u root stack ev rec tail l bs tx msg fence first N(eq_sym Data));
[rewrite(Qbi.YbD _ _ _ _ Site),(proj1(evaluate_invariants _ _ _ _ Exec));reflexivity
|rewrite(Qbh.reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec))));reflexivity|exact Ipre]. }
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaD _ _ _ _ _ FT Bind)as(m&IfRun&TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
pose proof(YQ _ _ _ _ Run M)as Mt.
assert(Tail_rj:rj_inv e ev rec tail l bs tx msg fence first m ->rj_inv e ev rec tail l bs tx msg fence first t).
{ intro Im;pose proof(Ytc m last e root stack ev rec tail l bs tx msg fence first QDW.after_started 1 _ started_tail_checked Mm N Im TailRun Logic.I)as Il.
apply(YTE e last t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)Exit)|exact(f_equal(@be 64 _)Exit)|exact Il].
unfold Yy;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last),(f_equal(@globals 64 _)Exit:globals t=globals last);reflexivity. }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail_rj(YfZd u m e root stack ev rec tail l bs tx msg fence first None Mu N(proj1 Iu)IfRun Logic.I)).
- destruct(YfZe _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
assert(Ien:rjb e ev rec tail l bs tx msg fence first en).
{ apply(YfYV e u en root stack ev rec tail l bs tx msg fence first N MGen);
[rewrite(Qbi.YbD _ _ _ _ Inner),(Qbi.YbD _ _ _ _ Site);reflexivity
|rewrite(Qbh.reached_byte_order _ _ _ _ Inner),(Qbh.reached_byte_order _ _ _ _ Site);reflexivity|exact Iu]. }
pose proof Ien as((Len&Cen&Oen) &_&Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+right;subst flag.
pose proof(Yn _ _ _ _ _ _ Root Inner)as At.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QDW.started_skip m last ret Hs TailRun)as Lm.
assert(Ft:Yl t=Yl mid)by(rewrite Exit,Lm;exact SFm).
pose proof(Ya6 _ _ _ _ _ _ _ _ Inner Run Call)as Tm.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(High:forall a,w2n ev+280<=w2n a ->memory en a=memory e a).
{ intros a A;apply Oen;split;[right;exact A|intro E;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia]. }
pose proof Le as(_& (_&Tl&_) &_).
pose proof(YfSu e en root stack ev rec tail N Tl Pke High)as Pken.
destruct Xbe as(_&_&Sp&La&Pb).
destruct(YUV start e en root stack ev rec tail N Sp La(YaE _ _ _ _ Inner)Oen)as(Spn&Lan).
assert(Xbn:YfYu start en ev rec tail root stack).
{ split;[exact(proj1 Len)|split;[exact N|split;[exact Spn|split;[exact Lan|]]]].
rewrite(YfFu e en root stack ev rec tail N High);exact Pb. }
destruct(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D At(or_introl eq_refl))as(empty&Empty).
exact(YfZ5 input ctxt s0 k e t en mid root stack ev rec tail l bs tx msg fence first lower empty
D At Geo N Ien Pken Call Ft Mt Tm P1 P2 Addr U Pw Cut Empty(Fits en Inner)Xbn Prot).
+left.
destruct(YfYT en mid root stack ev rec tail l bs tx msg fence first flag Men N Len Cen Call F1)as(_&Lm&Cm&Om).
assert(Im:rj_inv e ev rec tail l bs tx msg fence first mid)by(split;[exact Lm|split;[exact Cm|intros a A;rewrite(Om a A);exact(Oen a A)]]).
apply Tail_rj.
apply(YTE e mid m root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)SFm)|exact(f_equal(@be 64 _)SFm)|exact Im].
unfold Yy;rewrite(f_equal(@memory 64 _)SFm:memory m=memory mid),(f_equal(@globals 64 _)SFm:globals m=globals mid);reflexivity.
Qed.

Theorem YfZg {F}(start e t:state 64 F)root stack ev rec tail l bs tx msg fence first exn:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->
nested_frames root stack((ev,rec)::tail) ->
(forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_call))e(rjb e ev rec tail l bs tx msg fence first)site f args) ->
xinv ev rec tail l e ->Ycp e bs tx msg fence first((ev,rec)::tail) ->Yad e ev ->Y8 e ->
evaluate(Yh guestFn_op_call,e)=(Some(Exception(strlit "EvmErr")exn),t) ->
rj_inv e ev rec tail l bs tx msg fence first t.
Proof.
intros Cs Root M N Writers Le Ce Bfe Bae Run.
destruct call_cut as(Cut0&Sh&FT).
assert(Ie:rjb e ev rec tail l bs tx msg fence first e)by(split;[split;[exact Le|split;[exact Ce|intros a _;reflexivity]]|exact(conj Bfe Bae)]).
destruct(YDo _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u&last&Path&Site&Bind)].
{ exact(proj1(YfZX start e t e root stack ev rec tail l bs tx msg fence first _ Cs Root M N Writers Ie Early eq_refl)). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(YfZX start e pre e root stack ev rec tail l bs tx msg fence first None Cs Root M N Writers Ie Exec Logic.I)as Ipre.
assert(Iu:rjb e ev rec tail l bs tx msg fence first u).
{ apply(YfYV e pre u root stack ev rec tail l bs tx msg fence first N(eq_sym Data));
[rewrite(Qbi.YbD _ _ _ _ Site),(proj1(evaluate_invariants _ _ _ _ Exec));reflexivity
|rewrite(Qbh.reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec))));reflexivity|exact Ipre]. }
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
assert(ToT:forall x,Yl last=Yl x ->rj_inv e ev rec tail l bs tx msg fence first x ->rj_inv e ev rec tail l bs tx msg fence first t).
{ intros x SF Ix;assert(SF':Yl t=Yl x)by(rewrite Exit;exact SF).
apply(YTE e x t root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)SF')|exact(f_equal(@be 64 _)SF')|exact Ix].
unfold Yy;rewrite(f_equal(@memory 64 _)SF':memory t=memory x),(f_equal(@globals 64 _)SF':globals t=globals x);reflexivity. }
assert(ToM:forall x y,Yl y=Yl x ->rj_inv e ev rec tail l bs tx msg fence first x ->rj_inv e ev rec tail l bs tx msg fence first y).
{ intros x y SF Ix.
apply(YTE e x y root stack ev rec tail l bs tx msg fence first N);[|exact(f_equal(@memaddrs 64 _)SF)|exact(f_equal(@be 64 _)SF)|exact Ix].
unfold Yy;rewrite(f_equal(@memory 64 _)SF:memory y=memory x),(f_equal(@globals 64 _)SF:globals y=globals x);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Ca:forall x,rjb e ev rec tail l bs tx msg fence first x ->child_arena x rec).
{ intros x((Lx&_) &_&Ar).
pose proof Lx as(Sx&_).
destruct Ar as(hp&fp&sp& (_&Fp&Sp) & (_&_&_&Le' &_)).
destruct(proj1(proj2 Sx))as(base&cap&top&_&_&Top&TR&_).
rewrite Sp in Top;injection Top as<-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Gen:forall en,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en ->Yy en=Yy u ->
rjb e ev rec tail l bs tx msg fence first en).
{ intros en Inner MGen.
apply(YfYV e u en root stack ev rec tail l bs tx msg fence first N MGen);
[rewrite(Qbi.YbD _ _ _ _ Inner),(Qbi.YbD _ _ _ _ Site);reflexivity
|rewrite(Qbh.reached_byte_order _ _ _ _ Inner),(Qbh.reached_byte_order _ _ _ _ Site);reflexivity|exact Iu]. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&IfRun&TailRun)|(_&IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:rj_inv e ev rec tail l bs tx msg fence first m ->rj_inv e ev rec tail l bs tx msg fence first t).
{ intro Im;apply(ToT last eq_refl).
exact(Ytc m last e root stack ev rec tail l bs tx msg fence first QDW.after_started 1 _ started_tail_checked Mm N Im TailRun eq_refl). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+exact(Tail(YfZd u m e root stack ev rec tail l bs tx msg fence first None Mu N(proj1 Iu)IfRun Logic.I)).
+destruct(YfZe _ _ _ _(proj1 Mu)SiteB IfRun)as(en&flag&mid&Inner&MGen&Call&SFm&Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
*subst flag;assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
destruct(Y1Z m last _ Hs TailRun)as(v&Bad);discriminate Bad.
*pose proof(Gen en Inner MGen)as Ien.
pose proof Ien as((Len&Cen&Oen) &_).
destruct(YfYT en mid root stack ev rec tail l bs tx msg fence first flag(path_mapped _ _ _ _ M Inner)N Len Cen Call F1)as(_&Lm&Cm&Om).
assert(Im:rj_inv e ev rec tail l bs tx msg fence first mid)by(split;[exact Lm|split;[exact Cm|intros a A;rewrite(Om a A);exact(Oen a A)]]).
exact(Tail(ToM mid m SFm Im)).
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u Yzr)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+exact(ToT last eq_refl(YfZd u last e root stack ev rec tail l bs tx msg fence first _ Mu N(proj1 Iu)IfThrow eq_refl)).
+destruct(YfZf _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en&mid&Inner&MGen&GT&SF).
pose proof(Gen en Inner MGen)as Ien.
pose proof Ien as(_&_&Aen).
exact(ToT mid SF(YfYe en mid e root stack ev rec tail l bs tx msg fence first exn(path_mapped _ _ _ _ M Inner)N Aen(Ca en Ien)(proj1 Ien)GT)).
Qed.
End QJd.

Module QbET.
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
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp Qah ProtectedGlobal QbX Qae.
Import QdB Qak QeV QjR Qkr QkD QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QbF Qlu Qbq Qag Qj7 QkW QiV.

Import QdH QQC QSo Qmw QdX QUU QU7 QSy QVb QSp QAC Qi8 Qjv Qqi QPs QpU QBl Qad4 QGi Qgl QkM QbA9 Q5f QGK Qd4 QdL QBo QGQ Qnr Qzm Qrb QwR QbI QaG Qce QnO QBk QbZ Qbn Qb4 QNm QA5 Qkn Qd9 QJp QLg QkA QcO Qaf Qau Qa4 Qcm Qbe QHT QO6 QN4 Qym QtZ Qkw QqE QJg Qtn QPM QbAA Qaql QCs QeZ Qf4 Qgy Qd3 QaJ Qat QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ Qaqc QHS QwY Qcg Qqm QtM Qro Qbz.

Import Qbc QN2 QaS Qad Qb3 QU8 QaX Qc4 Qj8 Qfb QAf QcZ QjZ QoN QfN QwG QiP Qkm Qaq QRN QbP Qet QbDP QFh QkN QgA Qav QbY Qba Qh7 Qqx QbB Qcz Qai QG Qaa Qaj QQ QaE Qzg QeN QqG.
Import SourceSemantics.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QaE QfU QsB QJ QQB.

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA QbY.

Import QHT Qoy QdB Qkf Qeo QxW QV9 QcZ QVu QIu QPs QI8 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qcg Qd4 Qqm QkD QpU QaU QeV QjR QaF.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QkM QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q0Z Qyx Q50 QbD8.
Import Qiw Qd8 QRN Qet QwG QPM QoN QfN QbD7 QbCy Qa3 QbU QEo QCd Qo2 Qae QbJ Qjd Qel Qbg Qbw QbD6 QbCx QbAJ QyK Qhw Qm6 Qa2 Qbq QJs Qj8 Qh7 Qqx Qfb Qx6 Qi7 QDe QlH Qh2 QbM QeF QD8 Qng QUX QtM Qb3 QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QeN Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qkl Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QDw ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QbDQ QaiI QbM QQN Qj3 QoU Qac Qag QadS QBc QdX Qfv Qb3z QdB QbDC QbDS QbP QoN QcA QoQ Qap QiU Qgp Qbi QU8 QbDT Qxm QjU Qmi QsJ Q48 Qjt QaS QbDV Qj4 QdG QaU QN QT QJ Qah Qce QaF Qaa Qab Qao QbBO Qsk QqG QbDW QBp Qkl QeN QfN QRN QQ Qk4.
Open Scope N_scope.
Import QbEO QqH Q7S QbEM QWI QbDX Qiu QbEP QaJ QnH Qbn QbT QaM Qzg Qb4 QaX Qbm Qps Qjo QaD Qf5.
Local Opaque Yi guestAst evaluate dispatcher.

Import QbEQ QD5 QQ1 QbEP Qiu.

Import Qam QU QJ QT QN QaD QQ Qac QDS QXd Qyl Qdt Qbm QaJ QaX Qf5 QAM Qaa QdQ Qb4.
Local Opaque Yi guestAst evaluate dispatcher.

Import Qbu QdQ Qi3 QaO Qjq Qep QaL QkF QcW Qbp QbX.


Import Qhz Qe2 Qa8 QhL QeY Qlu QkW QiV.

Import QQC QSo.

Import QUU QU7 QVb Qi8 Qjv Qqi.

Import QbA9 QBo QGQ Qnr Qzm Qrb QwR QnO QBk.

Import QNm QA5 Qkn Qd9 QJp QLg QkA QcO Qau QO6 QN4 Qym QtZ Qkw QqE QJg Qtn QbAA Qaql QCs Qf4 QJa QJe QII QK3 QqB Qdy QKy QlJ Qaqc QHS.




Import QjZ QbB Qai.

Import QdU Qdt QfG Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 QfU QsB QQB.


Import Q4S Q5j Qjc QaCn QeX Qlw Qgv Qbc QdI QiZ QaH Qn8 QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM Qec QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qoe Quy Qb9T QVT QlA Q58 QcN Q59 QyE Qku QOI QJA Qyy QKS QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA.


Import QHT Qoy Qkf Qeo QxW QV9 QVu QIu QPs QI8 QwY Qj7 Qmw Qae6 QSp Qro QAC QSy QN2 QiP Qaq Qkr QBl Qad4 QGi QDa QGK QdL Qd4 Qqm QkD QpU QeV QjR.

Import Q5f Qkm QVx Qbd QaW QaA Qbb QaI Qd5 QR3 QkM QEk.

Import QbCw Q0Z Qyx Qiw Qd8 QwG QPM QbD7 QbCy QEo QCd Qo2 Qae QbJ Qjd Qel Qbg QbD6 QbCx QbAJ QyK Qhw Qm6 Qbq QJs Qqx Qfb Qx6 QDe QlH Qh2 QeF QD8 QUX QtM QbDA QeZ Qgy Qd3 Qu1 QpC Qgl Qak Qa1 QU QY QhR Qc0 QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay Qe5 Qx7 Qq7 QaN Qbr Qch QcD QBN Qa7 Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qbz QgM Qaj QZ QiT QbF QnE QG QbI QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 Qkg Qbj Qbh QwC QCD QDB QdH QhE QDw ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QbDQ QaiI QQN Qj3 QoU Qag QadS QBc QdX Qfv Qb3z QdB QbDC QbDS QbP QcA QoQ Qap QiU Qgp Qbi QU8 QbDT Qxm QjU Qmi QsJ Q48 Qjt QaS QbDV Qj4 QdG QaU QN QT QJ Qah Qce QaF Qaa Qab Qao QbBO Qsk QqG QbDW QBp Qkl QeN QfN QRN QQ Qk4 QbEO QqH Q7S QbEM QWI Qiu QbEP QbT QaM Qzg Qb4 Qbm Qps Qjo QaD Qf5 QjE Qk5 Qbw QbU Qy3 Qba QbY QaJ Qat QaE Qcm Q3k Qbn QiN Qcg QcZ Qc4 Qpd Qb8 QIg QUL QkN QYE QJN Qb3 QoN QAt Qh7 QFh QaX Qet Qj8 QgF QxX QSN QAf QbDP QgA QbDX QPb QKI QnH Qbe QbDa Q4m QwH QaR QmS QIi Q5m QTS QbDb QSk Qaz Qnt QTL QCi QbM Qav Qcz Qnz QE0 QCZ Qi7 QiR Qng QTj QpA QbEL Qpz QUM QbD8 Q50 Q5t QbCv Qa2 Qac.
Local Opaque Yi guestAst evaluate dispatcher.


Import QhR QwW QBz Qmd QiG Qe5 QcD QBN Qa7 QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 QnE QCg Qqa QtD QEr QDF QCq QwC QCD QDB QhE Qb8 QDw Qas Qa5 Qfi Qcp QbDQ QaiI QBc Qfv Qb3z QbDS QiU QMT QO1 QadS QoA.

Import Qbu Qbm QdQ Qi3 Qjq Qep QaL QkF QcW Qbp QbX.


Import Qhz Qam Qa8 QhL QeY Qlu QkW QiV QBo QGQ Qzm Qrb QwR QnO QbZ Qb4 QNm QJp QLg QkA Qcz Qai QcO QbB QG Qaf Qau Qaj Qcm Qbe Qcy Qh9 QW4 QDk.

Import QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QbAw QbAv QOa Qgu.

Import QlL QMS QuA Qnc Qda QiT Qgp Qkg QaO QbF Qkn QBk.

Import Qeh QAe Qyl QkY.

Import QQN Qwg.

Import Qq7 Ql5 Qa1 QxO QEW QxI.

Import QbT QaM Qy3 QbDT Qxm QjU Qmi Q48 Qjt QbDV Qj4 QdG Qah Qce Qao QbBO Qsk QBp QbDX.


Import Qnr QdH QQC QSo.

Import QUU QU7 QVb QA5 Qi8 Qjv Qqi Qd9.

Import QbA9 QO6 QN4 Qym QtZ QJg Qtn QbAA Qaql QCs Qf4 QJa QJe QII QK3 QqB Qdy QKy QlJ Qaqc QHS.



Import QFh QkN QaX Qc4 QAf QjZ.

Import QbEM QbDP QbDW QWI QbEN QoB QLR Qj3.


Import Qzg QdU Qdt QfG QgM QaP Qeg QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QfU QsB QJ QQB.


Import Q4S Q5j Qjc QaCn QeX Qlw Qgv Qak QU Qap QdI QiZ QaH QY Qa6 Qn8 QaZ QaD QN QT QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 Qa0 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM Qec QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qoe Quy Qb9T QVT QlA Q58 QcN Q59 QyE Qku QOI QJA Qyy QKS QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA QbY Qba.

Import QHT Qoy Qkf Qeo QxW QV9 QcZ Qk4 QVu QIu QpC QPs QI8 Qc0 QwY QoQ Qj7 Qmw Qae6 QSp QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qqm Qgl QkD QpU QaU QeV QjR.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q50 QbD8.
Import Qiw QRN Qet QwG QPM QoN QfN QbD7 QbCy QEo QCd Qae QbJ Qaw Qjd QQ QbD6 QbCx QbAJ Qhw Qm6 Qbq Qh7 Qqx Qfb QDe QlH QZ Qab Qaa QD8 Qng QUX QtM Qb3 QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QaE QbDF QbDJ QbDL Q0y Qkl Qx7 Qbz Qro QbDK QaG QFZ Qa62 Qa3 Qbn QcA Qe2 QbDI Qrj QqM Q0Z QJs Qj8.

Import Qyx Qav QbM Qk5 Qon QhY Qkd Qx6 Qi7 QeF Qbw QaK Qbc QhP Qo2 Qh2 Qa2 QDW QoU QbDM QeN QbDC QkM.

Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QbDN QdX Qjs QbDO Qpm QDx Qd8 QyK QjE QaN QbU Qog Qay Qe8 Qel QaKt Q2y Qa7b.

Import QbEO QqH Q7S QD5 QcK QaB QbI Qbi Qbh QRT Qkw QqE Qwe Qa9c Qag Qbg QC2 QlW Qch QjP QxQ Qbr.
Local Opaque Yi guestAst evaluate dispatcher.


Import QwW QBz Qmd QiG Qe5 Qbr QcD QBN Qa7 QeJ QcI Qe6 QkQ Qs3 Qup QCK QC4 QnE QCg Qqa QtD QEr QDF QCq QwC QCD QDB QhE Qb8 QDw Qas Qa5 Qfi Qcp QbDQ QaiI QBc Qfv Qb3z QbDS QiU QMT QO1 QadS QoA.

Import QdQ Qi3 Qjq Qep QaL QkF QcW Qbp.


Import Qhz Qa8 QhL QeY Qlu QkW QiV QBo QGQ Qzm Qrb QwR QnO QbZ.

Import QNm QJp QLg QkA Qcz Qai QcO QbB Qau Qaj Qcm Qcy Qh9 QW4.

Import QNg QmD QlN Qmr Qkh Qax QkS QNf Qb7 Qdv QbAw QbAv.

Import QlL QMS QuA Qnc Qda QiT Qgp Qkg QaO QBk.

Import Qeh QAe Qyl QkY.

Import QQN Qwg.

Import Qq7 Ql5 Qa1.

Import QbT QaM Qy3 QbDT Qxm QjU Qmi Q48 Qjt QbDV Qj4 QdG QbBO Qsk QBp QbDX.


Import Qnr QdH QQC QSo.

Import QUU QU7 QVb QA5 Qi8 Qqi.

Import QbA9 QO6 QN4 Qym QtZ QJg Qtn QbAA Qaql QCs Qf4 QJa QJe QII QK3 QqB QKy QlJ Qaqc QHS.



Import QFh QkN Qc4 QAf QjZ.

Import QbEM QbDP QbDW QWI QbEN QoB QLR Qj3.


Import Qzg Qdt QfG QgM Qeg QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 Qat QfU QsB QQB.


Import Q4S Q5j Qjc QaCn QeX Qlw Qgv QdI QiZ QaH Qa6 Qn8 QaZ QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 Qa0 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM Qec QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qoe Quy Qb9T QVT QlA Q58 QcN Q59 QyE Qku QOI QJA Qyy QKS QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA.


Import QHT Qoy Qkf Qeo QxW QV9 Qk4 QVu QIu QpC QPs QI8 QwY QoQ Qj7 Qmw Qae6 QSp QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qqm Qgl QkD QpU QeV QjR.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QEk.

Import QbCw Q5t QbCv Q50 QbD8 Qiw QRN Qet QwG QPM QoN QfN QbD7 QbCy QEo QCd Qae QbJ Qaw Qjd QbD6 QbCx QbAJ Qhw Qm6 Qh7 Qqx Qfb QDe QlH QZ Qab QD8 Qng QUX QtM Qb3 QbDA Qiu QqG QeZ Qgy QU8 QgA Qd3 Qu1 QaE QbDF QbDJ QbDL Q0y Qkl Qx7 Qbz Qro QbDK QFZ Qa62 QcA Qe2 QbDI QqM Q0Z QJs Qj8.

Import Qyx Qav QbM Qk5 Qon QhY Qkd Qx6 Qi7 QeF Qbw QaK Qbc QhP Qo2 Qh2 Qa2 QDW QoU QbDM QeN QbDC QkM.

Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QbDN QdX QRT Qjs QbDO Qpm QDx Qd8 QxQ QyK QjE Qbg QaN Qch Qog Qay Qkw Qe8 QqE Qwe Qa9c Qel QlW QaKt Q2y Qa7b QjP QC2 QbEO QqH Q7S QQ1 QcK QaB Qbi Qbh.

Import QN QT QJ Qaf QU Qvg QaP QbN Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QbD QLN QY QdU QxI Qam QxO Qgu QbI QQ QEW QOa QbF Qcx Qpt QcZ QDk Qji QSx QjB QdO Qbl Qaa Qbe QqN Qd1 Qb4 QNZ Qps Qjo QhB Qac QaD.

Import QaU Qah Qbu Qrg QbX Qkn Qa9S QnV QaX Qbm QaJ Qa9T QDS.

Import Qbq QDT Qa9V Qa9W Qa9X QXd Qf5 Qa9Y Qba QiN Qgn QbU QpO Qc0 Qjv Qd9 Qbn Qap QaG Qak QLD QhR Q57 Qy8 QvX Qm0 QCI QJB Qrj QUs Qce Qt7.
Import Qa3 QQu ProtectedGlobal Q2t QBX Qa61 Q5L QBW Qag QbY QBu.

Import QD5 Q3O QbES QT3 QJd.
Local Opaque Yi guestAst evaluate dispatcher.

 
Theorem call_step input ctxt s0 k lower bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall s,reached QG.entry_call start Yca s ->mapped s ->Yaya s) ->
(forall(h:state 64 HostMemory.HostMemory)ev rec tail l,reached QG.entry_call start(Yh guestFn_op_call)h ->
forall site f args,(Ydr YhW f||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YN site f args ->
YcE(before_mark YbX(Yh guestFn_op_call))h(rjb h ev rec tail l bs tx msg fence first)site f args) ->
(forall(h:state 64 HostMemory.HostMemory)en ev,reached QG.entry_call start(Yh guestFn_op_call)h ->YF h ev ->
reached(Yh guestFn_op_call)h(Yh guestFn_generic_call)en ->Yiq en ev) ->
YfYx(fun _ _=>True)start ->
(forall(entry en:state 64 HostMemory.HostMemory)child a,reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
Yec entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->Ywz en a) ->
(forall ev rec tail(entry en:state 64 HostMemory.HostMemory)child site f u args body ls rt r t',
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\w2n child+280<=w2n r+104) ->
(f=strlit "move_ether" \/f=strlit "run_precompile") ->
reached prologue en site u ->YN site f args ->QJ.entry_call u f args body ls rt ->
evaluate(body,set_locals ls(dec_clock u))=(r,t') ->Yaf r ->
YDd u bs tx msg fence first((ev,rec)::tail) ->YDd t' bs tx msg fence first((ev,rec)::tail)) ->
forall(x y:state 64 HostMemory.HostMemory)j pc(b:word 8),reached QG.entry_call start Yca x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->lower+1<=clock y ->Yvh start x bs tx msg fence first ->
source_work YI YV(dec_clock x)=Some j ->~YbS(dec_clock x)y j ->
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->eval(Ybm(Ya5(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) ->
w2n b=241 ->(forall ev,YF(dec_clock x)ev ->Yad(dec_clock x)ev) ->
Yvh start y bs tx msg fence first.
Proof.
intros D start U P Layout Writers Fits Prot P1 P2 x y j pc b Loop On Step Time Live W NC Pc Fetch Op Placed.
assert(Op4:w2n b=241 \/w2n b=242 \/w2n b=244 \/w2n b=250)by(left;exact Op).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Cs0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeQ x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YV(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(evaluate_clock _ _ _ _ Step)as Clk;change(clock y<=clock x-1)in Clk.
pose proof(YfYE start x bs tx msg fence first Live)as Rd.
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&Banks).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaK(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &Pk).
pose proof(CR ev rec tail Cs)as Cc.
assert(Geo:Yjf ev rec tail).
{ apply(Layout x Loop(path_mapped _ _ _ _ M Loop));exact(conj Ev(conj Cur(Yip(dec_clock x)x ev rec _ eq_refl Spill))). }
destruct(YnJ(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Ykv(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybm(Ya5(dec_clock x))pc)in*.
assert(Bn:eval en Yaq=Some(ValWord(n2w(w2n b))))by(change(eval en Yaq=Some(ValWord(n2w(w2n byte))))in B0;rewrite<-Eq in B0;exact B0).
assert(Men:mapped en)by exact Mx.
pose proof(YlR YV(dec_clock x)(dec_clock x)y j pc(proj1 Mx)(reached_root _ _)Step W NC Pc)as SiteL.
destruct(YaN YI YA en)as(kk&W2).
pose proof(YiO _(dec_clock x)en u _(proj1 Men)SiteL Bn Call)as DL.
assert(Hop:Ya(Ya0 en(n2w(w2n b)))(strlit "op")(n2w(w2n b))).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
pose proof(Ymq start x Yca(lower+1)M(Yae _ _ _ D)U P eq_refl Loop ltac:(lia))as Arena.
pose proof(Placed ev Ev)as Buf.
pose proof Xs as(_& (_&Tl&_) &_).
assert(Facts:forall h,Yl h=Yl(Ya0 en(n2w(w2n b))) ->clock h<=clock(dec_clock x) ->
mapped h/\YF h ev/\memory h=memory(dec_clock x) /\xinv ev rec tail l h/\Ycp h bs tx msg fence first((ev,rec)::tail) /\
Yad h ev/\Y8 h/\parked_packets h tail/\YfYu start h ev rec tail root stack).
{ intros h En Ch.
assert(Mem:memory h=memory(dec_clock x))by exact(f_equal(@memory 64 _)En).
assert(Gl:globals h=globals(dec_clock x))by exact(f_equal(@globals 64 _)En).
assert(Dom:memaddrs h=memaddrs(dec_clock x))by exact(f_equal(@memaddrs 64 _)En).
assert(Bh:be h=be(dec_clock x))by exact(f_equal(@be 64 _)En).
assert(MG:Yy h=Yy(dec_clock x))by(unfold Yy;rewrite Mem,Gl;reflexivity).
assert(Cdh:panSem.code h=panSem.code(dec_clock x))by exact(f_equal(@panSem.code 64 _)En).
split;[split;[rewrite Cdh;exact(proj1 Mx)|rewrite Dom;exact(proj2 Mx)]|].
split;[unfold YF in*;rewrite Gl;exact Ev|split;[exact Mem|split;[exact(Yhg(dec_clock x)h root stack ev rec tail l Nest MG Dom Xs)|]]].
split;[exact(Yko(dec_clock x)h _ _ _ _ _ _ Mem Gl Dom Bh Cc)|split;[exact(Yen(dec_clock x)h ev MG Buf)|]].
split;[unfold Y8,YaL in*;rewrite Gl;exact Arena|split;[exact(YfSv(dec_clock x)h root stack ev rec tail Nest Tl Mem Pk)|]].
exact(YfYv start(dec_clock x)h ev rec tail root stack MG Ch(conj L(conj Nest(conj Spill(conj Launch Banks))))). }
destruct(Yhj en u _ kk(proj1 Men)Bn Call W2)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- destruct(YfZY YV(dec_clock x)(Ya0 en(n2w(w2n b)))z(w2n b)rv Op4(proj1 Men)Hop DL Run)as(h&t&value&AtH&En&HRun&HEnd).
assert(Fb:Yh(Yaz(w2n b))=Yh guestFn_op_call)by(rewrite Op;reflexivity).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Iter AtH)as RootG.
destruct(Facts h En(YaE _ _ _ _ AtH))as(Mh&Evh&Mem&Xh&Chn&Bfh&Bah&Pkh&Xbh).
pose proof(Ya6 _ _ _ _ _ _ _ _ AtH Step HRun)as Ty.
assert(SF:Yl y=Yl t)by(rewrite End;exact HEnd).
destruct(call_op input ctxt s0 k h t root stack ev rec tail l bs tx msg fence first value lower D RootG Mh Nest Geo
(Writers h ev rec tail l RootG)Xh Chn Bfh Bah Pkh Xbh(fun en' R=>Fits h en' ev RootG Evh R)P1(P2 ev rec tail)
(Yae _ _ _ D)U P ltac:(lia)Prot HRun)as[Rj|Full].
+destruct Rj as(Xt&Ct&Ot).
assert(MGy:Yy y=Yy t)by(unfold Yy;rewrite(f_equal(@memory 64 _)SF:memory y=memory t),(f_equal(@globals 64 _)SF:globals y=globals t);reflexivity).
pose proof(Yhg t y root stack ev rec tail l Nest MGy(f_equal(@memaddrs 64 _)SF)Xt)as Xy.
pose proof(Yko t y _ _ _ _ _ _(f_equal fst MGy)(f_equal snd MGy)(f_equal(@memaddrs 64 _)SF)(f_equal(@be 64 _)SF)Ct)as Cy.
assert(Oy:Yeb(dec_clock x)y ev rec)by(intros a A;rewrite(f_equal fst MGy:memory y=memory t),(Ot a A);exact(f_equal(fun mm=>mm a)Mem)).
exact(YfYG start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy).
+exact(YfZ8 start t y bs tx msg fence first SF ltac:(lia)Full).
- destruct(YfZZ YV(dec_clock x)(Ya0 en(n2w(w2n b)))z(w2n b)exn Op4(proj1 Men)Hop DL Run)as(h&t&AtH&En&HRun&HEnd).
assert(Fb:Yh(Yaz(w2n b))=Yh guestFn_op_call)by(rewrite Op;reflexivity).
rewrite Fb in AtH,HRun.
pose proof(Yn _ _ _ _ _ _ Iter AtH)as RootG.
destruct(Facts h En(YaE _ _ _ _ AtH))as(Mh&Evh&Mem&Xh&Chn&Bfh&Bah&Pkh&Xbh).
destruct(YfZg start h t root stack ev rec tail l bs tx msg fence first exn Cs0 RootG Mh Nest
(Writers h ev rec tail l RootG)Xh Chn Bfh Bah HRun)as(Xt&Ct&Ot).
lazymatch type of Handler with evaluate(_,?st)=_=>set(uu:=st)in*end.
assert(Mz:mapped z)by exact(YQ _ _ _ _ Run Men).
assert(Mu:mapped uu)by exact Mz.
assert(MGu:Yy uu=Yy t).
{ exact(f_equal(@Yy _)HEnd). }
assert(Du:memaddrs uu=memaddrs t)by exact(f_equal(@memaddrs 64 _)HEnd).
assert(Bu:be uu=be t)by exact(f_equal(@be 64 _)HEnd).
pose proof(Yhg t uu root stack ev rec tail l Nest MGu Du Xt)as Xu.
pose proof(Yko t uu _ _ _ _ _ _(f_equal fst MGu)(f_equal snd MGu)Du Bu Ct)as Cu.
assert(Ou:Yeb(dec_clock x)uu ev rec)by(intros a A;rewrite(f_equal fst MGu:memory uu=memory t),(Ot a A);exact(f_equal(fun mm=>mm a)Mem)).
assert(Er:FLOOKUP(locals uu)(strlit "err")=Some exn).
{ unfold uu;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(YfZB(dec_clock x)uu u root stack ev rec tail l bs tx msg fence first exn Mu Nest Xu Cu Ou Er Handler)as(Xo&Co&Oo).
assert(MGy:Yy y=Yy u)by exact(f_equal(@Yy _)End).
pose proof(Yhg u y root stack ev rec tail l Nest MGy(f_equal(@memaddrs 64 _)End)Xo)as Xy.
pose proof(Yko u y _ _ _ _ _ _(f_equal fst MGy)(f_equal snd MGy)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Co)as Cy.
assert(Oy:Yeb(dec_clock x)y ev rec)by(intros a A;change(memory(Yl y)a=memory(dec_clock x)a);rewrite End;exact(Oo a A)).
exact(YfYG start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy).
Qed.






 
End QbET.

Module QXU.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi.
Open Scope N_scope.
Import finite_map.
Import QN Qk5 QJ Qa7 Qbi.
Local Opaque evaluate source_work Yi Yh.
Import asm.








Import Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi QN Qk5 QJ Qa7 Qbi QC2 QjP Qaw Qac QcI QU QDW QOr QeY Qacf QGw QoU Qch QjE Qag Qab Qap Qn5 QeF Qe2 Qeo Qbq Qaa QdX Qe8 QRT Q7S Qam.
Local Opaque evaluate source_work Yi Yh.
Definition Yjh(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "generic_create") |_=>false end.
Definition create_args:=match prefix_target Yjh[] (Yh guestFn_op_create)with Some(DecCall _ _ _ a _)=>a|_=>[]end.
Example YfZh:prefix_target Yjh[] (Yh guestFn_op_create)=Some(DecCall(strlit "started")One(strlit "generic_create")create_args after_started).
Proof. vm_compute;reflexivity. Qed.
Lemma YfZi:FLOOKUP Yi(strlit "generic_create")=Some((match guestFn_generic_create with Function f=>params f|_=>[]end),(Yh guestFn_generic_create,One)).
Proof. vm_compute;reflexivity. Qed.

 
End QXU.

Module QbEU.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qx7 Qa56 QNd Qa55 Qa53 Qbr QT QaN Qat QaE Qc7 QQ QcV QbS Qqt QQi.
Open Scope N_scope.
Import finite_map.

Import QdU Qdt QfG Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 QfU QsB QQB.


Import Q4S Q5j Qjc QaCn QeX Qlw Qgv QdI QiZ QaH Qn8 QaD QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM Qec QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qoe Quy Qb9T QVT QlA Q58 QcN Q59 QyE Qku QOI QJA Qyy QKS QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA QbY.

Import QHT Qbu Qbm QdQ Qi3 QaO Qjq Qep QaL QaX QkF QcW Qbp Qah QbX Qf4.

Import Qhz Qao Qa8 QhL QeY Qlu QkW QiV Qnr QlJ QdH QQC QSo.

Import QUU QU7 QVb QA5 Qi8 Qjv Qqi Qd9.

Import Qoy Qkf Qeo QxW QV9 QcZ QVu QIu QPs QI8 QwY QoQ Qj7 Qmw Qae6 QSp QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qqm QkD QpU QaU QeV QjR.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q50 QbD8.
Import Qiw QRN Qet QwG QPM QoN QfN QbD7 QbCy QEo QCd Qae QbJ Qjd QbD6 QbCx QbAJ Qhw Qm6 Qbq Qh7 Qqx Qfb QDe QlH QD8 Qng QUX QtM Qb3 QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QbDF QbDJ QbDL Q0y Qro QbDK QFZ Qa62 Qa3 Qe2 QbDI Qrj Q0Z QJs Qj8 QaB Qyx QbM Qk5 Qon QhY Qkd Qx6 Qi7 QeF Qbw Qbc QhP Qo2 Qh2 Qa2 Q7S QDW QoU QbDM QeN QbDC QkM.

Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP QqM Ql5 QaZ Qe5 Qx7 Qkl Qq7 Qbr Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QbDN QdX QRT Qjs QbDO Qbh Qpm QDx Qd8 QqH QxQ QyK QjE Qbg QaN Qch QbU Qog Qay Qkw Qe8 QqE Qwe Qa9c Qel QlW QaKt Q2y Qa7b QjP QC2 QD5 QXU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Import QdU Qdt QfG Qeg QcK QPF Qt6 QjK QP3 Qhm.


Import QRI QHD QbW Qa4 QfU QsB QQB.


Import Q4S Q5j Qjc QaCn QeX Qlw Qgv QdI QiZ QaH Qn8 QaD QB7 Qmy Qb9U QgP Qej Qnv Ql6 QaDr Qm4 QaMy QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM Qec QaCG QaC3 QLY QIH Qwd QN0 Qb9V QQM Qoe Quy Qb9T QVT QlA Q58 QcN Q59 QyE Qku QOI QJA Qyy QKS QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qib QzA QbY.

Import QHT Qbu Qbm QdQ Qi3 QaO Qjq Qep QaL QaX QkF QcW Qbp Qah QbX Qf4.

Import Qhz Qao Qa8 QhL QeY Qlu QkW QiV Qnr QlJ QdH QQC QSo.

Import QUU QU7 QVb QA5 Qi8 Qjv Qqi Qd9.

Import Qoy Qkf Qeo QxW QV9 QcZ QVu QIu QPs QI8 QwY QoQ Qj7 Qmw Qae6 QSp QAC QSy QN2 QiP QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad QDa QGK QdL Qqm QkD QpU QaU QeV QjR.

Import Q5f Qkm QVx QaR Qbd QaW QaA Qbb QaI Qd5 Qbj QR3 QEk.

Import QbCw ProtectedGlobal Q5t QbCv Q50 QbD8.
Import Qiw QRN Qet QwG QPM QoN QfN QbD7 QbCy QEo QCd Qae QbJ Qjd QbD6 QbCx QbAJ Qhw Qm6 Qbq Qh7 Qqx Qfb QDe QlH QD8 Qng QUX QtM Qb3 QbDA QaJ Qiu QqG QeZ Qgy QU8 QgA Qd3 Qac Qu1 QbDF QbDJ QbDL Q0y Qro QbDK QFZ Qa62 Qa3 Qe2 QbDI Qrj Q0Z QJs Qj8 QaB Qyx QbM Qk5 Qon QhY Qkd Qx6 Qi7 QeF Qbw Qbc QhP Qo2 Qh2 Qa2 Q7S QDW QoU QbDM QeN QbDC QkM.

Import Qat QaE QT QN QpC Qgl Qak Qa1 QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP QqM Ql5 QaZ Qe5 Qx7 Qkl Qq7 Qbr Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3 Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ QCg Qqa.
Import MessageFields Qn5 Qlc QdB QN6 Qk1 Qd4 QaF Qcg.
Import QbDN QdX QRT Qjs QbDO Qbh Qpm QDx Qd8 QqH QxQ QyK QjE Qbg QaN Qch QbU Qog Qay Qkw Qe8 QqE Qwe Qa9c Qel QlW QaKt Q2y Qa7b QjP QC2 QD5 QXU.
Local Opaque Yi guestAst evaluate dispatcher.

Definition YfZj f:=bool_decide(f=strlit "require_not_static") ||bool_decide(f=strlit "extend_memory_cost1") ||bool_decide(f=strlit "words_of").
Definition YfZk f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "compute_contract_address").
Definition YfZl f:=cc_bnd f||YfZj f||YfZk f.
Example create_prefix_checked:
Yj3 Ypt(effect_function YfZl 5)(before_mark Yjh(Yh guestFn_op_create))=true.
Proof. vm_compute;reflexivity. Qed.

 
End QbEU.
