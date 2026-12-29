From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0023 ProofBatch0022 ProofBatch0038 ProofBatch0046 ProofBatch0039 ProofBatch0003 ProofBatch0047 ProofBatch0036 ProofBatch0021 ProofBatch0006 ProofBatch0035 ProofBatch0040 ProofBatch0002 ProofBatch0053 ProofBatch0054 ProofBatch0013 ProofBatch0056 ProofBatch0005 ProofBatch0009 ProofBatch0004 ProofBatch0010 ProofBatch0018 ProofBatch0011 ProofBatch0020 ProofBatch0058 ProofBatch0043 ProofBatch0055 ProofBatch0061 ProofBatch0028 ProofBatch0014 ProofBatch0026 ProofBatch0025 ProofBatch0041 ProofBatch0045 ProofBatch0037 ProofBatch0057 ProofBatch0049 ProofBatch0029 ProofBatch0032 ProofBatch0042 ProofBatch0050 ProofBatch0052 ProofBatch0051 ProofBatch0044 ProofBatch0008 ProofBatch0060.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.

Module QaiH.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qab QQ Qaj Qau QbI Qfa QwM Q1W QvI Qai QbH Qav QjW QA4 QdQ Qfc QVi QiT QbF QY QbE QcI QCW QU QZ QaL QbD QlR QdG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qgp QaYS QaF Qac QaEz Qam Qc5 QgN QPK Qa3 Qag.
Theorem YdbH input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start preparation s ->
exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yj s rec 16=panSem.Word(n2w 0).
Proof.
intros D start Site.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yd9A start s C Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(YeE input ctxt s0 k QG.entry_call Yfs op(strlit "cur_cont")D Open ltac:(cbn;auto))as(prev&Cur).
destruct(YeE input ctxt s0 k QG.entry_call Yfs op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(Y2U op z parent prev(n2w 0)msg ret(YP _ _ C _ _ Open)Ev Cur K Arg Run)as(child&rec&Ret&Active&Current&A&B&Kind&Payload).
exists rec;change(FLOOKUP(globals(Yl s))(strlit "cur_cont")=Some(ValWord rec) /\Yj(Yl s)rec 16=panSem.Word(n2w 0));rewrite End;exact(conj Current Kind).
Qed.
End QaiH.

Module QaiI.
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
Import QNk Qll QFo QvU Qa5s QQt QQ Qk4 Qa68 QbF Qnu Qgp QX0 Qa3 Qa69 QcZ.
Import Qae4 QbM QYn ProtectedGlobal Qbz Qav.
Import Parameters.
Theorem YdbI {F}(s t:state 64 F)parent kind msg ret:
mapped s ->Y8 s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\YH child/\Yj t child 32=panSem.Word(n2w 0) /\Yad t child.
Proof.
intros Map(h&fp&sp& (Hp&Fp&Sp) &_&_&Floor&Order&Roof&_)Ev Cont K Msg E.
destruct(YaXd s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YdII entry u msg fp sp val Map eq_refl Fp Sp Floor Order Roof New)as(child& -> &Fr&Gap&B&L&Cap&Placed).
destruct(YcND entry u msg(ValWord child)Map eq_refl New)as(ch&Eq&Arena&_);injection Eq as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYc _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a ->memory z a=memory u a)).
{ apply(Yawi v z child parent kind msg ret Cv Arena(YaXb _ _ _ _(Cont:Yqb entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as(Position&Keep).
assert(Gf:FLOOKUP(globals z)(strlit "frame_mem_ptr")=FLOOKUP(globals v)(strlit "frame_mem_ptr")).
{ refine(YbG _ _(Ybx _ 4)YaMh _ v z _ Cv Tail);vm_compute;reflexivity. }
exists child;split;[exact Result|split;[exact Global|split;[exact Fr|]]].
assert(Field:forall i,i<=40 ->memory z(child+n2w i)%w=memory u(child+n2w i)%w).
{ intros i Off;apply Keep;rewrite Yq by(pose proof(w2n_lt sp);lia);lia. }
split;[change(memory z(child+n2w 32)%w=panSem.Word(n2w 0));rewrite Field by lia;exact L|].
change(Yad z child);unfold Yad,Yaa in*.
destruct Placed as(f&Low&Floor' &Len&Fit);exists f;split;[rewrite Gf;exact Low|].
rewrite !Field by lia;auto.
Qed.
Theorem YdbJ {F}(s t:state 64 F)parent kind msg ret:
mapped s ->Y8 s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\YH child/\Yad t child.
Proof.
intros M A E C K Msg Run;destruct(YdbI s t parent kind msg ret M A E C K Msg Run)as(child&R&Ev&Fr&_&Buf).
exists child;auto.
Qed.
End QaiI.

Module QaiJ.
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
Import QNk Qll QFo QvU Qa5s QQt QQ Qk4 Qa68 QbF Qnu Qgp QX0 Qa3 Qa69 QcZ.
Import Qae4 QbM QYn ProtectedGlobal Qbz Qav.
Import Parameters.
Import QaiI Qae9.
Definition YdbK {F}(s:state 64 F)child:=
exists cur gas,Yj s child 32=panSem.Word cur/\Yj s child 64=panSem.Word gas/\
w2n cur mod 32=0/\ YTj(w2n cur/32)+w2n gas<=200000000.
End QaiJ.

Module QaiK.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf Qab QQ Qaj Qau QbI Qfa QwM Q1W QvI Qai QbH Qav QjW QA4 QdQ Qfc QVi QiT QbF QY QbE QcI QCW QU QZ QaL QbD QlR QdG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qap Qgp QaYS QaF Qac QaEz Qam Qc5 QgN QiU QcA Qbz QPK QaiH QaiJ QaiI QVi QjH Qju Qba QiN Qae9.
Theorem YdbL input ctxt s0 k s child lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->YF s child ->
exists msg rec gas,memory s(msg+n2w 40)%w=panSem.Word gas/\Yj s child 112=panSem.Word msg/\Ypx s child rec/\
Yj s child 32=panSem.Word(n2w 0) /\Yj s child 64=panSem.Word gas/\Yj s child 192=panSem.Word(n2w 0) /\
(w2n gas<=200000000<->YdbK s child) /\
exists n,Yze 1 s=Some n/\ w2n gas+1<=n<=w2n gas+2.
Proof.
intros D start U P At Time Active.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(Yd9A start s C At)as(en&z&msg&ret&Open&Msg&Kind&Arg&Run&End&Clock).
destruct(Ycwn start s lower M B U P At Time)as(m&Arg' &Ext);unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
pose proof(path_mapped _ _ _ _ M Open)as Me;pose proof(YWn en z _ Run)as Tick.
destruct(Y3l start en(lower+1)M B U P Open ltac:(lia))as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Yaa(memory en)msg 120);pose proof(Ybp en msg 120)as L;destruct(Yj en msg 40)as[g]eqn:G;destruct(Yj en msg 48)as[bank]eqn:Bank.
pose proof(YGi en z parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Len.
destruct(YS1 en z parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order
(or_introl Gap)Room L Len G Bank Run)as(f&_&Ret&Ef&_&Field&Gas&_).
pose proof(YeE input ctxt s0 k QG.entry_call Yfs en(strlit "evm_empty")D Open ltac:(cbn;auto))as Empty.
destruct(YUN en z parent(n2w 0)msg hp fp sp ret Me Empty(conj Hp(conj Fp Sp))
(conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Len Ev Cur Kind Msg Run)as(_&Keep&_).
unfold YF in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Ef in Active;injection Active as Align;subst f.
destruct(Yaym en z parent(n2w 0)msg fp sp len g bank ret Me Empty Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Len G Bank Run)as(ch&Rc&_&_&_&Spill).
rewrite Ret in Rc;injection Rc as<-.
assert(Arena:Y8 en)by(exists hp,fp,sp;repeat split;assumption).
destruct(YdbI en z parent(n2w 0)msg ret Me Arena Ev Cur Kind Msg Run)as(ch&Rc&_&_&Zero&_);rewrite Ret in Rc;injection Rc as<-.
pose proof(f_equal(@memory _ _)End)as Mem;change(memory s=memory z)in Mem.
assert(Cells:Yj s child 32=panSem.Word(n2w 0) /\Yj s child 64=panSem.Word g/\Yj s child 192=panSem.Word(n2w 0)).
{ unfold Yj in*;rewrite Mem;auto. }
destruct(YdbH input ctxt s0 k s D At)as(rec&Cr&Tag).
assert(HG:globals s=globals z)by exact(f_equal(@globals _ _)End).
assert(E:YF s child)by(unfold YF;now rewrite HG).
exists msg,rec,g;split;[rewrite Mem,Keep;[exact G|rewrite Yq by lia;lia]|split;[unfold Yj in*;now rewrite Mem|split;[exact(conj E(conj Cr Tag))|]]].
destruct Cells as(Z&R&S);split;[exact Z|split;[exact R|split;[exact S|split]]].
- split;[intro Cap;exists(n2w 0),g;exact(conj Z(conj R(conj eq_refl Cap)))|].
intros(cur&fuel&Hz&Hg&_&Cap);rewrite Z in Hz;rewrite R in Hg;injection Hz as<-;injection Hg as<-;exact Cap.
- assert(Ch:spill_chain s child rec[(child,rec)])by(now constructor).
exists(Ygz s[(child,rec)]);split.
+unfold Yze,YcBU;unfold YF in E;rewrite E,Cr;cbn[ValWord];rewrite(YcBW _ _ _ _ Ch 1 ltac:(reflexivity));cbn[option_map];now rewrite YcBa.
+change(w2n g+1<=Ybi s child 64+Ybi s child 192+1+Yhd s child rec+0<=w2n g+2).
unfold Ybi;rewrite R,S;change(w2n(n2w 0:word 64))with 0;unfold Yhd;destruct(_&&_)%bool;lia.
Qed.
End QaiK.

Module QVA.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbE QJb QaT QJU QG Qdw Qb5 Qbk QOG Qdk QaL.
Definition YdbM(p:prog 64):=match p with If _(DecCall _ _ f[]_)_=>bool_decide(f=strlit "state_snapshot")|_=>false end.
Definition YCh:=map strlit["process_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"].
Definition Y1r:=outside_names(map strlit["process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++YCh).
Definition YdbN p:=negb(separated YdbM Y1r p).
Lemma YdbO {F} mark p(sys s t:state 64 F):
forallb(YaG mark Y1r)(functions guestAst)=true ->
forallb(YaG(fun q=>negb(separated mark Y1r q))(outside_names YCh))(functions guestAst)=true ->
excludes_site(fun q=>negb(separated mark Y1r q))(outside_names YCh)(Yh guestFn_process_unchecked_system_transaction)=true ->mark p=true ->
code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys p s ->
reached(Yh guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yh guestFn_process_unchecked_system_transaction)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark Y1r q=true).
{ intros q u At;pose proof(YaT(fun q=>negb(separated mark Y1r q)) (outside_names YCh)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark Y1r p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(Ydb4 mark Y1r Closed root sys p s
(YTi mark Y1r Closed root sys p s C Safe A Live)Hit C p t
(YTi mark Y1r Closed root sys p t C Safe B Live)Hit)).
Qed.
Example preparation_unique_tables:
forallb(YaG YdbM Y1r)(functions guestAst)=true/\
forallb(YaG YdbN(outside_names YCh))(functions guestAst)=true/\
excludes_site YdbN(outside_names YCh)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem YMV {F}(sys s t:state 64 F):
code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys preparation s ->
reached(Yh guestFn_process_unchecked_system_transaction)sys preparation t ->s=t.
Proof. destruct preparation_unique_tables as(A&B&C);exact(YdbO YdbM preparation sys s t A B C eq_refl). Qed.
Import QgN.
Example prepared_unique_tables:
forallb(YaG YbMx Y1r)(functions guestAst)=true/\
forallb(YaG(fun q=>negb(separated YbMx Y1r q))(outside_names YCh))(functions guestAst)=true/\
excludes_site(fun q=>negb(separated YbMx Y1r q))(outside_names YCh)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem YdbP {F}(sys s t:state 64 F):code sys=Yi ->
reached(Yh guestFn_process_unchecked_system_transaction)sys prepared s ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared t ->s=t.
Proof. destruct prepared_unique_tables as(A&B&C);exact(YdbO YbMx prepared sys s t A B C eq_refl). Qed.
End QVA.

Module QaiL.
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
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv QaEw QaF Qjq QiW QaMt Qbn Qabu.

Import asm.
Import QKg QbL QaB.
Import panLang.
Import QVW QBJ QZX QiB Qac4 QacB Qad QcW Qae Qa3 Qab QKQ Q6U Qap QacD QaEx QaAc Qkw Qai QQ Qaw Qa5u QiW QaV.

Import QacE Qf8 QUx QAN QaG Qabu QacU QacC QacG QacX.
Definition YWN j:=j<=272/\ ~List.In j[48;56;80].
Lemma YdbQ child msg j:YdS child ->YH child ->w2n msg+176<=scratchStart ->YWN j ->
(forall i,List.In i[104;112;120;168] ->(child+n2w j)%w<>(msg+n2w i)%w) /\
(forall i,List.In i[48;56;80] ->(child+n2w j)%w<>(child+n2w i)%w).
Proof.
intros Cells Fr Size(Fit&Free);split;intros i In Eq;apply(f_equal w2n)in Eq.
- assert(I:i<=168)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite !Yq in Eq by(pose proof(proj1 Cells);change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616 in*;lia);pose proof(proj1 Fr);lia.
- assert(I:i<=80)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite !Yq in Eq by(pose proof(proj1 Cells);lia);apply Free;replace j with i by lia;exact In.
Qed.
Lemma YdbR {F}(en:state 64 F)child msg j:
mapped en ->YF en child ->YdS child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->YWN j ->
forall initial p,Y0P p=true ->forall s r t,reached YaI en p s ->Ymt(child+n2w j)%w initial s ->
evaluate(p,s)=(r,t) ->Ymt(child+n2w j)%w initial t.
Proof.
intros M Ev Cells Fr Link Size Slot initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(YwX _ _ _ _(Ydk _(@Yg5 _)p Pure s t r(YP _ _(proj1 M)_ _ At)Run)Before).
- destruct p;try discriminate Direct;destruct(YdbQ child msg j Cells Fr Size Slot)as(Msg&Frame).
unfold Ymt in*;rewrite(Yd9d en s t child msg(child+n2w j)%w _ _ r M Ev Cells Link(fun i I _=>Msg i I)Frame At Direct Run);exact Before.
Qed.
Lemma YdbS {F}(en s t:state 64 F)child msg rv j:
mapped en ->YF en child ->YdS child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->YWN j ->
Ygb en(child+n2w j)%w ->reached YaI en Yfz s ->
evaluate(Yfz,s)=(Some(panSem.Return rv),t) ->Yj t child j=Yj s child j.
Proof.
intros M Ev Cells Fr Link Size Slot Order At Run.
assert(Kept:YdW YaI en(Ymt(child+n2w j)%w(Yj s child j))Yfz).
{ refine(Yyl _ _ _(YwX _ _)Y0P _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(YdbR en child msg j M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(YbqL en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma YdbT {F}(en s t:state 64 F)child msg j:
mapped en ->YF en child ->YdS child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->YWN j ->
reached YaI en Yn2 s ->evaluate(Yn2,s)=(None,t) ->Yj t child j=Yj s child j.
Proof.
intros M Ev Cells Fr Link Size Slot At Run.
assert(Kept:YdW YaI en(Ymt(child+n2w j)%w(Yj s child j))Yn2).
{ refine(Yyl _ _ _(YwX _ _)Y0P _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(YdbR en child msg j M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End QaiL.

Module QaiM.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qabz Qf8 QE7 QZ Qbn Qks Qac9 Q5q QacC QacE Qac8 QacF QbZ Qap Qjs QZX QKg QacV QacU QiW QIl QaF QacX QacZ Qaca QOg QSJ Qbc QaiL.
Theorem YdbU input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
reached YaI en Yfh gate ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->Yj en child 112=Word msg ->
YcV gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->
List.In j[8;16;232] ->Ygb en(child+n2w j)%w ->Ydc gate child msg ->evaluate(Yfh,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 136=Yj gate msg 136/\Yj ended child j=Yj gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:YWN j/\ j<>64/\ j<>184)by(destruct J as[<-|[<-|[<-|[]]]];unfold YWN;cbn;intuition lia).
destruct Safe as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaI en Yfz u ->evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YRH start en u ended lower child msg rv a M(Yae _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yz)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ykt en msg x/\Ykt en msg y).
{ split;[left;unfold YB;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaI en Yfz u ->evaluate(Yfz,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YdbS en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YG8 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Yfh gate Yfz end_arm/\evaluate(Yfz,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yah base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKv gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycf copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd9j copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Rest)
as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd9l input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YdbT en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yz)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yz)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ykt en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YHb owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YRJ en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End QaiM.

Module QaiN.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qabz Qf8 QE7 QZ Qbn Qks Qac9 Q5q QacC QacE Qac8 QacF QbZ Qap Qjs QZX QacG QYN QSJ Q5X QL8 QBA QKg Q8W Qce QAN Qabu Qnk QiW QacW Qacb QaiM.
Theorem YdbV input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdS child ->YH child ->Yan en child 112 msg ->Ydc en child msg ->
YfV en msg bs ->YcV en bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->Ygb en(child+n2w 168)%w ->
List.In j[8;16;232] ->Ygb en(child+n2w j)%w ->evaluate(YaI,en)=(Ydt false rv,ended) ->
Yj ended child j=Yj en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YD7 false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEu en msg bs Inputs)Run)
as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YGe),site)=(Ydt false rv,last))in Eval.
destruct(YEw false YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhN(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:YcV ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycy ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros a Owned;destruct(Yxr bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd9Q input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaI en Yfh gate/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaI en Yfh gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt false rv,z) /\Yl end_post=Yl z).
{ exact(YJy _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:YcV gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykt en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydc gate child msg).
{ exists tab;split;[rewrite(proj2(Yak _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(YdbU input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_&Held).
change(Yj(Yl ended)child j=Yj en child j);rewrite Final,Exit,Z;change(Yj z child j=Yj en child j).
rewrite Held;unfold Yj;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End QaiN.

Module QaiO.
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
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qap QaG.
Local Opaque guestAst Yi evaluate.
Import QGe Qeh Q8d ProtectedGlobal Qah Qj3 Qaci QU Qab Qae Qad QAn QaA Qak QQ.
Import Parameters.

Import Qd4 Qgy QBo QaF Qcg QgH Qb7 Qch Qbr QaL QaN QaB.
Import QU6 QVF Qda Qdk ProtectedGlobal Qg7 Qah QrR Qat QaE QkS.
Lemma YdbW {F}(en z:state 64 F)v cap:
code en=Yi ->Yd7 cap(globals en) ->evaluate(YaY,en)=(Some(panSem.Return v),z) ->Yd7 cap(globals z).
Proof.
intros C Order Run.
assert(Marks:Ybq6 en cap 0)by(intros st sh tail R _;exact(YbqD en st cap _ C Order R eq_refl)).
exact(Ybq9 en cap 0 C Marks(YaY,en)(reached_root _ _)depth_locally_safe _ _ Run Logic.I(N.le_0_l _)Order).
Qed.
Example depth_keeps_frame_floor:call_global_check(strlit "frame_mem_ptr")(enabled(YFd(strlit "frame_mem_ptr")))YaY=true.
Proof. vm_compute;reflexivity. Qed.
End QaiO.

Module QaiP.
Import Qar QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QES QaiC QacS Qbs.
Theorem YdbX input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YaU ex bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
Ya sys(strlit "target")target ->96<=w2n target ->w2n target+24<=w2n bs ->memory ef target=memory ex target.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Target Low High.
pose proof(Yn _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd96 _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaU mark bs tx msg fence first owns)by(change(YaU(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Y96 mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc1 mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Obs:YHb owns target).
{ left;exists(n2w 88),(w2n bs+80-88);split;[apply Cover;left;left;unfold Ybq;right;right;right;right;right;auto|unfold YB;change(w2n(n2w 88:word 64))with 88;lia]. }
assert(Rpair:YaU result bs tx msg fence first owns/\memory result target=memory after target).
{ destruct(Yx3 _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|change(memory(Yl result)target=memory after target);now rewrite Hit].
change(YaU(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaU m bs tx msg fence first owns)by(change(YaU(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Y96 m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc1 m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(Yd94 input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(Yn _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb).
split;[change(YaU(Yl result)bs tx msg fence first owns);rewrite Final;exact End|].
change(memory(Yl result)target=memory after target);rewrite Final;change(memory last target=memory after target).
pose proof(Yn _ _ _ _ _ _ Site Where)as ReadAt.
rewrite(YdbA input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder target v D Sys ReadAt U P(Yn8 z bs pl rows n bo arr tx log builder msg fence first owns Cover G3)Floor K3 Low ltac:(lia)Read Time Target),(Wz target Obs).
change(memory(Yl m)target=memory after target);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YXY start lookup next M(Yae _ _ _ D)Root Hn)as An.
destruct(Ymz input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaU lookup bs tx msg fence first owns).
{ apply(YHg result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
change(memory(Yl ef)target=memory ex target);rewrite Exit;change(memory codefin target=memory ex target).
rewrite(YdbC lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M Root) (Yn8 lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code ltac:(lia)ltac:(lia)).
pose proof Gr as(h2&_o&_f&_w&H2&_&_&Bf&Tf&Mf&Mt&End&_);unfold Yo in H,H2;rewrite H in H2;injection H2 as<-.
rewrite(Old target ltac:(lia)),Wr,(Wa target Obs);change(memory(Yl mark)target=memory ex target);now rewrite Entry.
Qed.
End QaiP.

Module QaiQ.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QbG Qac3 QVW Qac4 QBJ QgD Qabz Qf8 QE7 QZ Qbn Qks Qac9 Q5q QacC QacE Qac8 QacF QbZ Qap Qjs QZX QacG QYN QSJ Q5X QL8 QBA QKg Q8W Qce QAN Qabu Qnk QiW QacW Qacb QaiP.
Theorem YdbY input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first operand:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdS child ->YH child ->Yan en child 112 msg ->Ydc en child msg ->
YfV en msg bs ->YcV en bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->w2n YG<=w2n bs ->Ygb en(child+n2w 168)%w ->
Ygb en(child+n2w 112)%w ->evaluate(YaI,en)=(Ydt false rv,ended) ->
Ya sys(strlit "target")operand ->Yj en msg 104=panSem.Word operand ->
Yj ended msg 168=panSem.Word(n2w 1) \/memory ended operand=memory en operand.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run Targ Op.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YD7 false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEu en msg bs Inputs)Run)
as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_&Field104&_);rewrite Field104 in Op;injection Op as<-;rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YGe),site)=(Ydt false rv,last))in Eval.
destruct(YEw false YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhN(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:YcV ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Ycy ptr 20 a ->exists b len,base b len/\YB b len a).
{ intros a Owned;destruct(Yxr bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd9Q input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
pose proof(YdbX input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Targ ltac:(unfold sourceBase in Low;lia)High)as Hold.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaI en Yfh gate/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaI en Yfh gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(Yfh,gate)=(Ydt false rv,z) /\Yl end_post=Yl z).
{ exact(YJy _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:YcV gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcV(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykt en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydc gate child msg).
{ exists tab;split;[rewrite(proj2(Yak _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yd9c input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as[Disabled|Same].
all:change(Yj(Yl ended)msg 168=panSem.Word(n2w 1) \/memory(Yl ended)ptr=memory en ptr);rewrite Final,Exit,Z.
- left;exact Disabled.
- right;change(memory z ptr=memory en ptr);rewrite Same.
+change(memory(Yl gate)ptr=memory en ptr);rewrite Gp,FramePost;change(memory ef ptr=memory en ptr);rewrite Hold;change(memory(Yl ex)ptr=memory en ptr);now rewrite Frame,Eq.
+pose proof G as(hp0&o&f&w&_&_&Hi&Bf0&Tf0&Mf0&Top0&Hf&_);change(w2n Yz)with scratchStart in Hi;lia.
+intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yq in V by(pose proof(w2n_lt hp);lia);lia.
+intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yq in V by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QaiQ.

Module QaiR.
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
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qv2 QQd QKQ QOf QPd QAI Qca Qdn Qdi Qmb QJ7 Qabn Q7P Qxz QbO Qpx Qzo Qbv Qe0 Qac0 Q6U Qfc Qe3 Qr6 QNE Q5X QE7 Qjs Qdk QL8 Qf8 QdQ Qbn QWn QacT Qks Qyh QvT QbZ QiW Qa8 QDQ Qts Qg7 Qbh Qa3 Qab QaF Qacc.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg/\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import QaiQ.
Import QaiN QaiO Qd4 QU6 Qda Qah ProtectedGlobal.
End QaiR.

Module QaiS.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QeT QVW QaQ QcC Qqr Qlt QaB QhR Qc0.
Definition warm_mark_args:list(exp 64):=[Ygk 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import QcW QgD QaA Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qap.
Lemma returning_delegation_fee {F}(s t:state 64 F)child fee:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yd8F fee,s)=(None,t) ->
locals t=locals s/\globals t=globals s/\forall a,a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a.
Proof.
intros M Ev Charge;destruct(Yc1 s t None _ _ Charge)as(pc&l&sh&rv&done_& (vals&_&L&_) &Call&Fr&Names).
assert(Fee:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fee in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YJV(set_locals l(dec_clock s))done_ child rv Ev Call)as(G&Word).
split;[exact Names|split;[change(globals(Yl t)=globals s);now rewrite Fr|intros a A B;change(memory(Yl t)a=memory s a);rewrite Fr;exact(Word a A B)]].
Qed.
Import Qcp QhE Qacw QeP Qbj Qbz.
Lemma YdbZ {F}(s t:state 64 F)child fee floor a b tab:
mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yan s child 168 tab ->YeT s floor child a b ->
evaluate(Yd8F fee,s)=(None,t) ->
YeT t floor child a b/\locals t=locals s/\globals t=globals s/\Yan t child 168 tab.
Proof.
intros M Fr Ev(D&Cell) (Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)E.
destruct(returning_delegation_fee s t child fee M Ev E)as(Names&Gl&W).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Off:forall i,i<=200 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;rewrite Yq by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Keep:forall i,i=168 \/i=176 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia. }
assert(Row:forall r,YaP s floor r ->YaP t floor r).
{ intros r R;apply(Yep s t floor r R Dom Byte).
pose proof(YdCl s floor r R)as((Base&Width&Wide&Rep) &_).
intros base len addr Seg(Lo&Hi);pose proof(YcA s Yz _ _ _ _ Rep Base Wide base len Seg)as(_&_&End).
pose proof(proj1 Fr)as Bound;change(w2n Yz<=w2n child)in Bound;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia. }
split;[|split;[exact Names|split;[exact Gl|split;[now rewrite Dom|unfold Yj;rewrite Keep by auto;exact Cell]]]].
unfold YeT,Yaa in*;rewrite !Keep by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Row a Ra)(conj(Row b Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QaiS.

Module QaiT.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QeT QVW QaQ QcC Qqr Qlt QaB QhR Qc0.
Definition warm_mark_args:list(exp 64):=[Ygk 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.


Import QcW QgD QaA Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qac5 Qabv QVW QaiS QhE Qun Qcp QjI Qap Qbz.
End QaiT.

Module QYU.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QhE Qap QZ Qbz Qcp QeP Qbj Qa5.
Open Scope N_scope.
Lemma Ydba {F}(s t:state 64 F)hp child a b:
YeT s hp child a b ->YH child ->memaddrs t=memaddrs s ->be t=be s ->
(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
(forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) ->YeT t hp child a b.
Proof.
intros(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)(Low&End&_)Dom Byte Old High.
assert(P:forall r,YaP s hp r ->YaP t hp r).
{ intros r R;apply(Yep s t hp r R Dom Byte).
pose proof R as((Base&Width&Wide&Rep) &_);intros base len addr Seg(Lo&Hi).
pose proof(YcA s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound);apply Old;lia. }
assert(C:forall off,off<=176 ->Yaa(memory t)child off=Yaa(memory s)child off).
{ intros off Small;unfold Yaa;f_equal;apply High;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YeT;rewrite !C by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra)(conj(P b Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QYU.

Module QaiU.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabw Qaby Qabr Qnk Qwe Qabx QbG QcW.
Definition delegation_outcome(err:option(v 64)):=match err with Some e=>Some(Exception(strlit "EvmErr")e)|None=>None end.
Lemma finished_delegation_bind {F} root(start s t:state 64 F)k sh f args q err:
code s=Yi ->@Y83 F f ->reached root start(DecCall k sh f args q)s ->
evaluate(DecCall k sh f args q,s)=(delegation_outcome err,t) ->
exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(delegation_outcome err,last) /\Yl t=Yl last.
Proof.
intros C Safe R E;destruct err as[e|].
- destruct(Yd7v _ _ _ _ _ _ _ _ _ _ C Safe R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&Site&End&Exit).
exists vs,b,ls,rt,v0,z,last;auto 7.
- destruct(YBu _ _ _ _ _ _ _ _ _ R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&_&Site&End& ->).
exists vs,b,ls,rt,v0,z,last;repeat first[split;[assumption|]|assumption|reflexivity].
Qed.
Import QVW Qcp QhE QeP Qbj QaiT Qap Qbz Qabz QYU Qb8 QaiS Qun.
Lemma Ydbb {F}(s t:state 64 F)floor hp stop child a b:
YeT s floor child a b ->w2n floor<=w2n hp ->YH child ->w2n hp+20<=w2n Yz ->
Yd8N s t hp stop ->memaddrs t=memaddrs s ->be t=be s ->YeT t floor child a b.
Proof.
intros Rows Older Fr Room(_&_&W)Dom Byte.
apply(Ydba s t floor child a b Rows Fr Dom Byte).
- intros addr Low;apply W;left;lia.
- intros addr High;apply W;right;change(w2n hp+20<=scratchStart)in Room;lia.
Qed.
Lemma Ydbc {F}(s t:state 64 F)msg child hp stop:
Ybg s child msg ->YH child ->w2n msg+176<=w2n hp ->w2n hp+20<=w2n Yz ->
Yd8N s t hp stop ->Ybg t child msg.
Proof.
intros(A&B)(Low&End&_)Msg Room(_&_&W);change(w2n child+280<=2965299200)in End;change(w2n hp+20<=scratchStart)in Room.
assert(C:forall i,i<=176 ->Yaa(memory t)child i=Yaa(memory s)child i).
{ intros i I;unfold Yaa;f_equal;apply W;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall i,i+8<=176 ->Yaa(memory t)msg i=Yaa(memory s)msg i).
{ intros i I;unfold Yaa;f_equal;apply W;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
unfold Ybg;rewrite !C,!M by lia;exact(conj A B).
Qed.
End QaiU.

Module QaiV.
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
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv QaEw QaF Qjq QiW QaMt Qbn Qabu.

Import asm.
Import QKg QbL QaB.
Import panLang.
Import QVW QBJ QZX QiB Qac4 QacB Qad QcW Qae Qa3 Qab QKQ Q6U Qap QacD QaEx QaAc Qkw Qai QQ Qaw Qa5u QiW QaV QacC.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yfz s ->lower<=clock(snd(evaluate(Yfz,s))) ->
w2n addr<scratchStart ->forall initial site args,YN site(strlit "compute_jumpdests")args ->
YcE Yfz s(Ymt addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(Yn _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YaO _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(Yd8o start u site args lower M B U P Here Site ltac:(lia))as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 Mu)in Look.
exfalso;exact(Ym7 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock u))t x(proj1 Mu)Run). }
destruct(YbUv u t args b ls rt v Mu Enter Run)as(len& -> &Len&Fit).
destruct(Y2z(set_locals ls(dec_clock u))t len fp sp v(proj1 Mu)Len Fit Fp Sp Order Run)
as(bm&_&Lo&_&_&Keep);unfold Ymt in*;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)Yfz)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qrn QaiL QaI QhE Qb8.
Theorem Ydbd {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv pl rows n bo arr log builder floor a b:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaI en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->
Yj en child 112=Word msg ->reached YaI en Yfz s ->
owns fence(w2n first-w2n fence) ->YaU s bs tx msg fence first owns ->
evaluate(Yfz,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YeT s floor child a b ->Ybg s child msg ->
(forall f,f=168 \/f=176 ->Ygb en(child+n2w f)%w) ->
exists hp,YeT t hp child a b/\Ybg t child msg.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time Rt R L Order.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof G as(hp&_&_&_&Ptr&_&Hi&_&_&_&Top&First&_).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists hp;apply(YdCz s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt Ptr R L Dom Byte).
- intros addr Fit Away.
assert(Below:forall i,i<=192 ->addr<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:YdW Yfz s(Ymt addr(memory s addr))Yfz).
{ refine(Yyl _ _ _(YwX addr(memory s addr))Y0P _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y0P in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YwX _ _ _ _(Ydk _(@Yg5 _)p Pure u z o(YP _ _(proj1 Me)_ _(Yn _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold Ymt in*;rewrite(Yd8A en u z child msg addr _ _ o Me Ev Cells Link Away Below(Yn _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower addr M B U P(Yn _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
- intros j J;apply(YdbS en s t child msg rv j Me Ev Cells Fr Link);try assumption.
+change(w2n hp<=scratchStart)in Hi;lia.
+split;[lia|cbn;lia].
+exact(Order j J).
Qed.
End QaiV.

Module QaiW.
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
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QQv QaEu QaO QaEv QaEw QaF Qjq QiW QaMt Qbn Qabu.

Import asm.
Import QKg QbL QaB.
Import panLang.
Import QVW QBJ QZX QiB Qac4 QacB Qad QcW Qae Qa3 Qab QKQ Q6U Qap.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YdS ev ->
Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->
YdW YaI en(Ymt addr initial)Yn2.
Proof.
intros M Ev Cells V Away Below.
refine(Yyl _ _ _(YwX addr initial)Y0P _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold Y0P in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YwX _ _ _ _(Ydk _(@Yg5 _)p Pure s z o(YP _ _(proj1 M)_ _ Visit)E)Val).
+destruct p;try discriminate Direct;unfold Ymt in*;rewrite(Yd8A en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)Yn2)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import Qrn QaiL QaI QhE Qb8.
Theorem Ydbe {F}(en s t:state 64 F)child bs tx msg fence first owns pl rows n bo arr log builder floor a b:
mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->
Yj en child 112=Word msg ->reached YaI en Yn2 s ->
owns fence(w2n first-w2n fence) ->YaU s bs tx msg fence first owns ->
evaluate(Yn2,s)=(None,t) ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YeT s floor child a b ->Ybg s child msg ->
exists hp,YeT t hp child a b/\Ybg t child msg.
Proof.
intros M Ev Cells Fr Link At Reg G Run Rt R L.
pose proof G as(hp&_&_&_&Ptr&_&Hi&_&_&_&Top&First&_).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists hp;apply(YdCz s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt Ptr R L Dom Byte).
- intros addr Fit Away.
assert(Below:forall i,i<=192 ->addr<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg addr(memory s addr)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
- intros j J;apply(YdbT en s t child msg j M Ev Cells Fr Link);try assumption.
+change(w2n hp<=scratchStart)in Hi;lia.
+split;[lia|cbn;lia].
Qed.
End QaiW.

Module QaiX.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ QbO Qbv Qaf QU Qai QbH QmA Qky QYB QY QaO QgV QjW Qde QNo QgS QdT QY8 Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import finite_map.
Import panLang.
Import Qjw Qgj Qc6 Qdp Qjn Qae QZ Qad QZl Qaa Qdb.
Import SourceSemantics.
Import Qi2 QA4 QvJ QmW QaL QcI Qzo QfF Qac Qaj Qau Qap Q0t Qpx QEg Qr6 Qi1 QdQ Qfc.
Local Opaque guestAst.
Import Qab QdQ Qvn Qeh Qmb QNE QJ7 QyC Qbn QbZ QnP QbX Qao QaF Q0e Qb7 Qag Q5p Qjq QnO QaX QdG Qe3 Qdk Qac QbI Qrq Qf8 QT1 Q41 QSU QaQ QbQ QaH Qad Qav QPJ QrA QZ.
Import alignment.
Import QTh QTk QE7 Qf8 QEg Q15 Qfu.
Import lemmas.
Import asm.
Import panLang.
Import Qaab Qky QbD Qam Qbl Qax Qao Qc0 QaZ Qaw QL8 Qn4 QiB.
Local Opaque guestAst Yi evaluate.
Import QgB QaN QO8 Qac QZX QtT QBJ Qbo Qa0 Qae Qad Qo0 Qbc QdI Qabv QaH QcN Qii Qbg Qak Qag.

Import QeT QaQ QcC Qqr Qlt QaB QhR Qc0 Qac8 QacY QIl QcW QgD QaA Qdz Qa5 QaW Qb2 Qaq QAn Q63 Qac5 Qabv QVW QaiS QhE Qun Qcp QjI Qap Qbz.
Theorem Ydbf {F}(copied last:state 64 F)child tab key bs tx msg fence first owns floor hp account storage:
mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yan copied child 168 tab ->Yj copied msg 152=Word tab ->YaU copied bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycy key 20 a ->exists b len,owns b len/\YB b len a) ->
YeT copied floor child account storage ->w2n floor<=w2n key ->aligned 3 key ->Yo copied hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n key+20<=w2n hp ->
evaluate(Ykm,copied)=(None,last) ->
exists warmed fin,reached Ykm copied Yjd warmed/\evaluate(Yjd,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaU warmed bs tx msg fence first owns/\(exists stop target,w2n floor<=w2n stop/\YeT warmed stop child target storage) /\forall a,YHb owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Rows Low Ak H Ah Lim FitHp Run;pose proof(reached_root Ykm copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YBu _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd8D c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YDN,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yan mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yj;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yj mid msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(Hm:Yo mid hp)by(unfold Yo;rewrite Gl;exact H).
assert(Rm:YeT mid floor child account storage).
{ destruct Rows as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
unfold YeT;rewrite Mem;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(YhG copied mid floor account Mem Dom Byte Ra)(conj(YhG copied mid floor storage Mem Dom Byte Rb)(conj Apart(conj Ca Cb)))))))). }
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaU mid bs tx msg fence first owns).
{ refine(YHg copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yo;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya4 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd8Y mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
destruct(YdbZ mid warmed child 100 floor account storage tab Mm Fr Em Sm Rm Branch)as(Rw&_).
split;[exists floor,account;exact(conj(N.le_refl _)Rw)|].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_&_&Paid);now rewrite(Paid a X Y),Mem.
- destruct(Ya4 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd8Y mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd9i paid warmed child tab key bs tx msg fence first owns(YQ _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
destruct(YdbZ mid paid child 3000 floor account storage tab Mm Fr Em Sm Rm Fee)as(Rp&_).
assert(Hp:Yo paid hp)by(unfold Yo;rewrite GpGl;exact Hm).
destruct(YdCt paid warmed child tab key floor hp account storage(YQ _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Rp Fr Low Ak Hp Ah Lim FitHp Warm)as(_&stop&target&Span&Rw).
split;[exists stop,target;split;[lia|exact Rw]|].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_&_&Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End QaiX.

Module QaiY.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QhE Qap Qbz Qb8.
Lemma Ydbg {F}(s t:state 64 F)bs tx msg fence first owns child:
YaU s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->YH child ->
(forall a,YHb owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a) ->
Ybg s child msg ->
Ybg t child msg/\ Yaa(memory t)child 168=Yaa(memory s)child 168.
Proof.
intros G Region Fr Keep(Ac&St).
pose proof G as(hp&old&fresh&warm&_&_&Lim&_&_&_&MsgEnd&First&_).
destruct Fr as(Scratch&End&_);change(w2n child+280<=2965299200)in End.
assert(C:forall off,off=168 \/off=176 ->Yaa(memory t)child off=Yaa(memory s)child off).
{ intros off O;unfold Yaa;f_equal;apply Keep.
- right;change(w2n Yz)with scratchStart;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall off,off+8<=176 ->Yaa(memory t)msg off=Yaa(memory s)msg off).
{ intros off Small;unfold Yaa;f_equal;apply Keep.
- assert(Ext:message_external_word msg(msg+n2w off)%w).
{ left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exact(proj1(message_external_region s bs tx msg fence first owns _ G Region Ext)).
- intro E;apply(f_equal w2n)in E;change(w2n Yz)with scratchStart in Lim;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;unfold scratchStart in*;lia);lia.
- intro E;apply(f_equal w2n)in E;change(w2n Yz)with scratchStart in Lim;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;unfold scratchStart in*;lia);lia. }
unfold Ybg;rewrite !C,!M by lia;auto.
Qed.
End QaiY.

Module Q25.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD QSK Qcp QaA.
Theorem Ydbh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key item hp:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
let owns:=YS bs pl rows n bo arr tx log builder fence first in
R s ->List.In row tx_rows ->Yan s tx(record_offset row)(Yx item) ->
Yo s hp ->YaP s hp item ->
YJF(Yx item)(array_order(table_arrays_at item))(YcZ(table_arrays_at item))key hp(Yau item) ->
mapped s ->Ya s(strlit name)key ->evaluate(YdX(record_offset row)name,s)=(None,t) ->
R t/\ (exists stop target,Yo t stop/\w2n hp<=w2n stop<=w2n Yz/\Yx target=Yx item/\Yau target=Yau item/\YaP t stop target) /\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros R owns Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(Yk9 s t _ name tx(Yx item)key(proj1 M)TG Slot K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
destruct(YdGC en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(Yh3 s en hp item Entry Row)Pe Al Limit Rel Me T Key V Body)
as(stop&target&Hp&Span&Addr&Size&Done&Tables' &Keep).
split;[eapply Ycl;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yo(Yl t)stop);rewrite Exit;exact Hp|exact(conj Span(conj Addr(conj Size(Yh3 fin t stop target Exit Done))))]|].
intros base bytes addr O C;change(memory(Yl t)addr=memory(Yl s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
End Q25.

Module Q7w.
Import QcF Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qaq Qbt QcF QaI QaA Qbj QgG Qaz Qbc QkZ.
Lemma Ydbi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=YE bs in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->
Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Lo End Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold Yo;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(YkD s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
assert(Key:YS bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Key Seg);unfold YU in Away;apply W;lia.
Qed.
End Q7w.

Module Qr2.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD QSK Qcp QaA QeP Q25 Q7w.
Definition YfO {F}(s:state 64 F)(tx buf:word 64):=
exists hp item,Yo s hp/\Yan s tx 40(Yx item) /\YaP s hp item/\
Yau item=52/\ w2n buf+59<=w2n(Yx item).
Lemma Yw8 {F}(s t:state 64 F)tx buf:
YfO s tx buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
memory t=memory s ->YfO t tx buf.
Proof.
intros(hp&item&Ptr& (D&G) &Row&Size&Older)Gl Dom Byte Mem;exists hp,item.
split;[unfold Yo;now rewrite Gl|split;[split;[now rewrite Dom|unfold Yj in*;now rewrite Mem]|]].
exact(conj(YhG s t _ _ Mem Dom Byte Row)(conj Size Older)).
Qed.
Lemma Ydbj {F}(s t:state 64 F)tx buf:
YfO s tx buf ->w2n buf+64<=w2n tx ->w2n tx+72<=dimword 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->
YfO t tx buf.
Proof.
intros(hp&item&Ptr& (D&G) &Row&Size&Older)Floor Fit Gl Dom Byte W.
exists hp,item;split;[unfold Yo;now rewrite Gl|split].
- split;[now rewrite Dom|unfold Yj in*;rewrite W;[exact G|right;rewrite Yq by lia;lia]].
- split;[|exact(conj Size Older)].
apply(Yep s t hp item Row Dom Byte).
pose proof Row as((Base&Width&Stride&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_) &_).
destruct Layout as((F0&N0&O0) &K0&K1&_).
intros b n a[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]] [Low Top];apply W;right;unfold YcZ in*;nia.
Qed.
End Qr2.

Module QVB.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb.
Theorem Ydbk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf hp r key value ret:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
Yo s hp ->Ybe s hp r ->
Yav owns r ->(forall q,YaP s hp q ->Yan s tx 40(Yx q) ->Yav(YZ q)r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YfO t tx buf.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds)
(h0&q&P0&Slot&Row&Size&Low)Ptr Ready Outside Peers M T K V Run.
unfold Yo in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Ykj s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YoS s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*].
assert(O:owns tx 72)by(left;right;auto).
destruct(Bounds tx 72 O)as(L&N&End).
rewrite(W tx 72 _ L N End(proj1(Yfg _ _)Outside tx 72 O));[exact Cell|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(conj Size Low)];apply(Yqr t hp stop q(proj1 Span)).
apply(Yep s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcA s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(Yfg _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem Ydbl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf o row tab key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
List.In row(owner_rows o) ->record_key_size row=20 ->Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YfO t tx buf.
Proof.
intros Tables Cache Member Width Slot M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaR s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&target&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as ->.
assert(It:List.In target((old++fresh)++warm))by(rewrite ListEq;apply in_elt).
destruct(proj1 Group target It)as(Ready&Away).
apply(Ydbk s t bs pl rows n bo arr tx log builder msg fence first buf hp target key value ret Tables Cache H Ready Away);try assumption.
intros q Row Qslot.
assert(Mem:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx tx_rows fresh code_row Tx Mem)as(prefix&actual&suffix&Id& ((_&Cell) &Sz&_)).
assert(Iq:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Id;apply in_elt).
assert(Eq:q=actual)by(apply(Ya7 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Iq)));pose proof(proj2 Qslot)as S;change(Yj s tx 40=Word(Yx actual))in Cell;congruence).
subst q;apply(proj2 Group target actual It Iq);intro Same.
pose proof(Ya7 s hp hp target actual Ready(proj1(proj1 Group actual Iq))Same)as ->.
change(Yau actual=52)in Sz;lia.
Qed.
End QVB.

Module QwP.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb QVB.
Lemma Yi3 {F}(s t:state 64 F)tx buf:
Yl t=Yl s ->YfO s tx buf ->YfO t tx buf.
Proof.
intros E C;exact(Yw8 s t _ _ C(f_equal(@globals 64 F)E) (f_equal(@memaddrs 64 F)E) (f_equal(@be 64 F)E) (f_equal(@memory 64 F)E)).
Qed.
Theorem Y2e {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf row name key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->
List.In row tx_rows ->record_key_size row=20 ->mapped s ->Ya s(strlit name)key ->
evaluate(YdX(record_offset row)name,s)=(None,t) ->YfO t tx buf.
Proof.
intros G C Member Width M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t(record_offset row)name tx(Yx item)key(proj1 M)TG Slot Key Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
apply(Yi3 fin t _ _ Exit).
exact(Ydbl en fin bs pl rows n bo arr tx log builder msg fence first buf transaction_fields row _ key(n2w 1)rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Yi3 s en _ _ Entry C)Member Width SlotE Me T K V Body).
Qed.
Import Qbd Qno.
Theorem Ydbm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YfO s tx buf ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YfO t tx buf.
Proof.
intros G C M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)
as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Field:Yj en bs(record_offset row)=Word(Yx item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
apply(Yi3 fin t _ _ Exit).
exact(Ydbl en fin bs pl rows n bo arr tx log builder msg fence first buf block_fields row _ key(n2w 1)rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Yi3 s en _ _ Entry C)Member eq_refl Field Me T K V Body).
Qed.
End QwP.

Module Qg6.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD QSK Qcp QaA QeP Q25 Q7w Qr2 QwP Qbd Qno.
Definition YcG {F}(s:state 64 F)bs:=
exists hp item,Yo s hp/\Yan s bs 72(Yx item) /\YaP s hp item/\Yau item=20.
Lemma Ynh {F}(s t:state 64 F)bs:Yl t=Yl s ->YcG s bs ->YcG t bs.
Proof.
intros E(hp&item&H&S&Row&Width);exists hp,item;split;[change(Yo(Yl t)hp);now rewrite E|].
split;[change(Yan(Yl t)bs 72(Yx item));now rewrite E|exact(conj(Yh3 s t _ _ E Row)Width)].
Qed.
Theorem Y7g {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R s ->YcG s bs ->w2n Yz<=w2n key ->w2n key+20<=dimword 64 ->
mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t/\YcG t bs.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size)High Fit M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yx item))
by(change(Yj(Yl en)bs 72=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YdGC en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaF item hp key(n2w 1)rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(Yh3 s en hp item Entry Row)Pe Al Limit ltac:(right;rewrite Size;auto)Me T Key V Body)
as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
split;[eapply Ycl;[exact Exit|exact Rt]|].
apply(Ynh fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold Yj in*;rewrite(Keep bs 80 _ ltac:(left;left;left;auto)).
- change(memory(Yl en)(bs+n2w 72)%w=Word(Yx item));rewrite Entry;exact Slot.
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qg6.

Module QM8.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD QSK Qcp QaA QeP Q25 Q7w Qr2 QwP.
Definition YZo {F}(s:state 64 F)tx:=
exists hp item,Yo s hp/\Yan s tx 8(Yx item) /\YaP s hp item/\Yau item=20.
Lemma Y2f {F}(s t:state 64 F)tx:Yl t=Yl s ->YZo s tx ->YZo t tx.
Proof.
intros E(hp&item&H&S&Row&Width);exists hp,item;split;[change(Yo(Yl t)hp);now rewrite E|].
split;[change(Yan(Yl t)tx 8(Yx item));now rewrite E|exact(conj(Yh3 s t _ _ E Row)Width)].
Qed.
Theorem Ydbn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R s ->YZo s tx ->w2n Yz<=w2n key ->w2n key+20<=dimword 64 ->
mapped s ->Ya s(strlit "addr")key ->evaluate(YdX 8 "addr",s)=(None,t) ->
R t/\YZo t tx.
Proof.
intros R Tables(hp&item&H&Slot&Row&Width)High Fit M Key Run.
destruct(Ydbh s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key item hp Tables(or_introl eq_refl)Slot H Row
ltac:(right;rewrite Width;auto)M Key Run)as(Rt& (stop&target&Hp&Span&Addr&Sz&Done) &Keep).
split;[exact Rt|exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Width))]]].
pose proof Tables as(h&old&fresh&warm&P&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yj in*;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QM8.

Module QeI.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panSem.
Import QaA Qbd QY QjI QM8 Qg6 QaH Qbb Qac Qb9 QbQ QaI Qaq Qas QaQ Qad Qbt QaW QeP Qcp.
Open Scope N_scope.

Definition YbW {F}(s:state 64 F)bs tx:=YZo s tx/\YcG s bs.
Lemma YdM {F}(s t:state 64 F)bs tx:Yl t=Yl s ->YbW s bs tx ->YbW t bs tx.
Proof. intros E(A&B);exact(conj(Y2f s t _ E A)(Ynh s t _ E B)). Qed.
Lemma YEj {F}(s t:state 64 F)bs tx:
YbW s bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->YbW t bs tx.
Proof.
intros(A&B)G D End Mem.
assert(Carry:forall base off,(exists hp r,Yo s hp/\Yan s base off(Yx r) /\YaP s hp r/\Yau r=20) ->
exists hp r,Yo t hp/\Yan t base off(Yx r) /\YaP t hp r/\Yau r=20).
{ intros base off(hp&r&H& (Dom&Cell) &Row&Size);exists hp,r;split;[unfold Yo;now rewrite G|].
split;[split;[now rewrite D|unfold Yj in*;now rewrite Mem]|exact(conj(YhG s t _ _ Mem D End Row)Size)]. }
exact(conj(Carry tx 8 A)(Carry bs 72 B)).
Qed.
Theorem Ydbo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YbW s bs tx ->
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
Yj t tx 8=Yj s tx 8 ->Yj t bs 72=Yj s bs 72 ->
(forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yan s base off(Yx q) ->
YaP s hp q ->Yav owns q ->forall b n a,YZ q b n ->YB b n a ->memory t a=memory s a) ->
YbW t bs tx.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (A&B)Ptr Next Grow Dom Byte TxC BsC Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Carry:forall base row rs items,
(base=bs/\record_offset row=72 \/base=tx/\record_offset row=8) ->
(forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(YaR s base)rs items ->List.In row rs ->
(exists h q,Yo s h/\Yan s base(record_offset row)(Yx q) /\YaP s h q/\Yau q=20) ->
exists h q,Yo t h/\Yan t base(record_offset row)(Yx q) /\YaP t h q/\Yau q=20).
{ intros base row rs items Which Side Bind Member(hq&q&P&S&R&Width).
unfold Yo in P;rewrite Ptr in P;injection P as<-.
destruct(Ybl s base rs items row Bind Member)as(pre&actual&post&E& ((_&Fld) &_)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite E;apply in_elt).
destruct(proj1 Group actual I)as(Ra&Away).
assert(Eq:q=actual)by(apply(Ya7 s hp hp q actual(proj1 R)Ra);pose proof(proj2 S);congruence);subst actual.
exists stop,q;split;[exact Next|split].
- destruct S as(D&C);split;[now rewrite Dom|destruct Which as[(-> &Ofs)|(-> &Ofs)];rewrite Ofs in*;congruence].
- split;[apply(Yqr t hp stop q Grow);apply(Yep s t _ _ R Dom Byte);exact(Keep base _ q Which S R Away)|exact Width]. }
split.
- apply(Carry tx(Build_record_table 8 20 24 32)tx_rows fresh);[right;auto|intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact A].
- apply(Carry bs YaF(block_rows++[YaF])old);[left;auto|intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact B].
Qed.
End QeI.

Module Q1c.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 Qb9 Qoh Qnw QSK QzW QeP Qbb QVB QjI.


Lemma Ydbp {F}(s t:state 64 F)hp stop tx buf:
YfO s tx buf ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->w2n tx+72<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YfO t tx buf.
Proof.
intros(h&item&H& (D&G) &R&Width&Lo)Ptr New Grow End Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists stop,item;split;[exact New|split].
- split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact G|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]].
- split;[|exact(conj Width Lo)];apply(Yqr t hp stop item Grow).
apply(Yep s t hp item R Dom Byte);intros b len a Seg[L E].
pose proof R as((Base&Wi&Stride&Rep) &_).
destruct(YcA s hp _ _ _ _ Rep Base Stride b len Seg)as(_&_&Roof);apply Keep;lia.
Qed.
End Q1c.

Module Q7J.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QSJ Qb8 QwC QhE Qap Qbz Qgr Qun Qad1 Q6i.
Lemma Ydbq {F}(s t dispatch:state 64 F)child msg:
YH child ->w2n msg+176<=dimword 64 ->
(forall f,f=168 \/f=176 ->Ygb dispatch(child+n2w f)%w) ->
(forall addr,Ykt dispatch msg addr ->memory t addr=memory s addr) ->
Ybg s child msg ->Ybg t child msg.
Proof.
intros(Low&End&_)Room Ord W(Ac&St);change(w2n child+280<=2965299200)in End.
assert(C:forall f,f=168 \/f=176 ->Yaa(memory t)child f=Yaa(memory s)child f).
{ intros f Fld;unfold Yaa;f_equal;apply W;right;split;[rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia|exact(Ord _ Fld)]. }
assert(M:forall f,f+8<=176 ->Yaa(memory t)msg f=Yaa(memory s)msg f).
{ intros f Off;unfold Yaa;f_equal;apply W;left;unfold YB;rewrite Yq by lia;lia. }
unfold Ybg;rewrite !C,!M by(auto||lia);auto.
Qed.
Theorem Ydbr input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv child floor a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YaU st bs tx msg fence first owns ->w2n YG<=w2n bs ->
Ya st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
YeT st floor child a b ->Ybg st child msg ->YH child ->
w2n bs<=w2n(Yx a) ->w2n bs<=w2n(Yx b) ->(forall f,f=168 \/f=176 ->Ygb dispatch(child+n2w f)%w) ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
exists hp,YeT last hp child a b/\Ybg last child msg.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query R Links Fr LA LB Order Run Time.
pose proof(Yn _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yd94 input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv D Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time)as(EndG&Changed).
pose proof G as(h0&o0&f0&w0&_&_&_&_&_&_&MsgEnd&First&_).
assert(LinksT:Ybg last child msg)by(apply(Ydbq st last dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Order Changed Links)).
destruct(Yph _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- exists floor;split;[exact(Yit st last _ _ _ _ Eq R)|exact LinksT].
- assert(MarkG:YaU en bs tx msg fence first owns)by(change(YaU(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yit st en _ _ _ _ Entry R)as Ren.
pose proof(Ynu st en _ _(f_equal(@memory _ _)Entry)Links)as Le.
pose proof(YdCx en bs pl rows n bo arr tx log builder msg fence first owns MarkG Cover)as Runtime.
destruct(YEl en bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime Ren(proj1 Le)(proj2 Le))as(hp&Ptr&Al&Hi&Reb).
pose proof(YdCv en fin bs pl rows n bo arr tx log builder msg fence first hp child a b target v Me Runtime Ptr Fr Reb(proj1 Le)(proj2 Le)Key Mark)as RowsF.
destruct(Yd5G en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
pose proof(YdCg en fin bs tx msg fence first owns child MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Fr Kept Le)as Lf.
pose proof(Ynu fin before _ _(f_equal(@memory _ _)Next)Lf)as Lw.
pose proof(Yit fin before _ _ _ _ Next RowsF)as Rw.
assert(Gw:YaU before bs tx msg fence first owns)by(change(YaU(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(YdCx before bs pl rows n bo arr tx log builder msg fence first owns Gw Cover)as Rt.
destruct(YEl before bs pl rows n bo arr tx log builder msg fence first child hp a b Rt Rw(proj1 Lw)(proj2 Lw))as(next&Hn&An&Roof&Rn).
pose proof Gw as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ EntryD AtW))as End;rewrite Read in End;cbn[snd]in End.
pose proof(YdCw input ctxt s0 k sys dispatch before done_ lower bs child next a b rv D Sys EntryD AtW U P Bs Hn Roof Floor LA LB Fr Order Rn Read ltac:(lia))as Finished.
exists next;exact(conj(Yit done_ last _ _ _ _ Exit Finished)LinksT).
Qed.
End Q7J.

Module Q8k.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QSJ Qb8 QwC QhE Qap Qbz Qgr Qun Qad1 Q6i.
Lemma Ydbs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns child floor a b row key name:
(forall base len,YS bs pl rows n bo arr tx log builder fence first base len ->owns base len) ->
mapped s ->YaU s bs tx msg fence first owns ->YH child ->YeT s floor child a b ->Ybg s child msg ->
List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 ->
(forall c,Ycy key(record_key_size row)c ->exists base len,owns base len/\YB base len c) ->
evaluate(YdX(record_offset row)name,s)=(None,t) ->
YaU t bs tx msg fence first owns/\Ybg t child msg/\exists hp,YeT t hp child a b.
Proof.
intros Cover M G Fr R Links I K Fit Query Run.
destruct(Y96 s t bs pl rows n bo arr tx log builder msg fence first owns Cover row key name M G I K Fit Query Run)as(Gt&W).
pose proof(YdCx s bs pl rows n bo arr tx log builder msg fence first owns G Cover)as Runtime.
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime R(proj1 Links)(proj2 Links))as(hp&Ptr&Al&Limit&Rh).
split;[exact Gt|split;[exact(YdCg s t bs tx msg fence first owns child G(Cover _ _(or_intror(conj eq_refl eq_refl)))Fr W Links)|]].
exists hp;exact(YdCu s t bs pl rows n bo arr tx log builder msg fence first hp child a b row key name M Runtime Ptr Fr Rh(proj1 Links)(proj2 Links)I K Run).
Qed.
End Q8k.

Module Q7K.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QaA Qa8 QcW QIl Qaq.
Definition message_external_word(msg a:word 64):=YB msg 176 a \/w2n Yz<=w2n a.
Lemma message_external_region {F}(s:state 64 F)bs tx msg fence first owns a:
YaU s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->message_external_word msg a ->YHb owns a/\w2n tx<=w2n a.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&Bf&Tf&Mf&Top&First&_)Reg[Cell|High].
- destruct Cell as(L&E);split;[left;exists fence,(w2n first-w2n fence);split;[exact Reg|split;lia]|lia].
- split;[now right|lia].
Qed.
Import QhE Qun Qgr QwC QFG Qb8 Q6i Qap Qbz Qbh.
Theorem Ydbt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret floor child account storage:
let buf:=YE bs in mapped s ->YaU s bs tx msg fence first owns ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YH child ->YeT s floor child account storage ->Ybg s child msg ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->exists top,YeT t top child account storage.
Proof.
intros buf M G Buf Lo Floor Fr Rows Links Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- exists floor;exact(child_rows_data s t floor child account storage(f_equal fst Data)Dom Byte Rows).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yd5K s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
pose proof(child_rows_data s en floor child account storage(f_equal fst Before)De Be Rows)as Re.
pose proof(Ynu s en child msg(f_equal fst Before)Links)as Le.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);
let Gentry:=fresh "Gentry" in pose proof(YdCx en bs pl rows n bo arr tx log builder msg fence first owns Ge0 Cover)as Gentry;
destruct(YdD3 entry z bs pl rows n bo arr tx log builder msg fence first child floor account storage(Ycl en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Gentry)(Yit en entry _ _ _ _ eq_refl Re)Le Fr(conj Lo Floor)(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Rz&Lz);
pose proof(Yd5J entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YdCx u bs pl rows n bo arr tx log builder msg fence first owns Gz0 Cover)as Runtime.
pose proof(Yit z u _ _ _ _ eq_refl Rz)as Ru.
destruct(YEl u bs pl rows n bo arr tx log builder msg fence first child floor account storage Runtime Ru(proj1 Lz)(proj2 Lz))as(h&H&Al&Lim&R).
pose proof(YdCu u mid bs pl rows n bo arr tx log builder msg fence first h child account storage(Build_record_table 40 52 56 8)buf "k" Mu Runtime H Fr R(proj1 Lz)(proj2 Lz)ltac:(cbn;tauto)Key Write)as Rm.
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
exists h;apply(child_rows_data mid t h child account storage Mem);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Rm].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Q7K.

Module QaiZ.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj.
Theorem Ydbu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->
mapped s ->Ya s(strlit name)key ->evaluate(YdX(record_offset row)name,s)=(None,t) ->
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Yk9 s t _ name tx(Yx item)key(proj1 M)TG Slot K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
assert(Ready:Ybe en hp item).
{ pose proof(YkD s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(YK2 en fin hp item key(n2w 1)ret Ready Ptr Limit Me T Key V Body)as High.
intros a Big;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(High a Big).
Qed.
End QaiZ.

Module Qaia.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD QSK Qcp QaA QeP Q25 Q7w Qr2.
Theorem Ydbv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R s ->YfO s tx buf ->mapped s ->Ya s(strlit "k")buf ->evaluate(YdX 40 "k",s)=(None,t) ->
R t/\YfO t tx buf.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size&Older)M Key Run.
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ydbh s t bs pl rows n bo arr tx log builder msg fence first code_row "k" buf item hp Tables Member Slot Ptr Row
ltac:(left;left;rewrite Size;lia)M Key Run)as(Rt& (stop&target&Hp&Span&Addr&Sz&Done) &Keep).
split;[exact Rt|exists stop,target].
pose proof Tables as(h&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
split;[exact Hp|split;[|rewrite Addr,Sz;exact(conj Done(conj Size Older))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yj in*;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End Qaia.

Module QXy.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qbj Q7w Qgr QaiZ QaI Qr2 Qaia.
Lemma YQ2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yam s bs pl rows n bo arr tx log builder msg fence first ->Yy t=Yy s ->
memaddrs t=memaddrs s ->be t=be s ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Data Dom Byte;pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&Rest).
pose proof(f_equal snd Data:globals t=globals s)as G.
refine(YVb s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ Dom Byte _).
- unfold Yo;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros a _;exact(f_equal(fun pair=>fst pair a)Data).
Qed.
Theorem Ydbw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R s ->YfO s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
R t/\YfO t tx buf.
Proof.
intros buf R Tables Cache Lo Floor M Buf Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Bound:w2n buf+64<=w2n Yz)by lia.
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[eapply YQ2;eassumption|exact(Yw8 s t _ _ Cache(f_equal snd Data)D B(f_equal fst Data))].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YVb s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yo;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
assert(Ce:YfO en tx buf)by(apply(Yw8 s en _ _ Cache Ge);[rewrite(proj2 Me);exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ At)|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.

lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around);
assert(Rentry:R entry)by(eapply(Ycl en entry);[reflexivity|exact Re]);
pose proof(Ydbi entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz;
assert(Centry:YfO entry tx buf)by(exact(Yw8 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl));
pose proof(Ydbj entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz end.

lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycl z u);[unfold u;reflexivity|exact Rz]).
assert(Cu:YfO u tx buf)by(exact(Yw8 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct(Ydbv u mid bs pl rows n bo arr tx log builder msg fence first buf Ru Cu Mu Key Write)as(Rmid&Cmid).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split;[exact(YQ2 mid t _ _ _ _ _ _ _ _ _ _ _ _ Rmid All D B)|exact(Yw8 mid t _ _ Cmid Gl D B Mem)].
Qed.
End QXy.

Module Qaib.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QXI QaaC QaaG QaaH QlV Ql2 QpK.
Definition Ydbx {F}(s:state 64 F)r:=
exists pos frontier live tag root,0<w2n pos/\Yrb s r pos frontier live tag[]root.
Theorem Ydby {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let cap:=YcZ a in let size:=Yau r in
Ybe s hp r ->0<w2n pos ->Yrb s r pos frontier live tag[]root ->w2n frontier=cap ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YoP tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r)key size ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(YaP t hp r/\Ydbx t r) \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order) /\Ydbx t(relocated_row r hp nodes order).
Proof.
intros a tab cap size(Base&Width&Wide&Min&Ak&An&Ao&End&Rep)Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(Yd66 s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold Ytz in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,YcZ,a;lia).
destruct(Yd2o s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qas.table_stride r)(table_lanes r)cap frontier value key ret Ready(proj1 Nx)AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)
as[Same|(ns&ord&New&ks' &ns' &ord' &stop&KCell&NCell&OCell&Aks&Ans&Aord&Hp&Stop&Top)].
- left;destruct(Yd67 t r pos frontier Same Bal Nx)as(l&g&rt&Link).
split.
+split;[exact(conj Base(conj Width(conj Wide(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
+exists pos,frontier,l,g,rt;exact(conj Pos Link).
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n Yz)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite Yq by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !Yq by(rewrite ?Yq by lia;lia);lia).
assert(Bal':Ytz cnt next[])by(unfold Ytz;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=YcZ(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(Yd67 t q cnt next New Bal' Nx')as(l&g&rt&Link).
pose proof Link as(Lt&_);destruct Lt as(_&_&_&_&_&_&_& (_&Ks) & (_&Ns) &_& (_&Os)).
change(Yj t tab 32=Word hp)in Ks;change(Yj t tab 40=Word ns)in Ns;change(Yj t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as<-;rewrite Ns in NCell;injection NCell as<-;rewrite Os in OCell;injection OCell as<-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split;[split|exists cnt,next,l,g,rt;split;[lia|exact Link]]]].
+split;[exact Base|split;[exact Width|split;[exact Wide|apply(Yd5s t q stop cnt next l g[]rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.

Theorem Ydbz {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let cap:=YcZ a in let size:=Yau r in
Ybe s hp r ->0<w2n pos ->Yrb s r pos frontier live tag[]root ->w2n frontier=cap ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YoP tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qas.table_stride r)key size ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order) /\Ydbx t(relocated_row r hp nodes order).
Proof.
intros a tab cap size Ready Pos Row Full Heap Align Limit Region Map T V K Run.
destruct(Ydby s t hp r pos frontier live tag root key value ret
Ready Pos Row Full Heap Align Limit Region Map T V K Run)as[(Same&_)|Grown].
- left;exact Same.
- right;exact Grown.
Qed.
End Qaib.

Module Qaic.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Ql2 Qbj Qte Qaib Qb2.
Definition Ydc0 {F}(s:state 64 F)(hp:word 64)r key:=
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in
YdCm tab(array_order a)(YcZ a)key hp size \/
(Ydbx s r/\YoP tab hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride r)key size).

Lemma Ydc1 {F}(t:state 64 F)stop r keys nodes order key:
let a:=table_arrays_at r in let q:=relocated_row r keys nodes order in
YoP(Yx r)keys(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride r)key(Yau r) ->
w2n keys<=w2n stop ->YaP t stop q ->Ydbx t q ->Ydc0 t stop q key.
Proof.
intros a q(Foot&End&_)Grow((Base&Width&Str&Min&Ak&An&Ao&Roof&pos&next&live&slots&Lay&Rest) &Shape)Fresh.
right;split;[exact Fresh|];split.
- intros addr Word;destruct(Foot addr Word)as(B&H);split;[lia|exact H].
- split;[change(w2n key+Yau r<=w2n stop);lia|].
exact(Ybkz t(Yx q)keys nodes order pos(Yau q)(table_stride q)(YcZ(table_arrays_at q))key Lay Foot End).
Qed.
End Qaic.

Module Qaid.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Qb2 Ql2 Qbj Qte Qaib Qaic Qnw.
Theorem Ydc2 {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YdCm tab(array_order a)(YcZ a)key hp size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order) /\Ydc0 t stop(relocated_row r hp nodes order)key.
Proof.
intros a tab size(Ready&Shape)Heap Al Lim Relative M T K V Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
destruct(YdCn s tab hp(array_keys a)(array_nodes a)(array_order a)pos0(YcZ a)key size(Qas.table_stride r)Lay0 End0 Al Relative)as(Sep&Q).
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_&Bound&_);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ left;exact(proj2(Yd65 s t hp r value ret Ready Empty M T V Run)). }
set(cap:=YcZ a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- destruct(Ydbz s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run)as[Same|(ns&ord&stop&Ptr&Align&Grown&Fresh)].
+left;exact Same.
+destruct(YoS s t hp ret M Heap Al Lim Run)as(_&h&H&_&Span).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
right;exists ns,ord,stop;split;[exact Ptr|split;[exact Align|split;[exact Grown|]]].
exact(Ydc1 t stop r hp ns ord key Q(proj1 Span)Grown Fresh).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd6b frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold Ytz in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,YcZ in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd6i s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yz)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qaid.

Module Qaie.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QZc QY7 QLe Q1F QuW Qab2 QJn QWa QaCM Qab3 QabA QabB QabI QfB QaCd Qlp Qlj QaBs QaCh QaZz QXI QaED QfL.
Theorem Ydc3 {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qlj.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag[]root ->w2n frontier+2<=cap ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
YCb s ns bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
YPa tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
Yrb t r(pos+n2w 1)%w((ni+n2w 1)%w)(Yj5 live ni frontier)(Ylb tag ni frontier d bits)[](YpI p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix)Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_&NR&OR) &_);change(w2n Yz)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite Yq by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite Yq by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold Ytz in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> &_)|(J&_)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(Ybc8 s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret(conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt&Ht).
pose proof(Yd2A s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(Ybl6 s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_&Pt&St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yq by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(YcTa t tab ns(ni+n2w 1)%w cap(table_stride r)_ Ht)|split]]].
- unfold Ytz;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.
End Qaie.

Module Qaif.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QTb QgD QaA Qbb QcN QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QZc QY7 QLe Q1F QuW Qab2 QJn QWa QaCM Qab3 QabA QabB QabI QfB QaCd Qlp Qlj QaBs QabJ QabK Qaie QfL QV3.
Definition Ydc4(r:table_instance)(slots:list(word 64))(key:word 64):=
let a:=table_arrays_at r in match slots with
| []=>YPa(Yx r)(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride r)key(Yau r)
|_::_=>YzG(Yx r)(array_order a)(YcZ a)key(Yau r)
end.
Theorem Ydc5 {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let i:=Yd6Y frontier slots in let ni:=Yd6Z frontier slots in let bits:=(n2w size*n2w 8)%w in
let stored:=fun j=>Qlj.slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag slots root ->Yd6b frontier slots cap ->
live n ->insertion_parent live tag(Yk7 s ns)root d p n ->w2n d<w2n(tag n) ->
YCb s ns bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
Ydc4 r slots key ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
Yrb t r(pos+n2w 1)%w(Yd6a frontier slots)(Yj5 live ni i)(Ylb tag ni i d bits)(tl(tl slots))(YpI p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(Ydc3 s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row(Room eq_refl)Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(Yd6X s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.
End Qaif.

Module Qaig.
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
Import Parameters.
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB Qad QgT QZ Qae QaG QaK QaZ Qay QaD Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs QdM Qlw QiG Qm4 QuW Qw4 Qej Qec QaH QoT QyD Qeg Q0E QxG Qjx Q2V QIX Q2F QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7 Q5N QaBo Q5C Qlp Q8z Qwd Qac QA6 QN0 QYL Q4g QaCd QaCM QJn QaBs Qlj Q2O QV3 QHQ QabK Qab3 QCJ Qas Qa5 QaC8 QaCF QIH QLY QaCK QaCL QQM Qoe Quy Q4J QaCf QW0 Qdz Qaif QW9 QQc QabM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ydc6 {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:
let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yx r in let size:=Yau r in let ord:=array_order a in
let cap:=YcZ a in let i:=Yd6Y frontier slots in let ni:=Yd6Z frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in
sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yrb s r pos frontier live tag slots root ->Yd6b frontier slots cap ->
Ydc4 r slots key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->
YcT s key d=Some side ->YcT s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored leaf)q) ->
lookup_path(YtN s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
exists p,Yrb t r(pos+n2w 1)%w(Yd6a frontier slots)(Yj5 live ni i)(Ylb tag ni i d bits)(tl(tl slots))(YpI p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YJ6 s ns live tag stored(n2w(size*8)))in Parts;change(YOP s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbaL s t Yjy ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydg s tab 40 ns T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YCb s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:Yrb u r pos frontier live tag slots root).
{ apply(YJi s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YCb u ns bits live tag stored n leaf d side)by(change(YCb(Yl u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(Yk7 u ns)root d p n)by(change(insertion_parent live tag(Yk7(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:YcT u key d=Some side)by(change(YcT(Yl u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->YcT u key q=YcT u(stored leaf)q)by(change(forall q,w2n q<w2n d ->YcT(Yl u)key q=YcT(Yl u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
pose proof(Ydc5 u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(YJi fin t);[exact(eq_sym(f_equal(@memory 64 F)Final))|exact(eq_sym(f_equal(@memaddrs 64 F)Final))|exact(eq_sym(f_equal(@be 64 F)Final))|exact Post].
Qed.

Theorem Ydc7 {F}(s t:state 64 F)r pos frontier live tag slots root value key leaf ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcZ a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrb s r pos frontier live tag slots root ->Yd6b frontier slots cap ->
Ydc4 r slots key ->w2n key+size<=dimword 64 ->
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->Yky size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->Yd6f t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbG s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yrb pre r pos frontier live tag slots root)by(exact(YJi s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj1(Yd6e pre fin r pos frontier live tag slots root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Post.
apply(YJi fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Yrb pre r pos frontier live tag slots root)by(exact(YJi s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Ydc6 pre fin r pos frontier live tag slots root d value key side leaf ret Low Al Pos Ru Room Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New)as(p&Post).
exists p,d;apply(YJi fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
Qed.

Theorem Ydc8 {F}(s t:state 64 F)r pos frontier live tag slots root value key ret:
let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yx r in let size:=Yau r in let order:=array_order a in
let cap:=YcZ a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in
sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yrb s r pos frontier live tag slots root ->Yd6b frontier slots cap ->
Ydc4 r slots key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Yky size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yd6f t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Yez 8)=Some str)in ReadS.
rewrite(Ydg _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbO entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Y9M entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Yez 32)=Some keyptr)in KR;rewrite(Ydg _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ymm YrC panLang.Skip)Yq1,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ymm=Some(ValWord(n2w 0))).
{ cbn[Ymm eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yoe=Some(ValWord(stored leaf))).
{ unfold Yoe,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
apply(Yd6h last);[reflexivity|].
apply(Ydc7 st0 last r pos frontier live tag slots root value key leaf ret).
- exact Low.
- exact Al.
- exact Pos.
- apply(YJi s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
- exact Room.
- exact Above.
- exact SR.
- exact(YQ _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YtN(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qaig.

Module Qaih.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG Qfi QSI QsT QSf Qa5.
Import alignment.
Import Qas QTf QaI QlP Qfi QJn QTb QgD QaA Qbb QQc QIX QKe QkV QTq QTi QTc QsT QSV QyE QB7 Qkk QHQ Qjx QVG QVH QCJ QTE QV2 QcN QeT QWm QWb Qcp QoX QDq QfB QpK QW9 QV3 QW0 QfL Qb2 Ql2 Qbj Qte Qaib Qaig Qaif.
Theorem Ydc9 {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in
Ybe s hp r ->Ydbx s r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YoP tab hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride r)key size ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
(YaP t hp r/\Ydbx t r) \/exists nodes order stop,Yo t stop/\aligned 3 stop/\
YaP t stop(relocated_row r hp nodes order) /\Ydbx t(relocated_row r hp nodes order).
Proof.
intros a tab size Ready(pos&frontier&live&tag&root&Pos&Row)Heap Al Lim Q M T K V Run.
set(cap:=YcZ a).
destruct(classical_dec(w2n frontier=cap))as[Full|Spare].
- exact(Ydby s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd6b frontier[]cap).
{ intros _;unfold Ytz in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal;unfold cap,YcZ in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct Q as(_&KeyBound&SeparatedRanges).
destruct(Ydc8 s t r pos frontier live tag[]root value key ret Base An Pos Row Room SeparatedRanges ltac:(pose proof(w2n_lt hp);lia)M T V K Width Run)as[Old|(p&d&New)].
+split.
*split;[exact(conj Base(conj Width(conj Step(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
*do 5 eexists;exact(conj Pos Old).
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yz)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yq;[lia|change(dimword 64)with 18446744073709551616;lia]).
split.
*split;[exact(conj Base(conj Width(conj Step(Yd5s t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
*do 5 eexists;exact(conj P New).
Qed.

Theorem YdcA {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yx r in let size:=Yau r in
Ybe s hp r ->Ydbx s r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YoP tab hp(array_keys a)(array_nodes a)(array_order a)(YcZ a)(table_stride r)key size ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order).
Proof.
intros a tab size Ready Fresh Ptr Align Limit Region Map T K V Run.
destruct(Ydc9 s t hp r key value ret
Ready Fresh Ptr Align Limit Region Map T K V Run)as[(Same&_)|(nodes&order&stop&Next&Aligned&Grown&_)].
- left;exact Same.
- right;exists nodes,order,stop;exact(conj Next(conj Aligned Grown)).
Qed.
End Qaih.

Module Qaii.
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
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw Qae QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qbd QcF Qbt QaI Qadb Qb9 QUT Qfi QaW Qbb Qa5 QpK Qadc QjI QHk QzW Qacx Qte Qacy Qnw QfB QfL QuD Qoh Qaid Qaih Qaic.
Theorem YdcB {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret(post:word 64->table_instance->Prop):
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
( (YaP t hp r/\forall stop,w2n hp<=w2n stop ->post stop r) \/exists ns ord stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop/\ w2n hp<=w2n stop<=w2n Yz/\
post stop target/\Yx target=Yx r/\Yau target=Yau r/\YaP t stop target/\
Yam t bs pl rows n bo arr tx log builder msg fence first/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Cases M T K V Run.
pose proof(proj1 R)as Ready.
pose proof(Ykj s t hp r key value ret Ready H Limit M T K V Run)as Keep.
destruct(YoS s t hp ret M H Al Limit Run)as(Keys&stop&Ptr&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct Cases as[(Same&SamePost)|(ns&ord&stop2&Hp2&_&Grown&Post)].
- pose proof(Yqr t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[exact(SamePost stop(proj1 Span))|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]]].
exact(YdFo s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop Tables Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
- unfold Yo in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[exact Post|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]]].
exact(YdFt s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord Tables Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
Qed.

Theorem YdcC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret(post:word 64->table_instance->Prop):
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
(forall stop,w2n hp<=w2n stop ->post stop r) ->
(YaP t hp r \/exists ns ord stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop/\ w2n hp<=w2n stop<=w2n Yz/\
post stop target/\Yx target=Yx r/\Yau target=Yau r/\YaP t stop target/\
Yam t bs pl rows n bo arr tx log builder msg fence first/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field Ready Ptr Align Limit Keep Cases Map T K V Run.
apply(YdcB s t bs pl rows n bo arr tx log builder msg fence first
o row r hp key value ret post Tables Member Field Ready Ptr Align Limit);try assumption.
destruct Cases as[Same|Grown].
- left;exact(conj Same Keep).
- right;exact Grown.
Qed.
End Qaii.

Module Qaij.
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
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw Qae QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qbd QcF Qbt QaI Qadb Qb9 QUT Qfi QaW Qbb Qa5 QpK Qadc QjI QHk QzW Qacx Qte Qacy Qnw QfB QfL QuD Qaib Qaid Qaic Qaih Qaii Qcp.
Definition Y69 hp r key:=let a:=table_arrays_at r in YdCm(Yx r)(array_order a)(YcZ a)key hp(Yau r).
Definition YdcD {F}(first:bool)(s:state 64 F)hp r key:=
if first then Y69 hp r key else Ydc0 s hp r key.
Definition YdcE {F}(first:bool)(t:state 64 F)stop target key:=
if first then Ydc0 t stop target key else True.
Theorem YdcF {F}(first:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence firstmsg o row r hp key value ret:
let owns:=YS bs pl rows n bo arr tx log builder fence firstmsg in
Yam s bs pl rows n bo arr tx log builder msg fence firstmsg ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->
YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
YdcD first s hp r key ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop target,Yo t stop/\ w2n hp<=w2n stop<=w2n Yz/\
YdcE first t stop target key/\Yx target=Yx r/\Yau target=Yau r/\YaP t stop target/\
Yam t bs pl rows n bo arr tx log builder msg fence firstmsg/\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Rel M T K V Run.
apply(YdcC s t bs pl rows n bo arr tx log builder msg fence firstmsg o row r hp key value ret(fun stop target=>YdcE first t stop target key)Tables Member Field R H Al Limit);try assumption.
- intros stop Grow;destruct first;[left;destruct Rel as[Small|(After&Align&Top)];[now left|right;repeat split;try assumption;lia]|exact Logic.I].
- destruct first.
+exact(Ydc2 s t hp r key(Word value)ret R H Al Limit Rel M T K V Run).
+assert(Cases:YaP t hp r \/exists ns ord stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp ns ord)).
{ destruct Rel as[Pos|(Fresh&Q)].
- exact(YdCo s t hp r key(Word value)ret R H Al Limit Pos M T K V Run).
- exact(YdcA s t hp r key(Word value)ret(proj1 R)Fresh H Al Limit Q M T K V Run). }
destruct Cases as[Same|(ns&ord&stop&Hp&Ast&Done)];[now left|right;exists ns,ord,stop;exact(conj Hp(conj Ast(conj Done Logic.I)))].
Qed.
End Qaij.

Module Qaik.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb QaA Qbd QY QT QU QZ QaH QQ Qaw Qgr Qac QaI QN Qaq Qas QaQ Qad Qbt QaW Qcp Qae.

Open Scope N_scope.

Import QjI Qb9 Qoh Qaij Qbj Qnw QeP.

Import Qg6.

Lemma YdcG {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YcG s bs ->
Yo s hp ->Ybe s hp r ->
Yav owns r ->(forall q,YaP s hp q ->Yan s bs 72(Yx q) ->Yav(YZ q)r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcG t bs.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds)
(h0&q&P0&Slot&Row&Size)Ptr Ready Outside Peers M T K V Run.
unfold Yo in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Ykj s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YoS s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*].
assert(O:owns bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(L&N&End).
rewrite(W bs 80 _ L N End(proj1(Yfg _ _)Outside bs 80 O));[exact Cell|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact Size];apply(Yqr t hp stop q(proj1 Span)).
apply(Yep s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcA s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(Yfg _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem YdcH {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row tab key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YcG s bs ->
List.In row tx_rows ->Yj s tx(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcG t bs.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&r&post&Ef& ((_&Cell) &_));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
apply(YdcG s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya7 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yj s bs 72=Word(Yx actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx(old++pre))(map Yx(post++warm))(Yx r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
End Qaik.

Module QWF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb QaA Qbd QY QT QU QZ QaH QQ Qaw Qgr Qac QaI QN Qaq Qas QaQ Qad Qbt QaW Qcp Qae.

Open Scope N_scope.

Import Qg6 Qaik.

Theorem Y6q {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YcG s bs ->
List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->
evaluate(YdX(record_offset row)name,s)=(None,t) ->YcG t bs.
Proof.
intros G C Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t(record_offset row)name tx(Yx item)key(proj1 M)TG Slot Key Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
apply(Ynh fin t _ Exit).
exact(YdcH en fin bs pl rows n bo arr tx log builder msg fence first row _ key(n2w 1)rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Ynh s en _ Entry C)Member SlotE Me T K V Body).
Qed.
End QWF.

Module QOs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb QaA Qbd QY QT QU QZ QaH QQ Qaw Qgr Qac QaI QN Qaq Qas QaQ Qad Qbt QaW Qcp Qae.

Open Scope N_scope.

Import QjI Qb9 Qoh Qaij Qbj Qnw QeP.

Definition YXn {F}(s:state 64 F)bs addr:=
exists hp item,Yo s hp/\Yan s bs 72(Yx item) /\YaP s hp item/\Yau item=20/\Y69 hp item addr.
Lemma YDD {F}(s t:state 64 F)bs addr:Yl t=Yl s ->YXn s bs addr ->YXn t bs addr.
Proof.
intros E(hp&item&H&S&Row&Size&Key);exists hp,item;split;[change(Yo(Yl t)hp);now rewrite E|].
split;[change(Yan(Yl t)bs 72(Yx item));now rewrite E|exact(conj(Yh3 s t _ _ E Row)(conj Size Key))].
Qed.
Lemma YdcI hp stop r key:w2n hp<=w2n stop ->Y69 hp r key ->Y69 stop r key.
Proof. intros G[Below|(Above&A&End)];[now left|right;repeat split;try assumption;lia]. Qed.
Lemma YdcJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YXn s bs addr ->
Yo s hp ->Ybe s hp r ->
Yav owns r ->(forall q,YaP s hp q ->Yan s bs 72(Yx q) ->Yav(YZ q)r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YXn t bs addr.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds)
(h0&q&P0&Slot&Row&Size&Pos)Ptr Ready Outside Peers M T K V Run.
unfold Yo in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Ykj s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YoS s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*].
assert(O:owns bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(L&N&End).
rewrite(W bs 80 _ L N End(proj1(Yfg _ _)Outside bs 80 O));[exact Cell|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(conj Size(YdcI hp stop q addr(proj1 Span)Pos))];apply(Yqr t hp stop q(proj1 Span)).
apply(Yep s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcA s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(Yfg _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem YdcK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr row tab key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YXn s bs addr ->
List.In row tx_rows ->Yj s tx(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YXn t bs addr.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&r&post&Ef& ((_&Cell) &_));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
apply(YdcJ s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya7 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yj s bs 72=Word(Yx actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx(old++pre))(map Yx(post++warm))(Yx r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
End QOs.

Module QUm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb QaA Qbd QY QT QU QZ QaH QQ Qaw Qgr Qac QaI QN Qaq Qas QaQ Qad Qbt QaW Qcp Qae.

Open Scope N_scope.

Import Qno QOs QgD Qaij QSK.

Theorem YdcL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R s ->YXn s bs key ->
mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size&Pos)M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yx item))
by(change(Yj(Yl en)bs 72=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YdGD en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaF item hp key(n2w 1)rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(Yh3 s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)
as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
eapply Ycl;[exact Exit|exact Rt].
Qed.
Theorem YdcM {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YXn s bs key ->
List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->
evaluate(YdX(record_offset row)name,s)=(None,t) ->YXn t bs key.
Proof.
intros G C Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t(record_offset row)name tx(Yx item)key(proj1 M)TG Slot Key Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
apply(YDD fin t _ _ Exit).
exact(YdcK en fin bs pl rows n bo arr tx log builder msg fence first key row _ key(n2w 1)rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YDD s en _ _ Entry C)Member SlotE Me T K V Body).
Qed.
End QUm.

Module Qail.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD QSK Qcp QaA Qaij Qaic Qaib QCJ.
Lemma YdcN {F}(s t:state 64 F)hp r key:Yl t=Yl s ->Ydc0 s hp r key ->Ydc0 t hp r key.
Proof.
intros E[Rel|((pos&frontier&live&tag&root&Pos&Row) &Q)];[now left|right;split;[|exact Q]].
exists pos,frontier,live,tag,root;split;[exact Pos|exact(YJi s t _ _ _ _ _ _ _(f_equal(@memory 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)Row)].
Qed.
Theorem YdcO {F}(initial:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key item hp:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
let owns:=YS bs pl rows n bo arr tx log builder fence first in
R s ->List.In row tx_rows ->Yan s tx(record_offset row)(Yx item) ->
Yo s hp ->YaP s hp item ->
YdcD initial s hp item key ->
mapped s ->Ya s(strlit name)key ->evaluate(YdX(record_offset row)name,s)=(None,t) ->
R t/\ (exists stop target,Yo t stop/\w2n hp<=w2n stop<=w2n Yz/\YdcE initial t stop target key/\Yx target=Yx item/\Yau target=Yau item/\YaP t stop target) /\
forall base bytes addr,owns base bytes ->YB base bytes addr ->memory t addr=memory s addr.
Proof.
intros R owns Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(Yk9 s t _ name tx(Yx item)key(proj1 M)TG Slot K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Pos:YdcD initial en hp item key)by(destruct initial;[exact Rel|exact(YdcN s en _ _ _ Entry Rel)]).
destruct(YdcF initial en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(Yh3 s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)
as(stop&target&Hp&Span&Post&Addr&Size&Done&Tables' &Keep).
split;[eapply Ycl;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yo(Yl t)stop);rewrite Exit;exact Hp|split;[exact Span|split;[destruct initial;[exact(YdcN fin t _ _ _ Exit Post)|exact Logic.I]|exact(conj Addr(conj Size(Yh3 fin t stop target Exit Done)))]]]|].
intros base bytes addr O C;change(memory(Yl t)addr=memory(Yl s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
End Qail.

Module QO4.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD QSK Qcp QaA QeP Q25 Q7w Qr2 QwP QM8 Qail Qaij.
Definition Y9z {F}(first:bool)(s:state 64 F)tx key:=
exists hp item,Yo s hp/\Yan s tx 8(Yx item) /\YaP s hp item/\Yau item=20/\YdcD first s hp item key.
Lemma YJY {F}first(s t:state 64 F)tx key:Yl t=Yl s ->Y9z first s tx key ->Y9z first t tx key.
Proof.
intros E(hp&item&H&S&R&Size&Pos);exists hp,item;split;[change(Yo(Yl t)hp);now rewrite E|].
split;[change(Yan(Yl t)tx 8(Yx item));now rewrite E|].
split;[exact(Yh3 s t _ _ E R)|split;[exact Size|destruct first;[exact Pos|exact(YdcN s t _ _ _ E Pos)]]].
Qed.
Theorem YdcP {F}(initial:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R s ->Y9z initial s tx key ->
mapped s ->Ya s(strlit "addr")key ->evaluate(YdX 8 "addr",s)=(None,t) ->
R t/\(if initial then Y9z false t tx key else YZo t tx).
Proof.
intros R Tables(hp&item&H&Slot&Row&Width&Pos)M Key Run.
destruct(YdcO initial s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key item hp Tables(or_introl eq_refl)Slot H Row
Pos M Key Run)as(Rt& (stop&target&Hp&Span&Post&Addr&Sz&Done) &Keep).
split;[exact Rt|].
assert(SlotT:Yan t tx 8(Yx target)).
{
pose proof Tables as(h&old&fresh&warm&P&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yj in*;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
}
destruct initial;exists stop,target;[exact(conj Hp(conj SlotT(conj Done(conj(eq_trans Sz Width)Post))))|exact(conj Hp(conj SlotT(conj Done(eq_trans Sz Width))))].
Qed.
End QO4.

Module QMI.
Import Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaA Qbd QcF Qbs Qbj QaI Qaq Qas QaQ Qad Qbt QaW Qae.

Open Scope N_scope.

Lemma Y1U {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yam s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YkD s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1 Gr r I)as((Base&Width&Wide&Rep) &Sep).
destruct(YcA s hp _ _ _ _ Rep Base Wide b len Seg)as(FloorB&Size&Limit).
assert(P:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybq;right;right;right;right;right;auto. }
specialize(Sep _ _ b len P Seg);unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia.
Qed.
End QMI.

Module QTr.
Import Base.
Import words.
Import panSem.
Import QaA QY Qbb QaI QaQ Qas Qad Qbt QaW Qae.

Open Scope N_scope.

Theorem YyS {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->
exists hp row,Yo s hp/\w2n hp<=w2n Yz/\Yx row=tab/\
YaR s tx spec row/\Ybe s hp row/\
Yav(YS bs pl rows n bo arr tx log builder fence first)row.
Proof.
intros Layout Member Field.
pose proof Layout as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&_&_&Tx&_&Group&_).
destruct(Ybl s tx tx_rows fresh spec Tx Member)
as(pre&row&post&Rows&Binding).
pose proof Binding as((_&Actual) &_&_).
rewrite Field in Actual;injection Actual as Address.
assert(Found:List.In row((old++fresh)++warm))
by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
exists hp,row;split;[exact Ptr|split;[exact Hi|split;[now symmetry|]]].
exact(conj Binding(proj1 Group row Found)).
Qed.
End QTr.

Module QlF.
Import Base.
Import panSem.
Import QY Qag Qas QaQ Qcp Qad.

Definition YfW {F}(s:state 64 F)tx spec:=
exists hp row,Yo s hp/\
Yj s tx(record_offset spec)=Word(Yx row) /\YaP s hp row.

Lemma YA6 {F}(s t:state 64 F)tx spec:
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
YfW s tx spec ->YfW t tx spec.
Proof.
intros Data Domain Endian(hp&row&Hp&Field&Linked).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Glob.
exists hp,row;split;[unfold Yo;now rewrite Glob|].
split;[unfold Yj in*;now rewrite Mem|exact(YhG s t hp row Mem Domain Endian Linked)].
Qed.
End QlF.

Module QQq.
Import Base.
Import words.
Import panSem.
Import QaA QY QjI QZ QaH Qb9 Qbj QaI QTr Qaq Qas QaQ Qad QlF QaW QeP Qcp.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem YTo {F}(s t:state 64 F)
bs pl rows n bo arr tx log builder msg fence first hp stop base bytes:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
YS bs pl rows n bo arr tx log builder fence first base bytes ->
w2n base+bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n base \/w2n base+bytes<=w2n a) ->
memory t a=memory s a) ->
(forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\
(forall spec,List.In spec tx_rows ->YfW s tx spec ->YfW t tx spec).
Proof.
intros Tables Ptr Stop Span Owned Before Domain Byte Keep.
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&_&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply Keep;[|right];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact RecordCell|].
intros spec Member(cap&row&H&Slot&Linked).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YyS s bs pl rows n bo arr tx log builder msg fence first
spec(Yx row)Tables Member Slot)as(h&actual&Hp&_&Address&_&Actual&Apart).
assert(Eq:actual=row)by(exact(Ya7 s h hp actual row Actual(proj1 Linked)Address)).
subst actual.
exists stop,row;split;[exact Stop|split;[rewrite RecordCell by(exact(transaction_field_fits spec Member));exact Slot|]].
apply(Yqr t hp stop row Span).
apply(Yep s t hp row Linked Domain Byte).
intros b len a Seg Cell.
destruct(proj1 Linked)as(Low&Width&Wide&Contents).
destruct(YcA s hp _ _ _ _ Contents Low Wide b len Seg)as(_&_&Top).
specialize(Apart base bytes b len Owned Seg).
unfold YU in Apart;unfold YB in Cell;apply Keep;lia.
Qed.
End QQq.

Module Qee.
Import Base.
Import words.
Import panSem.
Import QY Qas Qaz QaQ QaW.

Open Scope N_scope.

Definition YbY {F}(s:state 64 F)tx:Prop:=
forall spec tab,List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->
w2n tx+72<=w2n tab.

Lemma YhD {F}(s t:state 64 F)tx:
YbY s tx ->
(forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)) ->
YbY t tx.
Proof.
intros Ordered Frame spec tab Member Field.
apply(Ordered spec tab Member);now rewrite<-(Frame spec Member).
Qed.

Lemma YdcQ {F}(s:state 64 F)bs tx spec selected:
YbY s tx ->List.In spec tx_rows ->w2n(YE bs)+64<=w2n tx ->
Yj s tx(record_offset spec)=Word(Yx selected) ->Yau selected<=52 ->
w2n(YE bs)+Yau selected+7<=w2n(Yx selected).
Proof.
intros Floor Member Before Field Width.
pose proof(Floor spec _ Member Field);lia.
Qed.
End Qee.

Module Qu4.
Import Base.
Import words.
Import panSem.
Import QaA QY QZ QaH QQq QeI Qbj QaI Qaq Qas QaQ Qad Qbp Qee QlF QaW Qcp.

Open Scope N_scope.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem Yr0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in
R s ->YbW s bs tx ->YbY s tx ->
(forall spec,List.In spec tx_rows ->YfW s tx spec) ->
table_heap_frame s t hp stop ->
R t/\YbW t bs tx/\YbY t tx/\
(forall spec,List.In spec tx_rows ->YfW t tx spec).
Proof.
intros R Layout Indexes Floor Links Frame.
split;[exact(YH0 s t bs pl rows n bo arr tx log builder msg fence first hp stop Layout Frame)|].
destruct Frame as[Ptr Next Align Span Block Tx Domain Byte Keep].
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
split.
- refine(Ydbo s t bs pl rows n bo arr tx log builder msg fence first hp stop Layout Indexes
Ptr Next(proj1 Span)Domain Byte _ _ _).
+unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros base off q _ _ Q _ b len a Seg[Lo End].
destruct(proj1 Q)as(Min&Width&Wide&Contents).
destruct(YcA s hp _ _ _ _ Contents Min Wide b len Seg)as(_&_&Top).
apply Keep;lia.
- assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
destruct(YTo s t bs pl rows n bo arr tx log builder msg fence first
hp stop bs 80 Layout Ptr Next(proj1 Span)Own BsTx Domain Byte(fun a Lo _=>Keep a Lo))as(Cells&Rows).
split.
+apply(YhD s t tx Floor);intros spec Member;exact(Cells _(transaction_field_fits spec Member)).
+intros spec Member;exact(Rows spec Member(Links spec Member)).
Qed.
End Qu4.

Module Q4y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem.
Import Ast.
Import Qbg QT QU Qax Qdv QdG Qag Qaf Qao QacM QJ Qbw QN Qam.

Local Definition move_site(p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.

Local Definition YdcR:=
Eval vm_compute in call_closure 5000[](Qdv.callees prologue).
Local Definition YdcS f:=existsb(fun k=>bool_decide(f=k))YdcR.

Local Example prologue_before_move_checked:
forallb(YaG move_site YdcS)(functions guestAst)=true/\
reached_prefix_check move_site YdcS
(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi.

Theorem YdcT {F}(en caller:state 64 F)site args:
code en=Yi ->reached prologue en site caller ->
YN site(strlit "move_ether")args ->Yy caller=Yy en.
Proof.
intros Code Visit Called.
assert(Mark:move_site site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[->_];reflexivity. }
destruct prologue_before_move_checked as(Closed&Prefix).
refine(reached_prefix_sound move_site YdcS
(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)prologue en
(fun s=>Yy s=Yy en)
(fun s t Same Prior=>eq_trans Same Prior)_ _ Closed prologue Prefix
en site caller Code(reached_root _ _)eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
rewrite(Ydk _(@YbQ F 3)p Pure u t outcome
(YP _ _ Code _ _ At)Run);exact Prior.
- intros p f args0 Pure Called0 u body ls rt outcome t At Prior(vs&Args&Lookup&Tick)Run Flow.
pose proof(YP _ _ Code _ _ At)as Cu;rewrite Cu in Lookup.
change(Yy t=Yy en).
rewrite(YbQ 3 f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
exact Prior.
Qed.

Definition transfer_arguments:list(exp 64):=
[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));
Var Local(strlit "v")].

Local Definition YdcU(xs:list(exp 64)):bool:=
match xs with
| [panLang.Load One(Op asm.Add[Var Local s;Const so]);
panLang.Load One(Op asm.Add[Var Local t;Const to]);Var Local v] =>
bool_decide(s=strlit "msg")&&bool_decide(so=n2w 16)&&
bool_decide(t=strlit "msg")&&bool_decide(to=n2w 32)&&bool_decide(v=strlit "v")
|_=>false end.

Local Definition YdcV(p:prog 64):bool:=
match p with Call _ f xs|DecCall _ _ f xs _=>
bool_decide(f=strlit "move_ether")&&negb(YdcU xs)
|_=>false end.

Local Example move_operands_checked:
forallb(YaG YdcV YdcS)(functions guestAst)=true/\
excludes_site YdcV YdcS prologue=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YdcW {F}(en s:state 64 F)site args:
code en=Yi ->reached prologue en site s ->YN site(strlit "move_ether")args ->
args=transfer_arguments.
Proof.
intros Code Visit Called.
pose proof(YaT _ _(proj1 move_operands_checked)_ _ _ _ Code
(proj2 move_operands_checked)Visit)as Valid.
assert(Operands:YdcU args=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];
cbn[YdcV]in Valid;
rewrite(proj2(bool_decide_spec(strlit "move_ether"=strlit "move_ether"))eq_refl)in Valid;
now apply Bool.negb_false_iff in Valid. }
unfold YdcU in Operands.
repeat match type of Operands with
|context[match ?x with _=>_ end] =>
first[is_var x;destruct x;try discriminate Operands|fail 1]
end;try discriminate Operands.
cbn[YdcU]in Operands;repeat rewrite Bool.andb_true_iff in Operands.
destruct Operands as((((A&B)&C)&D)&E).
apply bool_decide_spec in A,B,C,D,E;subst;reflexivity.
Qed.

Import Qak Qbl Qck QbH QaAA.

Local Definition YdcX:=
match prologue with Seq _(Dec _ _ _ p)=>p|_=>panLang.Skip end.

Local Example prologue_message_shape:
prologue=Seq panLang.Skip(Dec(strlit "msg")One(Yba(strlit "ev")112)YdcX).
Proof. reflexivity. Qed.

Local Definition YdcY(p:prog 64):bool:=
match p with Call _ f xs|DecCall _ _ f xs _=>
bool_decide(f=strlit "move_ether")&&YdcU xs
|_=>false end.

Local Definition YdcZ(p:prog 64):bool:=
match p with Seq a b=>YdcY a&&negb(YdcY b)|_=>false end.

Local Example prologue_move_parent_checked:
forallb(YqF YdcY(fun _=>false))(functions guestAst)=true/\
forallb(YaG(YhU YdcY YdcZ)(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU YdcY YdcZ)(fun _=>true)YdcX=true/\
YdcY YdcX=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example prologue_move_msg_checked:
forallb(YaG YdcZ YdcS)(functions guestAst)=true/\
scoped_slot(strlit "msg")YdcZ YdcS YdcX=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma Ydca {F}(en s:state 64 F)site:
code en=Yi ->reached YdcX en site s ->YdcY site=true ->
exists p,reached YdcX en p s/\YdcZ p=true.
Proof.
intros Code Visit Mark.
destruct prologue_move_parent_checked as(Decl&Parents&Root&Off).
destruct(Yf8 YdcY YdcZ(fun _=>false)Decl Parents
YdcX en s site Code Root Off Visit Mark)
as(p&u&Path&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[YdcZ]in Good;apply andb_true_iff in Good as(Left&Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold YdcZ;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.

Theorem Ydcb {F}(en caller:state 64 F)site args msg:
code en=Yi ->reached prologue en site caller ->
YN site(strlit "move_ether")args ->
eval en(Yba(strlit "ev")112)=Some(ValWord msg) ->
Ya caller(strlit "msg")msg.
Proof.
intros Code Visit Called Value.
pose proof(YdcW en caller site args Code Visit Called)as ->.
assert(Mark:move_site site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[->_];reflexivity. }
assert(Exact:YdcY site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];reflexivity. }
destruct prologue_before_move_checked as(Closed&_).
rewrite prologue_message_shape in Visit.
destruct(Ya2 _ _ _ _ Visit)as[(<- &_)|(q&middle&Edge&Within)];[discriminate Mark|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &First)].
{ pose proof(YaT move_site YdcS Closed panLang.Skip en site caller Code eq_refl Within)as NotMove.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya2 _ _ _ _ Within)as[(<- &_)|(p&entry&Bind&After)];[discriminate Mark|].
inversion Bind;subst.
match goal with Eq:eval en(Yba _ _)=Some _|- _=>rewrite Value in Eq;injection Eq as<- end.
assert(Entry:code(set_var(strlit "msg")(ValWord msg)en)=Yi)by exact Code.
destruct(Ydca _ caller site Entry After Exact)as(p0&AtParent&Parent).
unfold Ya.
rewrite(YbQg(strlit "msg")YdcZ YdcS
(proj1 prologue_move_msg_checked)YdcX(proj2 prologue_move_msg_checked)
_ caller p0 Entry AtParent Parent).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Q4y.

Module Qaim.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU Qac QJ Qaa QN.

Open Scope N_scope.

Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation get_body:= (Yh guestFn_get_account).
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).

Local Example read_declarations:
FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(get_body,One)) /\
FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;split;reflexivity. Qed.









Local Opaque Yi.
End Qaim.

Module QGU.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QT QU Qbh QQ Qab QdG Q4y Qgr Qag Qao QJ Qbj QaI QN Qad Qaim Qae.

Open Scope N_scope.

Theorem YzE {F}(en enter:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yy enter=Yy en ->memaddrs enter=memaddrs en ->be enter=be en ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
Yam enter bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Data Domain Byte Tables.
assert(G:globals enter=globals en)by exact(f_equal snd Data).
assert(Mem:memory enter=memory en)by exact(f_equal fst Data).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Hi&_).
refine(YVb en enter bs pl rows n bo arr tx log builder msg fence first hp hp
Tables Ptr _ Al(conj(N.le_refl _)Hi)_ _ Domain Byte _).
- unfold Yo;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros a _;now rewrite Mem.
Qed.
End QGU.

Module Qain.
Import Base.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qax Qbh QQ Qab Qag Qaf Qao QacM QJ Qbw Qaa QN.

Section FramedPrefix.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).

Hypothesis transfer:
forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis mapped_start:mapped start.

Theorem Ydcc mark allow leaf callee p s target t:
(forall q,leaf q=true ->YdW root start P q) ->
(forall q f args,callee f=true ->YN q f args ->YcE root start P q f args) ->
forallb(YaG mark allow)(functions guestAst)=true ->
reached_prefix_check mark allow leaf callee p=true ->
reached root start p s ->P s ->reached p s target t ->mark target=true ->P t.
Proof.
intros Leaves Calls Closed Prefix Path Before Within Mark.
set(Lift:=fun y:state 64 F=>exists x,P x/\memaddrs x=memaddrs start/\
be x=be start/\Yy y=Yy x).
assert(Same:forall u v,Yy v=Yy u ->Lift u ->Lift v).
{ intros u v Data(x&Px&Mem&Byte&Eq);exists x;exact(conj Px(conj Mem(conj Byte(eq_trans Data Eq)))). }
assert(AtMapped:forall q u,reached root start q u ->memaddrs u=memaddrs start).
{ intros q u At;rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity. }
assert(Supply:forall q u,reached root start q u ->Lift u ->P u).
{ intros q u At(x&Px&Mem&Byte&Data).
exact(transfer x u Data(eq_trans(AtMapped q u At)(eq_sym Mem))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Px). }
assert(Ready:forall q u,reached root start q u ->P u ->Lift u).
{ intros q u At Pu;exists u.
exact(conj Pu(conj(AtMapped q u At)(conj(reached_byte_order _ _ _ _ At)eq_refl))). }
assert(Returned:forall q(entry v:state 64 F)r,mapped entry ->be entry=be start ->
P v ->evaluate(q,entry)=(r,v) ->Lift v).
{ intros q entry v r Me B Pv Run.
pose proof(YQ _ _ _ _ Run Me)as Mv.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
exists v;split;[exact Pv|split;[rewrite(proj2 Mv),(proj2 mapped_start);reflexivity|]].
exact(conj(eq_trans Byte B)eq_refl). }
apply(Supply target t(Yn _ _ _ _ _ _ Path Within)).
refine(reached_prefix_sound mark allow leaf callee root start Lift Same _ _ Closed p Prefix
s target t(YP _ _(proj1 mapped_start)_ _ Path)Path(Ready p s Path Before)Within Mark).
- intros q Ok u r v At Earlier Run End.
assert(Pv:P v)by exact(Leaves q Ok u r v At(Supply q u At Earlier)Run End).
pose proof(path_mapped _ _ _ _ mapped_start At)as Mu.
exact(Returned q u v r Mu(reached_byte_order _ _ _ _ At)Pv Run).
- intros q f args Ok Here u body ls rt r v At Earlier Entry Run End.
assert(Pv:P v)by exact(Calls q f args Ok Here u body ls rt r v At(Supply q u At Earlier)Entry Run End).
pose proof(path_mapped _ _ _ _ mapped_start At)as Mu.
exact(Returned body(set_locals ls(dec_clock u))v r Mu(reached_byte_order _ _ _ _ At)Pv Run).
Qed.
End FramedPrefix.
End Qain.

Module Q45.
Import Base Classical.
Import words.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qbg QT Qax Qain QQ Qdv QGU Qag Qaf Qao QacM QJ Qbw QaI QN.

Open Scope N_scope.

Local Abbreviation move_body:= (Yh guestFn_move_ether).

Definition Ydcd(p:prog 64):bool:=
match p with DecCall k One f[Var Local addr]_=>
bool_decide(k=strlit "r")&&bool_decide(f=strlit "get_account")&&bool_decide(addr=strlit "recipient")
|_=>false end.

Definition Ydce(p:prog 64):bool:=
match p with Call(Some(None,None))f[Var Local addr;Var Local account]=>
bool_decide(f=strlit "modify_state_commit")&&bool_decide(addr=strlit "sender")&&bool_decide(account=strlit "s")
|_=>false end.

Definition Ydcf(p:prog 64):bool:=Ydce p||Ydcd p.

Definition Ydcg(p:prog 64):bool:=
match p with Store(Op asm.Add[Var Local k;Const off])(Var Local v)=>
bool_decide(k=strlit "s")&&bool_decide(off=n2w 8)&&bool_decide(v=strlit "nb")
|_=>false end.

Definition transfer_writer f:=
bool_decide(f=strlit "get_account")||bool_decide(f=strlit "acct_copy")||
bool_decide(f=strlit "modify_state_commit").

Local Definition Ydch:=
Eval vm_compute in call_closure 5000[](Qdv.callees move_body).
Local Definition Ydci f:=existsb(fun k=>bool_decide(k=f))Ydch.
Local Definition Ydcj:=arithmetic_reader 10.
Local Definition Ydck p:=arithmetic_read_only Ydcj p||Ydcg p.
Local Definition Ydcl f:=Ydcj f||transfer_writer f.

Local Example recipient_prefix_checked:
forallb(YaG Ydcf Ydci)(functions guestAst)=true/\
reached_prefix_check Ydcf Ydci Ydck Ydcl move_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque arithmetic_reader arithmetic_read_only Yi evaluate.

Theorem Ydcm {F}(en caller:state 64 F)site(R:state 64 F->Prop):
mapped en ->R en ->
(forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->R s ->R t) ->
(forall p,Ydcg p=true ->YdW move_body en R p) ->
(forall p f args,transfer_writer f=true ->YN p f args ->YcE move_body en R p f args) ->
reached move_body en site caller ->Ydcf site=true ->R caller.
Proof.
intros Map Init Same Store Call Visit Mark.
destruct recipient_prefix_checked as(Closed&Prefix).
refine(Ydcc move_body en R Same Map Ydcf Ydci
Ydck Ydcl move_body en site caller _ _ Closed Prefix(reached_root _ _)Init Visit Mark).
- intros p Checked;unfold Ydck in Checked;apply orb_true_iff in Checked as[Read|Write];[|exact(Store p Write)].
intros s r t At Prior Run Flow.
pose proof(YP _ _(proj1 Map)_ _ At)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t
(Ydk Ydcj(@YbQ F 10)p Read s t r Code Run)
Domain Byte Prior).
- intros p f args Checked Here;unfold Ydcl in Checked;apply orb_true_iff in Checked as[Read|Write];[|exact(Call p f args Write Here)].
intros s body ls rt r t At Prior(vs&Args&Lookup&Tick)Run Flow.
pose proof(YP _ _(proj1 Map)_ _ At)as Code;rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
change(arithmetic_reader 10 f=true)in Read.
pose proof(@YbQ F 10 f Read vs body ls rt Lookup
(set_locals ls(dec_clock s))t r Code Run)as Data.
change(Yy t=Yy s)in Data.
change(memaddrs t=memaddrs s)in Domain;change(be t=be s)in Byte.
exact(Same s t Data Domain Byte Prior).
Qed.
End Q45.

Module QNf.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QfQ QMm QiY QaM QbN Qcv Qdy Qav QfM Qax Qaa QJ Qaf Qao QcT Qbl QjX Qau Qaj QN.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Ydcn {F}(s t:state 64 F)observe p:
mapped s ->base_addr s=n2w sourceBase ->
forallb(YaG observe QiY.writer_family)(functions guestAst)=true ->
forallb(YaG observe Yje)(functions guestAst)=true ->
observe QG.entry_call=false ->observe(Seq YfX YnD)=false ->
excludes_site observe Yje YfX=true ->
observe p=true ->reached QG.entry_call s p t ->Ygd t.
Proof.
intros Map Base Writers Init Entry Main FirstInit Check At.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(body&en&First&Tail)];[congruence|].
inversion First;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>
destruct E as(vs&Args&Lookup&_);unfold lookup_code in Lookup;
rewrite(proj1 Map),entry_declaration in Lookup;
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YfX YnD)x p t)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(body&en&Edge&Within)];[congruence|].
inversion Edge;subst.
- pose proof(YaT observe Yje Init YfX(set_locals ls(dec_clock s))
p t(proj1 Map)FirstInit Within)as No.
congruence.
- lazymatch goal with Boot:evaluate(YfX,?st)=(None,?ready)|-_=>
pose proof(YxV st ready Map Base Boot)
as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);
pose proof(evaluate_invariants _ _ _ _ Boot)as(_&_&_&_&BaseReady&_);
assert(H:Ygd ready)by exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align))));
assert(Code:code ready=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Boot)(proj1 Map));
assert(B:base_addr ready=n2w sourceBase)by exact(eq_trans BaseReady Base);
assert(Rel:YTD YnD ready 0)by
(apply(Yb2I YnD ready Code post_init_marks);
intros lower Sites k sh tail u Visit Low;
exact(YbL2 YnD ready lower Code B Sites H
post_init_heap_frame _ u Visit eq_refl Low));
exact(Ybcu YnD ready 0 Code B Rel observe Writers H
post_init_heap_frame p t Within Check(N.le_0_l _))end.
Qed.

Local Definition allocation_mark(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end.

Local Example allocation_writers_closed:
forallb(YaG allocation_mark QiY.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example allocation_init_closed:
forallb(YaG allocation_mark Yje)(functions guestAst)=true/\
excludes_site allocation_mark Yje YfX=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Transparent Yi.
Theorem Ydco input ctxt initial k key sh args tail s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)(DecCall key sh(strlit "alloc")args tail)s ->
Ygd s.
Proof.
intros Decls Visit.
set(start:=set_clock k initial)in*.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YR guestAst _ initial Decls). }
exact(Ydcn start s allocation_mark(DecCall key sh(strlit "alloc")args tail)Map
(Qau.Yae _ _ _ Decls)allocation_writers_closed
(proj1 allocation_init_closed)eq_refl eq_refl(proj2 allocation_init_closed)eq_refl Visit).
Qed.
End QNf.

Module Qaio.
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

Local Definition Ydcp:=Yh guestFn_acct_copy.
Local Definition Ydcq:=Seq
(copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56)))
(panLang.Return(Var Local(strlit "b"))).
Local Example account_copy_alloc:
Ydcp=DecCall(strlit "b")One(strlit "alloc")[Const(n2w 56)]Ydcq.
Proof. reflexivity. Qed.

Local Example account_copy_decl:
FLOOKUP Yi(strlit "acct_copy")=
Some([(strlit "a",One)],(Ydcp,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.

Theorem Ydcr {F}(s t:state 64 F)ret a:
code s=Yi ->Ygd s ->scratchStart<=w2n a ->
evaluate(Ydcp,s)=(Some(panSem.Return ret),t) ->
exists base,ret=ValWord base/\w2n base+56<=scratchStart/\memory t a=memory s a.
Proof.
intros Code(hp&Ptr&_&Upper&_)Above Run.
rewrite account_copy_alloc in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(vs&body&ls&rt&value&z&finish&Args&Lookup&Alloc&Tail& ->).
injection Args as<-.
rewrite Code in Lookup.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Lookup)as(n&Eq&Narg& ->).
injection Eq as<-.
destruct(YdT(set_locals ls(dec_clock s))z(n2w 56)value Code Narg Alloc)
as(base&Base&Room&Fit& -> &Same&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as<-.
specialize(Room Upper).
change(w2n hp+56<=w2n(Yab hp(n2w 56)))in Room.
change(w2n(Yab hp(n2w 56))<=scratchStart)in Fit.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YaD(copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))) (panLang.Return(Var Local(strlit "b")))en finish ret eq_refl Tail)as(u&Write&Return).
assert(Ce:code en=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Code).
assert(Destination:Ya en(strlit "b")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Qgv.copy_call_range en u(Var Local(strlit "b"))(Var Local(strlit "a"))
(Const(n2w 56))hp 56 Ce Destination eq_refl ltac:(vm_compute;reflexivity)
ltac:(unfold scratchStart in Fit;change(dimword 64)with 18446744073709551616;lia)Write)
as(Lu&Keep).
assert(Returned:Ya u(strlit "b")hp)by(unfold Ya;rewrite Lu;exact Destination).
rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return;rewrite Returned in Return.
destruct(_<=?_)in Return;[injection Return as<- <-|discriminate Return].
exists hp;split;[reflexivity|split;[lia|]].
change(memory u a=memory s a);rewrite Keep by(right;lia).
change(memory z a=memory s a);rewrite Same;reflexivity.
Qed.

Theorem Ydcs input ctxt initial k site s args body ls rt ret t a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)site s ->
YN site(strlit "acct_copy")args ->code s=Yi ->
QJ.entry_call s(strlit "acct_copy")args body ls rt ->
scratchStart<=w2n a ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists base,ret=ValWord base/\w2n base+56<=scratchStart/\memory t a=memory s a.
Proof.
intros Decls Visit Called Code Entry Above Run.
pose proof Entry as(vs&Values&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code,account_copy_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(CallEdge:child_run site s Ydcp(set_locals ls(dec_clock s))).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_child _ _ _ _ _ _ Visit CallEdge)as Actual.
rewrite account_copy_alloc in Actual.
pose proof(Ydco input ctxt initial k(strlit "b")One[Const(n2w 56)]
Ydcq(set_locals ls(dec_clock s))Decls Actual)as Heap.
exact(Ydcr(set_locals ls(dec_clock s))t ret a Code Heap Above Run).
Qed.

Import lemmas.
Import list.

Import Qbo Qay QdL Qa0M QZ Qd9 Qac.

Definition Ydct key:prog 64:=
Store(Op asm.Add[Var Local key;Const(n2w 8)])(Var Local(strlit "nb")).

Theorem Ydcu {F}(s t:state 64 F)key hp v a:
Ya s key hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->
shape_of v=Comb[One;One;One;One] ->
w2n hp+56<=scratchStart ->scratchStart<=w2n a ->
evaluate(Ydct key,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros Ptr Value Shape Room Above Run.
set(dst:=(hp+n2w 8)%w).
assert(Address:eval s(Op asm.Add[Var Local key;Const(n2w 8)])=Some(ValWord dst)).
{ exact(Ybd s key hp(n2w 8)Ptr). }
assert(Narrow:w2n hp+56<dimword 64).
{ unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Offset:w2n dst=w2n hp+8)by(apply Yq;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->
8*N.of_nat(length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Read.
rewrite Value in Read;injection Read as<-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shape;reflexivity. }
destruct(YLh _(Var Local(strlit "nb"))s t None dst 32
Address ltac:(lia)Width Run)as(_&Keep).
apply Keep;right;lia.
Qed.

Definition Y89 key:prog 64:=
panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key].

Theorem Ydcv input ctxt initial k key s t a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
reached QG.entry_call(set_clock k initial)(Y89 key)s ->
code s=Yi ->scratchStart<=w2n a ->
evaluate(Y89 key,s)=(None,t) ->
exists base,Ya t key base/\w2n base+56<=scratchStart/\memory t a=memory s a.
Proof.
intros Decls Visit Code Above Run.
destruct(Yc1 s t(Some key)(strlit "acct_copy")[Var Local key]Run)
as(body&ls&rt&value&out&Entry&Body&Frame&Bind).
destruct(Ydcs input ctxt initial k(Y89 key)s
[Var Local key]body ls rt value out a Decls Visit(conj eq_refl eq_refl)Code Entry Above Body)
as(base& -> &Fit&Keep).
exists base;split.
- unfold Ya;rewrite Bind;cbn[YDN];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact Fit|change(memory(Yl t)a=memory s a);rewrite Frame;exact Keep].
Qed.
End Qaio.

Module Qaip.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QagL QPJ QagM QaB QT QU QZ QQ QdL Qab Qac QJ Qbo Qbj QaI QN Qad Qbp Qam Qae.

Open Scope N_scope.

Local Example copy_decl:
FLOOKUP Yi(strlit "acct_copy")=
Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate Yi.

Theorem Ydcw {F}(s t:state 64 F)key hp:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
evaluate(panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key],s)=(None,t) ->
let next:=Yab hp(n2w 56)in
Ya t key hp/\w2n hp+56<=w2n next/\globals t=globals s|+(strlit "heap_ptr",ValWord next) /\table_heap_frame s t hp next/\forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Ptr Align Limit Run next.
destruct(Yc1 s t(Some key)(strlit "acct_copy")[Var Local key]Run)
as(body&ls&rt&value&out& (vs&Args&Lookup&Tick) &Body&Frame&Bind).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Map)copy_decl Lookup)as ->.
destruct(YdVk(set_locals ls(dec_clock s))out hp value Map Ptr Limit Body)
as(-> &Span&G&Keep).
change(w2n hp+56<=w2n next<=w2n Yz)in Span.
assert(NextAlign:aligned 3 next).
{ apply aligned_iff in Align;apply aligned_iff.
change(w2n hp mod 8=0)in Align.
unfold next;change 56 with(8*7);rewrite YcPh by
(try exact Align;change(w2n Yz)with 2952790016 in Limit;
change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Gout:globals t=globals s|+(strlit "heap_ptr",ValWord next)).
{ change(globals(Yl t)=globals s|+(strlit "heap_ptr",ValWord next));rewrite Frame;exact G. }
split.
- unfold Ya;rewrite Bind;cbn[YDN];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact(proj1 Span)|split;[exact Gout|]].
split;[|intros a High;change(memory(Yl t)a=memory s a);rewrite Frame;apply Keep;right;change(w2n Yz<=w2n a)in High;lia].
constructor.
+exact Ptr.
+unfold Yo;rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+exact NextAlign.
+lia.
+rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+exact Domain.
+exact Byte.
+intros a End;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Keep a(or_introl End)).
Qed.

Theorem Ydcx {F}(s t:state 64 F)key hp:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
evaluate(panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key],s)=(None,t) ->
let next:=Yab hp(n2w 56)in
Ya t key hp/\w2n hp+56<=w2n next/\table_heap_frame s t hp next.
Proof.
intros Map Ptr Al Hi Run;destruct(Ydcw s t key hp Map Ptr Al Hi Run)as(A&B&_&Fr&_);auto.
Qed.

Theorem Ydcy {F}(s t:state 64 F)key hp v:
Ya s key hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->
shape_of v=Comb[One;One;One;One] ->w2n hp+56<dimword 64 ->
evaluate(Store(Op asm.Add[Var Local key;Const(n2w 8)])(Var Local(strlit "nb")),s)=(None,t) ->
globals t=globals s/\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Ptr Value Shape Room Run.
set(dst:=(hp+n2w 8)%w).
assert(Address:eval s(Op asm.Add[Var Local key;Const(n2w 8)])=Some(ValWord dst)).
{ exact(Ybd s key hp(n2w 8)Ptr). }
assert(Offset:w2n dst=w2n hp+8)by(apply Yq;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->
8*N.of_nat(length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Read.
rewrite Value in Read;injection Read as<-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shape;reflexivity. }
destruct(YLh _(Var Local(strlit "nb"))s t None dst 32
Address ltac:(lia)Width Run)as(G&Keep).
split;[exact G|intros a End;apply Keep;left;lia].
Qed.
End Qaip.

Module Qaiq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qax Qbl Qbx Qdv Qaf QJ QN.

Open Scope N_scope.

Local Abbreviation move_body:= (Yh guestFn_move_ether).

Definition Ydcz:prog 64:=
Store(Op asm.Add[Var Local(strlit "s");Const(n2w 8)])(Var Local(strlit "nb")).
Definition Ydd0:prog 64:=
panLang.Call(Some(Some(Local,strlit "s"),None))(strlit "acct_copy")[Var Local(strlit "s")].
Local Definition quad:=Comb[One;One;One;One].
Local Definition Ydd1:list(exp 64):=
[panLang.Load quad(Op asm.Add[Var Local(strlit "s");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition sender_check:prog 64:=
If(Cmp asm.NotEqual(Var Local(strlit "lt"))(Const(n2w 0)))
(Raise(strlit "StateErr")(Const(n2w 4)))panLang.Skip.
Local Definition Ydd2:=
match move_body with DecCall _ _ _ _(DecCall _ _ _ _
(Seq _(Seq _(DecCall _ _ _ _(Seq _ tail)))))=>tail|_=>panLang.Skip end.
Local Definition store_tail:=Seq Ydcz Ydd2.
Local Definition Ydd3:=DecCall(strlit "nb")quad(strlit "u256_sub")Ydd1 store_tail.
Definition Ydd4:=Seq Ydd0 Ydd3.
Local Definition Ydd5:=Seq sender_check Ydd4.
Local Definition Ydd6:=DecCall(strlit "lt")One(strlit "u256_lt")Ydd1 Ydd5.

Local Example transfer_store_shape:
move_body=DecCall(strlit "s")One(strlit "get_account")[Var Local(strlit "sender")]Ydd6.
Proof. reflexivity. Qed.

Definition Ydd7(p:prog 64):bool:=
match p with Store(Op asm.Add[Var Local k;Const off])(Var Local v)=>
bool_decide(k=strlit "s")&&bool_decide(off=n2w 8)&&bool_decide(v=strlit "nb")
|_=>false end.

Local Definition Ydd8:=Eval vm_compute in
call_closure 5000[](map strlit["get_account";"u256_lt";"acct_copy";"u256_sub";"modify_state_commit";
"u256_add"]).
Local Definition prefix_call f:=existsb(fun k=>bool_decide(k=f))Ydd8.
Local Example store_exclusion:
forallb(YaG Ydd7 prefix_call)(functions guestAst)=true/\
excludes_site Ydd7 prefix_call Ydd2=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi.

Local Lemma Ydd9 {F} key sh f args tail(en st:state 64 F)p:
code en=Yi ->prefix_call f=true ->
Ydd7(DecCall key sh f args tail)=false ->
reached(DecCall key sh f args tail)en p st ->Ydd7 p=true ->
exists body ls rt v mid,
QJ.entry_call en f args body ls rt/\
evaluate(body,set_locals ls(dec_clock en))=(Some(panSem.Return v),mid) /\shape_of v=sh/\
child_run(DecCall key sh f args tail)en tail(set_var key v(set_locals(locals en)mid)) /\
reached tail(set_var key v(set_locals(locals en)mid))p st.
Proof.
intros Code Allowed Off Visit Mark.
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)];[congruence|].
inversion Step;subst.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeq _ _(proj1 store_exclusion)_ _ _ _ _ _ Code Enter Allowed)as Safe end.
pose proof(YaT _ _(proj1 store_exclusion)body(set_locals ls(dec_clock en))_ _ Code Safe Rest)as No.
congruence.
- do 5 eexists;repeat first[eassumption|reflexivity|split].
Qed.

Local Lemma YddA {F} first tail(en st:state 64 F)p:
code en=Yi ->Ydd7(Seq first tail)=false ->
excludes_site Ydd7 prefix_call first=true ->
reached(Seq first tail)en p st ->Ydd7 p=true ->
exists u,evaluate(first,en)=(None,u) /\reached tail u p st.
Proof.
intros Code Off Before Visit Mark.
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)];[congruence|].
inversion Step;subst.
- pose proof(YaT _ _(proj1 store_exclusion)_ _ _ _ Code Before Rest)as No;congruence.
- eexists;split;eassumption.
Qed.

Local Lemma YddB {F}(en st:state 64 F)p:
code en=Yi ->reached store_tail en p st ->Ydd7 p=true ->p=Ydcz/\st=en.
Proof.
intros Code Visit Mark.
destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)].
- assert(Off:Ydd7 store_tail=false)by reflexivity;congruence.
- inversion Step;subst.
+destruct(Ya2 _ _ _ _ Rest)as[(<- & <-)|(? & ? &Edge&_)];[auto|inversion Edge].
+pose proof(YaT _ _(proj1 store_exclusion)Ydd2 entered _ _
(Yfb _ _ _ _ Code Step)(proj2 store_exclusion)Rest)as No.
exfalso;congruence.
Qed.

Theorem YddC {F}(en st:state 64 F)p:
code en=Yi ->reached move_body en p st ->Ydd7 p=true ->
exists pre copied body ls rt value fin,
reached move_body en Ydd4 pre/\
evaluate(Ydd0,pre)=(None,copied) /\
QJ.entry_call copied(strlit "u256_sub")Ydd1 body ls rt/\
evaluate(body,set_locals ls(dec_clock copied))=(Some(panSem.Return value),fin) /\
shape_of value=quad/\p=Ydcz/\
st=set_var(strlit "nb")value(set_locals(locals copied)fin).
Proof.
intros Code Visit Mark;rewrite transfer_store_shape in Visit.
destruct(Ydd9(strlit "s")One(strlit "get_account")[Var Local(strlit "sender")]
Ydd6 en st p Code eq_refl eq_refl Visit Mark)
as(g&gl&gt&account&r1&A1&Get&_&S1&V1).
lazymatch type of V1 with reached _ ?s _ _=>set(b1:=s)in*end.
assert(C1:code b1=Yi)by exact(Yfb _ _ _ _ Code S1).
destruct(Ydd9(strlit "lt")One(strlit "u256_lt")Ydd1
Ydd5 b1 st p C1 eq_refl eq_refl V1 Mark)
as(ltb&ltl&ltt&flag&r2&A2&Less&_&S2&V2).
lazymatch type of V2 with reached _ ?s _ _=>set(b2:=s)in*end.
assert(C2:code b2=Yi)by exact(Yfb _ _ _ _ C1 S2).
destruct(YddA sender_check Ydd4 b2 st p C2 eq_refl eq_refl V2 Mark)
as(pre&Check&Tail).
assert(Cpre:code pre=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Check)C2).
destruct(YddA Ydd0 Ydd3 pre st p Cpre eq_refl eq_refl Tail Mark)
as(copied&Copy&Sub).
assert(Ccopied:code copied=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cpre).
destruct(Ydd9(strlit "nb")quad(strlit "u256_sub")Ydd1 store_tail
copied st p Ccopied eq_refl eq_refl Sub Mark)
as(body&ls&rt&value&fin&Entry&Run&Shape&S3&V3).
lazymatch type of V3 with reached _ ?s _ _=>set(b3:=s)in*end.
assert(C3:code b3=Yi)by exact(Yfb _ _ _ _ Ccopied S3).
destruct(YddB b3 st p C3 V3 Mark)as(Place&State).
exists pre,copied,body,ls,rt,value,fin;split.
- rewrite transfer_store_shape.
exact(reached_child _ _ _ _ _ _
(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)S1)S2)
(seq_right_run _ _ _ _ Check)).
- repeat first[assumption|split].
Qed.
End Qaiq.

Module Qair.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qaio Qbg QT QU Qax Qain QaU Qbq QQ Qdv Qab QGU Qag Qaf Qao QacM QJ Qbw Q45 Qbj QaI QN Qad Qbp Qaip Qaiq Qae.

Open Scope N_scope.

Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Definition YddD(p:prog 64):=
match p with Seq(panLang.Call _ f _) (DecCall _ _ g _ _)=>
bool_decide(f=strlit "acct_copy")&&bool_decide(g=strlit "u256_sub")
|_=>false end.
Local Definition callees:=Eval vm_compute in call_closure 5000[](Qdv.callees move_body).
Local Definition called f:=existsb(fun k=>bool_decide(k=f))callees.
Local Definition is_get f:=bool_decide(f=strlit "get_account").
Local Definition YddE f:=arithmetic_reader 10 f||is_get f.
Local Definition YddF p:=arithmetic_read_only(arithmetic_reader 10)p.

Local Example before_copy_checked:
forallb(YaG YddD called)(functions guestAst)=true/\
reached_prefix_check YddD called YddF YddE move_body=true/\
YddD Ydd4=true/\arithmetic_reader 10(strlit "u256_sub")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.

Theorem YddG {F}(en pre:state 64 F)(R:state 64 F->Prop):
mapped en ->R en ->
(forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->R s ->R t) ->
(forall p args,YN p(strlit "get_account")args ->
YcE move_body en R p(strlit "get_account")args) ->
reached move_body en Ydd4 pre ->R pre.
Proof.
intros Map Ready Same Read At.
destruct before_copy_checked as(Closed&Check&Mark&_).
refine(Ydcc move_body en R Same Map YddD called YddF YddE
move_body en Ydd4 pre _ _ Closed Check(reached_root _ _)Ready At Mark).
- intros p Good s r t Visit Tables Run _.
change(arithmetic_read_only(arithmetic_reader 10)p=true)in Good.
pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t
(Ydk _(@YbQ F 10)p Good s t r Code Run)
Domain Byte Tables).
- intros p f args Good Here;apply orb_true_iff in Good as[Pure|Get].
+intros s body ls rt r t Visit Tables(vs&Args&Lookup&Tick)Run _.
pose proof(YP _ _(proj1 Map)_ _ Visit)as Code;rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t
(@YbQ F 10 f Pure vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)
Domain Byte Tables).
+unfold is_get in Get;apply bool_decide_spec in Get;subst f;exact(Read p args Here).
Qed.




Theorem YddH {F}(en s t:state 64 F)p outcome:
mapped en ->
(forall pre,reached move_body en Ydd4 pre ->
exists hp,Yo pre hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz) ->
Ydcg p=true ->reached move_body en p s ->
evaluate(p,s)=(outcome,t) ->YaW outcome ->
exists pre hp,reached move_body en Ydd4 pre/\
globals t=globals pre|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))) /\(forall a,scratchStart<=w2n a ->memory t a=memory pre a) /\table_heap_frame pre t hp(Yab hp(n2w 56)).
Proof.
intros Map Heap Mark Site Run Flow.
change(Ydd7 p=true)in Mark.
destruct(YddC en s p(proj1 Map)Site Mark)
as(pre&copied&body&ls&rt&value&finish&Entry&Copy&Arg&Sub&Shape& -> &Eq).
destruct(Heap pre Entry)as(hp&Ptr&Align&Hi).
pose proof(path_mapped _ _ _ _ Map Entry)as Mp.
destruct(Ydcw pre copied(strlit "s")hp Mp Ptr Align Hi Copy)
as(Bound&Fit&Gcopy&Frame&CopyHigh).
destruct Frame as[_ Next Al Span Block Tx Dom Byte Older].
destruct Arg as(vs&Expr&Lookup&Tick).
pose proof(evaluate_code_invariant _ _ _ _ Copy)as Code;rewrite(proj1 Mp)in Code;rewrite Code in Lookup.
pose proof(@YbQ F 10(strlit "u256_sub")(proj2(proj2(proj2 before_copy_checked)))
vs body ls rt Lookup(set_locals ls(dec_clock copied))finish _ Code Sub)as Pure.
assert(Ps:Ya s(strlit "s")hp).
{ unfold Ya in*;rewrite Eq;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bound. }
assert(Vs:FLOOKUP(locals s)(strlit "nb")=Some value).
{ rewrite Eq;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Normal:outcome=None).
{ unfold Ydcz in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[addr]| |]|]in Run;try solve[injection Run as<- _;contradiction].
destruct(eval s _)as[v|]in Run;[|injection Run as<- _;contradiction].
destruct(mem_stores addr(flatten v)(memaddrs s)(memory s))in Run;
injection Run as<- _;[reflexivity|contradiction]. }
subst outcome.
destruct(Ydcy s t(strlit "s")hp value Ps Vs Shape
ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)Run)as(Names&Stable).
assert(G:globals t=globals copied).
{ rewrite Names,Eq;exact(f_equal snd Pure). }
destruct(evaluate_invariants _ _ _ _ Sub)as(Dsub&_&Bsub&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dput&_&Bput&_).
exists pre,hp;split;[exact Entry|split;[exact(eq_trans G Gcopy)|split;[|constructor]]].
- intros a High;rewrite(Ydcu s t(strlit "s")hp value a Ps Vs Shape ltac:(change(w2n hp+56<=w2n Yz);lia)High Run),Eq.
change(memory finish a=memory pre a);rewrite(f_equal fst Pure:memory finish=memory copied);exact(CopyHigh a High).
- exact Ptr.
- unfold Yo in*;now rewrite G.
- exact Al.
- exact Span.
- now rewrite G.
- now rewrite G.
- rewrite Dput,Eq;change(memaddrs finish=memaddrs pre);rewrite Dsub;exact Dom.
- rewrite Bput,Eq;change(be finish=be pre);rewrite Bsub;exact Byte.
- intros a End;rewrite Stable by exact End.
rewrite Eq;change(memory finish a=memory pre a).
rewrite(f_equal fst Pure:memory finish=memory copied);exact(Older a End).
Qed.

Theorem YddI {F}(en s t:state 64 F)p outcome:
mapped en ->
(forall pre,reached move_body en Ydd4 pre ->
exists hp,Yo pre hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz) ->
Ydcg p=true ->reached move_body en p s ->
evaluate(p,s)=(outcome,t) ->YaW outcome ->
exists pre hp,reached move_body en Ydd4 pre/\
table_heap_frame pre t hp(Yab hp(n2w 56)).
Proof.
intros Map Heap Mark Site Run Flow;destruct(YddH en s t p outcome Map Heap Mark Site Run Flow)as(pre&hp&Entry&_&_&Frame).
exists pre,hp;auto.
Qed.
End Qair.

Module QdF.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QY QT Qu4 QQ QGU QeI Qag Qao QJ Qbw Q45 QaI QN Qair QaQ Qad Qee QlF QaW Qaiq Qae.

Open Scope N_scope.

Local Abbreviation move_body:= (Yh guestFn_move_ether).

Definition Ybu {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
Yam s bs pl rows n bo arr tx log builder msg fence first/\
YbW s bs tx/\YbY s tx/\
forall spec,List.In spec tx_rows ->YfW s tx spec.

Lemma Yel {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Data Domain Byte(Tables&Reads&Floor&Links).
split.
- exact(YzE s t bs pl rows n bo arr tx log builder msg fence first Data Domain Byte Tables).
- split.
+exact(YEj s t bs tx Reads(f_equal snd Data)Domain Byte(f_equal fst Data)).
+split.
*apply(YhD s t tx Floor);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YA6 s t tx spec Data Domain Byte(Links spec Member)).
Qed.

Theorem YddJ {F}(en:state 64 F)p bs pl rows n bo arr tx log builder msg fence first:
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->
(forall q args,YN q(strlit "get_account")args ->
YcE move_body en R q(strlit "get_account")args) ->
Ydcg p=true ->YdW move_body en R p.
Proof.
intros R Map Ready Read Mark s outcome t Site _ Run Flow.
pose proof(fun pre At=>YddG en pre R Map Ready
(fun s t=>Yel s t bs pl rows n bo arr tx log builder msg fence first)Read At)as Before.
assert(Heap:forall pre,reached move_body en Ydd4 pre ->
exists hp,Yo pre hp/\aligned 3 hp/\w2n hp<=w2n Yz).
{ intros pre At;destruct(proj1(Before pre At))as(hp&old&fresh&warm&Ptr&Align&Bound&_).
exists hp;auto. }
destruct(YddI en s t p outcome Map Heap Mark Site Run Flow)as(pre&hp&Entry&Frame).
destruct(Before pre Entry)as(Tables&Indexes&Floor&Links).
exact(Yr0 pre t bs pl rows n bo arr tx log builder msg fence first hp _
Tables Indexes Floor Links Frame).
Qed.
End QdF.

Module Qais.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA QY QjI QZ QaH Qbs QeI Qb9 QMI Qbj QaI QTr Qaq QdF Qas QaQ Qad Qee QlF QaW QeP Qcp Qae.

Open Scope N_scope.

Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Theorem YddK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(Tables&Indexes&Floor&Links)Ptr Stop Align Span BG TG Domain Byte Keep.
split;[exact(Y1U s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Ptr Stop Align Span BG TG Domain Byte Keep)|].
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yo in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(Gap:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybq;right;right;right;right;right;auto. }
assert(Segments:forall row,Ybe s hp row ->
Yav(YS bs pl rows n bo arr tx log builder fence first)row ->
forall b len a,YZ row b len ->YB b len a ->memory t a=memory s a).
{ intros row(Base&Width&Wide&Contents)Sep b len a Seg[Low End].
destruct(YcA s hp _ _ _ _ Contents Base Wide b len Seg)
as(FloorB&Size&Limit).
specialize(Sep _ _ b len Gap Seg);unfold YU in Sep.
change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia. }
assert(Cells:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(Ydbo s t bs pl rows n bo arr tx log builder msg fence first hp stop
Tables Indexes Ptr Stop(proj1 Span)Domain Byte(Cells 8 ltac:(lia))_ _).
+unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+intros base off q _ _ Ready Apart;exact(Segments q(proj1 Ready)Apart).
- split.
+apply(YhD s t tx Floor);intros spec Member;exact(Cells _(field_fit spec Member)).
+intros spec Member;destruct(Links spec Member)as(h&q&H&Slot&Linked).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YyS s bs pl rows n bo arr tx log builder msg fence first spec(Yx q)
Tables Member Slot)as(h&actual&Hp&_&Addr&_&Ready&Apart).
assert(Eq:actual=q)by(exact(Ya7 s h hp actual q Ready(proj1 Linked)Addr));subst actual.
exists stop,q;split;[exact Stop|split;[rewrite Cells by(exact(field_fit spec Member));exact Slot|]].
apply(Yqr t hp stop q(proj1 Span)).
exact(Yep s t hp q Linked Domain Byte(Segments q(proj1 Linked)Apart)).
Qed.
End Qais.

Module QMy.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcw Qcv Qah Qau Qan Qaj Qdy QaM Qais QfQ QQ QcB Qai Qaf Qao QJ Qcq QMI QaI QN QdF QG Qad Qgm Qkc Qf7 Qae Qgg.

Open Scope N_scope.

Theorem Yxd input ctxt initial k en last lower(bs hp nib:word 64)ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start after_block_read en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock last ->
Yo en hp ->aligned 3 hp ->w2n bs<=w2n hp<=w2n Yz ->
w2n YG<=w2n bs ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->
exists next,Yo last next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
memaddrs last=memaddrs en/\be last=be en/\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a.
Proof.
intros D start At Earlier Saved Low Ptr Al(Room&Hi)Sponge Nib Below Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR _ _ _ D)]).
pose proof(Qau.Yae _ _ _ D)as Base.
pose proof(YP _ _(proj1 Map)_ _ At)as Code.
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Lo Fit;apply(YjQ en last a ret Code);[|exact Run].
exact(initialized_witness_word input ctxt initial k en last hp nib a lower ret
D At Ptr Hi Fit Nib ltac:(lia)ltac:(lia)Earlier Saved Run Low). }
destruct(Yho after_block_read en last(w2n hp)ret Code
eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Init:Ygd en).
{ exists hp;split;[exact Ptr|unfold Ytn].
assert(Source:sourceBase<=w2n YG)by(vm_compute;discriminate).
split;[lia|exact(conj Hi Al)]. }
destruct(Yv5 QG.entry_call start 0(proj1 Map)Base
(Yvo start Map Base)(after_block_read,en)At eq_refl _ _ Run
Logic.I(N.le_0_l _)Init)as(other&PtrAfter&_&_&Align).
unfold Yo in H;rewrite H in PtrAfter;injection PtrAfter as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Globals:Y19 en last).
{ intros g Member.
pose proof witness_withdrawal_globals as Checks;rewrite forallb_forall in Checks.
specialize(Checks g Member);apply andb_true_iff in Checks as(Closed&Scope).
exact(Yap _ _ Closed(_,en)Code Scope _ _ Run). }
exists next;split;[exact H|split;[exact Align|split;[exact Span|split;[|split;[|exact(conj Domain(conj Byte Old))]]]]].
all:apply Globals;unfold YwA;cbn[List.map List.In];tauto.
Qed.

Theorem YU7 input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start after_block_read en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock last ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
w2n YG<=w2n bs ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->
Yam last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Earlier Saved Low Tables Sponge Nib Below Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Hi&BsFit&TxFit&Fence&Msg&First&_).
destruct(Yxd input ctxt initial k en last lower bs hp nib ret
D At Earlier Saved Low Ptr Al ltac:(lia)Sponge Nib Below Run)
as(next&Stop&Align&Span&Block&Tx&Domain&Byte&Cells).
exact(Y1U en last bs pl rows n bo arr tx log builder msg fence first hp next
Tables Ptr Stop Align Span Block Tx Domain Byte Cells).
Qed.

Import Qaq.

Theorem YddL input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start after_block_read en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock last ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
w2n YG<=w2n bs ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->
Ybu last bs pl rows n bo arr tx log builder msg fence first/\
forall a,YB msg 176 a ->memory last a=memory en a.
Proof.
intros D start At Earlier Saved Low Live Sponge Nib Below Run.
pose proof(proj1 Live)as(hp&old&fresh&warm&Ptr&Al&Hi&BsFit&TxFit&Fence&Msg&First&_).
destruct(Yxd input ctxt initial k en last lower bs hp nib ret
D At Earlier Saved Low Ptr Al ltac:(lia)Sponge Nib Below Run)
as(next&Stop&Align&Span&Block&Tx&Domain&Byte&Cells).
split.
- exact(YddK en last bs pl rows n bo arr tx log builder msg fence first hp next
Live Ptr Stop Align Span Block Tx Domain Byte Cells).
- intros a Cell;unfold YB in Cell;apply Cells;lia.
Qed.

Theorem YddM input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start after_block_read en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock last ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
w2n YG<=w2n bs ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->
Ybu last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Earlier Saved Low Live Sponge Nib Below Run.
exact(proj1(YddL input ctxt initial k en last lower
bs pl rows n bo arr tx log builder msg fence first nib ret
D At Earlier Saved Low Live Sponge Nib Below Run)).
Qed.
End QMy.

Module Qait.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qg6 Qbd QM8.
Lemma YddN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:
let owns:=YS bs pl rows n bo arr tx log builder fence first in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YZo s tx ->
Yo s hp ->Ybe s hp r ->
Yav owns r ->(forall q,YaP s hp q ->Yan s tx 8(Yx q) ->Yav(YZ q)r) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YZo t tx.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds)
(h0&q&P0&Slot&Row&Size)Ptr Ready Outside Peers M T K V Run.
unfold Yo in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Ykj s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YoS s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*].
assert(O:owns tx 72)by(left;right;auto).
destruct(Bounds tx 72 O)as(L&N&End).
rewrite(W tx 72 _ L N End(proj1(Yfg _ _)Outside tx 72 O));[exact Cell|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact Size];apply(Yqr t hp stop q(proj1 Span)).
apply(Yep s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcA s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(Yfg _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem YddO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YZo s tx ->
Yj s bs 72=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YZo t tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Mem:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block Mem)as(pre&r&post&Eo& ((_&Cell) &_));change(Yj s bs 72=Word(Yx r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
apply(YddN s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
destruct(Ybl s tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(p&actual&z&Ef& ((_&Cell) &_)).
assert(In:List.In actual fresh)by(rewrite Ef;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya7 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yj s tx 8=Word(Yx actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=pre++r::(post++fresh++warm))by(rewrite Eo;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yx pre)(map Yx(post++fresh++warm))(Yx r)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;right;apply in_or_app;auto.
Qed.
End Qait.

Module Qaiu.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qg6 Qbd QM8 Qait.
Theorem YddP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YZo s tx ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YZo t tx.
Proof.
intros G C M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaF).
assert(Member:List.In row(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)
as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Field:Yj en bs(record_offset row)=Word(Yx item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
apply(Y2f fin t tx Exit).
exact(YddO en fin bs pl rows n bo arr tx log builder msg fence first _ key(n2w 1)rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Y2f s en tx Entry C)Field Me T K V Body).
Qed.
End Qaiu.

Module Qaiv.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 Qb9 Qoh Qnw QSK QzW QeP Qbb QVB QjI.
Lemma YddQ {F}(s t:state 64 F)hp stop(bs:word 64)tx buf:
YfO s tx buf ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->w2n tx+72<=w2n hp ->
w2n bs<=w2n buf ->w2n bs<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YfO t tx buf.
Proof.
intros(h&item&H& (D&G) &R&Width&Lo)Ptr New Grow End Bbuf Btx Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists stop,item;split;[exact New|split].
- split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact G| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split;[|exact(conj Width Lo)];apply(Yqr t hp stop item Grow).
apply(Yep s t hp item R Dom Byte);intros b len a Seg[L E].
pose proof R as((Base&Wi&Stride&Rep) &_).
destruct(YcA s hp _ _ _ _ Rep Base Stride b len Seg)as(_&_&Roof).
pose proof Rep as(_&_&_&_&_&pos&next&live&slots&Layout&_);destruct Layout as((F0&N0&O0) &K0&K1&_).
apply Keep;[destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]|];lia.
Qed.
End Qaiv.

Module Qaiw.
Import Qar.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qbd Qaij QOs QO4 QM8 Qg6 QeI Q7w Qaq.
Theorem YddR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=YE bs in
Yam s bs pl rows n bo arr tx log builder msg fence first ->YbW s bs tx ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n buf)52 ->YbW t bs tx.
Proof.
intros buf Tables Idx Lo End G D B W.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&Rest).
apply(Ydbo s t bs pl rows n bo arr tx log builder msg fence first hp hp Tables Idx H);try assumption.
- unfold Yo;now rewrite G.
- lia.
- unfold Yj;apply W;right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply W;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Row Away b len a Seg[L E].
assert(Key:YS bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Key Seg);unfold YU in Away;apply W;lia.
Qed.
Theorem YddS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YbW s bs tx ->
Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YbW t bs tx.
Proof.
intros Tables Idx H Ptr Grow D B W.
pose proof Tables as(h&old&fresh&warm&Eq&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&Rest).
unfold Yo in Eq;rewrite H in Eq;injection Eq as<-.
apply(Ydbo s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Ptr Grow D B).
- unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Row Away b len a Seg[L E].
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(FloorB&Size&Roof).
assert(P:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybq;right;right;right;right;right;auto. }
specialize(Away _ _ b len P Seg);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;apply W;lia.
Qed.
End Qaiw.

Module Qaix.
Import Qbs Qaan QaA Qaq QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QcW QMI QaI Qr2 Qaiv QeI Qaiw.
Theorem YddT input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first buf rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->YbW en bs tx ->YfO en tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Yam last bs pl rows n bo arr tx log builder msg fence first/\YfO last tx buf/\YbW last bs tx.
Proof.
intros D start Sys Site U P G Idx Cache Bbuf Floor Run Time;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ycwx input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yho after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:Ygd en).
{ exists hp;split;[exact Hp|unfold Ytn;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yv5 QG.entry_call start 0(proj1 M)Base(Yvo start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y19 en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,en)C Check _ _ Run). }
split.
- apply(Y1U en last bs pl rows n bo arr tx log builder msg fence first hp next G Hp H Align Span);try assumption;apply Gl;unfold YwA;cbn[List.map List.In];tauto.
- split;[exact(YddQ en last hp next bs tx buf Cache Hp H(proj1 Span)ltac:(lia)Bbuf ltac:(lia)Dom Byte Old)|exact(YddS en last bs pl rows n bo arr tx log builder msg fence first hp next G Idx Hp H(proj1 Span)Dom Byte Old)].
Qed.
End Qaix.

Module Q7L.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD QSK Qcp QaA QeP Q25 Q7w Qr2 QwP Qbd Qno QOs Qaij QM8 Qg6 QO4.
Theorem YddU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R s ->YXn s bs key ->
mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
R t/\YcG t bs.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size&Pos)M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yx item))
by(change(Yj(Yl en)bs 72=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YdGD en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaF item hp key(n2w 1)rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(Yh3 s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)
as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
split;[eapply Ycl;[exact Exit|exact Rt]|].
apply(Ynh fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold Yj in*;rewrite(Keep bs 80 _ ltac:(left;left;left;auto)).
- change(memory(Yl en)(bs+n2w 72)%w=Word(Yx item));rewrite Entry;exact Slot.
- unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.

Qed.
Lemma YddV {F}initial(s:state 64 F)tx key:Y9z initial s tx key ->YZo s tx.
Proof. intros(h&q&H&S&R&Sz&_);exists h,q;auto 7. Qed.
Lemma YddW {F}(s:state 64 F)bs key:YXn s bs key ->YcG s bs.
Proof. intros(h&q&H&S&R&Sz&_);exists h,q;auto 7. Qed.
End Q7L.

Module Q8I.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QMy QaI Qg6 QwP Qr2 Qgr QM8 QeI Qaiu Qaix QOs Q7L.
Theorem YddX input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R st ->YZo st tx ->YXn st bs target ->YfO st tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->
Ya st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->R last/\YfO last tx buf/\YbW last bs tx.
Proof.
intros D start Sys Site U P R Tables Acc Block Cache Low Floor Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yph _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[eapply Ycl;[exact Eq|exact Tables]|exact(conj(Yi3 st last _ _ Eq Cache)(YdM st last _ _ Eq(conj Acc(YddW st bs target Block))))].
- pose proof(Ycl st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(YddU en fin bs pl rows n bo arr tx log builder msg fence first target v Re(YDD st en bs target Entry Block)Me Key Mark)as(Rf&Bf).
pose proof(YddP en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y2f st en tx Entry Acc)Me Mark)as Af.
pose proof(Ydbm en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(Yi3 st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(YaO _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(YddT input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D Sys AtW U P(Ycl fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(YdM fin before _ _ Next(conj Af Bf))(Yi3 fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw&Cw&Iw).
split;[eapply Ycl;[exact Exit|exact Rw]|exact(conj(Yi3 done_ last _ _ Exit Cw)(YdM done_ last _ _ Exit Iw))].
Qed.
End Q8I.

Module Qaiy.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qbd Qaij QOs QO4 QM8 Qg6 QeI.
Theorem YddY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YbW s bs tx ->Yj s tx 40=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbW t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Mem:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx tx_rows fresh code_row Tx Mem)as(pre&r&post&Ef& ((_&Cell) &Size&_)).
change(Yj s tx 40=Word(Yx r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YoS s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ykj s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yj.
apply(W base len _ L Le End(proj1(Yfg _ _)Away base len Own));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
apply(Ydbo s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp(proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(YaR s base)rs items ->List.In rw rs ->
Yan s base(record_offset rw)(Yx q) ->List.In q((old++fresh)++warm) /\Yau q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(Ybl s owner rs items rw Bind Member)as(p&actual&z&Eq& ((_&Sc) &Wi&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya7 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual I)));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q((old++fresh)++warm) /\Yau q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find YaF _ old bs ltac:(intros;apply in_or_app;left;apply in_or_app;auto)Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find(Build_record_table 8 20 24 32)_ fresh tx ltac:(intros;apply in_or_app;left;apply in_or_app;auto)Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq&Width).
assert(Ne:Yx r<>Yx q)by(intro Eq;pose proof(Ya7 s hp hp r q Ready(proj1 Row)Eq)as ->;change(Yau q=52)in Size;lia).
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(Yfg _ _)(proj2 Group r q Ir Iq Ne)b len Seg)C).
Qed.
End Qaiy.

Module Qaiz.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qbd Qaij QOs QO4 QM8 Qg6 QeI Qaiy.
Lemma YddZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YbW s bs tx ->mapped s ->
Ya s(strlit "k")key ->evaluate(YdX 40 "k",s)=(None,t) ->YbW t bs tx.
Proof.
intros G I M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx tx_rows fresh code_row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t 40 "k" tx(Yx item)key(proj1 M)TG Slot Key Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Field:Yj en tx 40=Word(Yx item))by(change(Yj(Yl en)tx 40=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
apply(YdM fin t bs tx Exit).
exact(YddY en fin bs pl rows n bo arr tx log builder msg fence first _ key(n2w 1)rv(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YdM s en _ _ Entry I)Field Me T K V Body).
Qed.
End Qaiz.

Module Qaj0.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qbj Q7w Qgr QaiZ QaI Qaiz QeI Qaiw.
Theorem Ydda {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R s ->YbW s bs tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
YbW t bs tx.
Proof.
intros buf R Tables Idx Lo Floor M Buf Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Bound:w2n buf+64<=w2n Yz)by lia.
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(YEj s t _ _ Idx(f_equal snd Data)D B(f_equal fst Data)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YVb s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yo;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
assert(Ie:YbW en bs tx)by(apply(YEj s en _ _ Idx Ge);[rewrite(proj2 Me);exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ At)|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.

lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around);
assert(Rentry:R entry)by(eapply(Ycl en entry);[reflexivity|exact Re]);
pose proof(Ydbi entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz;
pose proof(YddR entry z bs pl rows n bo arr tx log builder msg fence first Rentry(YdM en entry _ _ eq_refl Ie)Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Iz end.

lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycl z u);[unfold u;reflexivity|exact Rz]).
pose proof(YddZ u mid bs pl rows n bo arr tx log builder msg fence first buf Ru(YdM z u _ _ eq_refl Iz)Mu Key Write)as Iend.
apply(YEj mid t _ _ Iend Gl);[rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))| |exact Mem].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)).
Qed.
End Qaj0.

Module Q8N.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 QMe Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QXy QwP Qr2 Qgr QeI Qaiw Qaj0.
Theorem Yddb input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
let buf:=YE bs in
R ex ->YfO ex tx buf ->Yaj bs tx ->Ya ex(strlit "addr")target ->
(forall mark after result rv,Yl mark=Yl ex ->Ya mark(strlit "addr")target ->
evaluate(YdX 8 "addr",mark)=(None,after) ->YfO after tx buf ->
reached(Yh guestFn_ext_code_of)ex(YmO(Yh guestFn_get_account_optional))after ->
evaluate(YmO(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
R result/\YfO result tx buf/\YbW result bs tx) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef/\YfO ef tx buf/\YbW ef bs tx.
Proof.
intros D start Sys Site R buf Tables C Order Key Prefix Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd96 _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)
as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Rm:R mark)by(eapply Ycl;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
pose proof(Y2e mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yi3 ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
destruct(Prefix mark after result rv Entry Addr Mark Ca After Tail)as(Rr&Cr&Ir).
pose proof Rr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&Fence&Msg&First&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YXY start lookup next M(Yae _ _ _ D)Root Hn)as An.
destruct(Ymz input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof Tables as(h&o&f&w&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Rk:R lookup)by(eapply(YVb result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(Ydbp result lookup hp next tx buf Cr H Hn(proj1 Span)ltac:(lia)Dom Byte Old)as Ck.
destruct(Ydbw lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk Ck(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code)as(Rf&Cf).
pose proof(YddS result lookup bs pl rows n bo arr tx log builder msg fence first hp next Rr Ir H Hn(proj1 Span)Dom Byte(fun a _=>Old a))as Ik.
pose proof(Ydda lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk Ik(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code)as Ifin.
split;[eapply Ycl;[exact Exit|exact Rf]|exact(conj(Yi3 codefin ef _ _ Exit Cf)(YdM codefin ef _ _ Exit Ifin))].
Qed.
End Q8N.

Module Qaj1.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QcW QOg QIl Qf7 Qgg QacH QiW Qf8 Qaq QMy QaI Qg6 QwP Qr2 Qgr QM8 QeI Qaiu Qaix.
Theorem Yddc input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R st ->YbW st bs tx ->YfO st tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->
Ya st(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->R last/\YfO last tx buf/\YbW last bs tx.
Proof.
intros D start Sys Site U P R Tables Idx Cache Low Floor Addr High Fit Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yph _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[eapply Ycl;[exact Eq|exact Tables]|exact(conj(Yi3 st last _ _ Eq Cache)(YdM st last _ _ Eq Idx))].
- pose proof(Ycl st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Y7g en fin bs pl rows n bo arr tx log builder msg fence first target v Re(Ynh st en bs Entry(proj2 Idx))High Fit Me Key Mark)as(Rf&Bf).
pose proof(YddP en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y2f st en tx Entry(proj1 Idx))Me Mark)as Af.
pose proof(Ydbm en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(Yi3 st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(YaO _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(YddT input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D Sys AtW U P(Ycl fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(YdM fin before _ _ Next(conj Af Bf))(Yi3 fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw&Cw&Iw).
split;[eapply Ycl;[exact Exit|exact Rw]|exact(conj(Yi3 done_ last _ _ Exit Cw)(YdM done_ last _ _ Exit Iw))].
Qed.
End Qaj1.

Module Q8Y.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QXy QwP Qr2 Qgr QM8 QMe Qg6 QWF QeI Qaj1 Q8N.
Theorem Yddd input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
let buf:=YE bs in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->
R ex ->YcG ex bs ->YZo ex tx ->YfO ex tx buf ->Yaj bs tx ->Ya ex(strlit "addr")target ->
w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef/\YfO ef tx buf/\YbW ef bs tx.
Proof.
intros D start Sys Site R buf U P Time Floor Tables B A C Order Key High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
apply(Yddb input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first D Sys Site Tables C Order Key);[|exact Run].
intros mark after result rv Entry Addr Mark Ca After Tail.
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(Ydbn mark after bs pl rows n bo arr tx log builder msg fence first target(Ycl ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y2f ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra&Aa).
pose proof(Y6q mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycl ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Ynh ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc1 mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yx3 _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycl;[exact Hit|exact Ra]|exact(conj(Yi3 after result _ _ Hit Ca)(YdM after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycl after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Ydbn m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y2f after m tx Fm Aa)High Fit M2 K2 Write)as(Rz&Az).
pose proof(Y2e m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yi3 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc1 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Y6q m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(Ynh after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Yddc input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(Yn _ _ _ _ _ _ Site Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycl;[exact Final|exact Rf]|exact(conj(Yi3 last result _ _ Final Cf)(YdM last result _ _ Final Ifin))].
Qed.
End Q8Y.

Module Q9c.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QXy QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N.
Theorem Ydde input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
let buf:=YE bs in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->
R ex ->YXn ex bs target ->Y9z true ex tx target ->YfO ex tx buf ->Yaj bs tx ->Ya ex(strlit "addr")target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef/\YfO ef tx buf/\YbW ef bs tx.
Proof.
intros D start Sys Site R buf U P Time Floor Tables B A C Order Key Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
apply(Yddb input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first D Sys Site Tables C Order Key);[|exact Run].
intros mark after result rv Entry Addr Mark Ca After Tail.
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(YdcP true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycl ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YJY true ex mark tx target Entry A)Mm Addr Mark)as(Ra&Aa).
pose proof(YdcM mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycl ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YDD ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc1 mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yx3 _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycl;[exact Hit|exact Ra]|exact(conj(Yi3 after result _ _ Hit Ca)(YdM after result _ _ Hit(conj(YddV false after tx target Aa)(YddW after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycl after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YdcP false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YJY false after m tx target Fm Aa)M2 K2 Write)as(Rz&Az).
pose proof(Y2e m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yi3 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc1 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(YdcM m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YDD after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(YddX input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(Yn _ _ _ _ _ _ Site Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycl;[exact Final|exact Rf]|exact(conj(Yi3 last result _ _ Final Cf)(YdM last result _ _ Final Ifin))].
Qed.
End Q9c.

Module QgL.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy.
Definition YdR {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
Yam s bs pl rows n bo arr tx log builder msg fence first/\
YfO s tx(YE bs) /\YbW s bs tx.
Definition Yd5 {F}(s:state 64 F)bs tx(addr:word 64):=
(w2n Yz<=w2n addr/\w2n addr+20<=dimword 64) \/(Y9z true s tx addr/\YXn s bs addr).
Lemma Yim {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
YdR s bs pl rows n bo arr tx log builder msg fence first ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
YdR t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R&C&I)G D B;split;[eapply YQ2;eassumption|].
split;[eapply Yw8;[exact C|exact(f_equal snd G)|exact D|exact B|exact(f_equal fst G)]|exact(YEj s t _ _ I(f_equal snd G)D B(f_equal fst G))].
Qed.
Theorem Yddf input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->
YdR ex bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->Ya ex(strlit "addr")target ->
Yd5 ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->
YdR ef bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Site U P Time Floor(R&C&A&B)Order Key[(High&Fit)|(Ap&Bp)]Run.
- exact(Yddd input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor R B A C Order Key High Fit Run).
- exact(Ydde input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor R Bp Ap C Order Key Run).
Qed.
End QgL.

Module Qaj2.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qaz QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL Qaij Qcp Q1c Qaiw QeP Qbj.
Theorem Yddg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp addr:
YdR s bs pl rows n bo arr tx log builder msg fence first ->Yd5 s bs tx addr ->Yo s hp ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YdR t bs pl rows n bo arr tx log builder msg fence first/\Yd5 t bs tx addr.
Proof.
intros(R&Cache&Idx)Key Ptr G Dom Byte Keep.
pose proof R as(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(Pt:Yo t hp)by(unfold Yo;now rewrite G).
split.
- split;[apply(YVb s t bs pl rows n bo arr tx log builder msg fence first hp hp R Ptr Pt Al(conj(N.le_refl _)Lim));try assumption;now rewrite G|].
split;[exact(Ydbp s t hp hp tx _ Cache Ptr Pt(N.le_refl _)ltac:(lia)Dom Byte Keep)|exact(YddS s t bs pl rows n bo arr tx log builder msg fence first hp hp R Idx Ptr Pt(N.le_refl _)Dom Byte(fun a _=>Keep a))].
- destruct Key as[High|(A&B)];[now left|right].
assert(Carry:forall base off,w2n base+off+8<=w2n hp ->
(exists h item,Yo s h/\Yan s base off(Yx item) /\YaP s h item/\Yau item=20/\Y69 h item addr) ->
exists h item,Yo t h/\Yan t base off(Yx item) /\YaP t h item/\Yau item=20/\Y69 h item addr).
{ intros base off End(h&item&P& (D&Cell) &Row&Size&Pos);unfold Yo in P;rewrite Ptr in P;injection P as<-.
exists hp,item;split;[exact Pt|split;[split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[apply(Yep s t _ _ Row Dom Byte)|exact(conj Size Pos)].
intros b len a Seg[_ Top];pose proof Row as((Base&Wi&Str&Rep) &_).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&EndB);apply Keep;lia. }
exact(conj(Carry tx 8 ltac:(lia)A)(Carry bs 72 ltac:(lia)B)).
Qed.
End Qaj2.

Module Qaj3.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qnw.
Theorem Yddh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->
mapped s ->Ya s(strlit name)key ->evaluate(YdX(record_offset row)name,s)=(None,t) ->
forall k,List.In k YwR ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Yk9 s t _ name tx(Yx item)key(proj1 M)TG Slot K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
intros k InK;change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals(Yl s))k);rewrite Exit,<-Entry.
exact(proj1(YoS en fin hp ret Me Ptr Al Limit Body)k InK).
Qed.
End Qaj3.

Module Q9Q.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw.
Local Opaque guestAst Yi evaluate.
Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:=
(YZo s tx/\w2n Yz<=w2n key/\w2n key+20<=dimword 64) \/Y9z initial s tx key.
Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:Yl t=Yl s ->
account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof. intros E[(A&Hi&Fit)|H];[left;exact(conj(Y2f s t tx E A)(conj Hi Fit))|right;exact(YJY phase s t tx key E H)]. Qed.
Theorem account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdX 8 "addr",s)=(None,t) ->
R t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables[(A&Hi&Fit)|H]M Key Run.
- destruct(Ydbn s t bs pl rows n bo arr tx log builder msg fence first key Tables A Hi Fit M Key Run)as(Rt&At).
split;[exact Rt|intros _;left;auto].
- destruct(YdcP phase s t bs pl rows n bo arr tx log builder msg fence first key Tables H M Key Run)as(Rt&Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
End Q9Q.

Module Qaj4.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw.
Local Opaque guestAst Yi evaluate.
Import Qaj1 Q8I Q7L.
Theorem Yddi input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->
let buf:=YE bs in YdR ex bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->Yd5 ex bs tx target ->Yl mark=Yl ex ->Ya mark(strlit "addr")target ->
evaluate(YdX 8 "addr",mark)=(None,after) ->YfO after tx buf ->
reached(Yh guestFn_ext_code_of)ex(YmO(Yh guestFn_get_account_optional))after ->
evaluate(YmO(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->
YdR result bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor buf(Tables&C&Tx&Bx)Order Mode Entry Addr Mark Ca After Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct Mode as[(High&Fit)|(A&B)].
{ rename Tx into A,Bx into B.
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(Ydbn mark after bs pl rows n bo arr tx log builder msg fence first target(Ycl ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y2f ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra&Aa).
pose proof(Y6q mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycl ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Ynh ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc1 mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yx3 _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycl;[exact Hit|exact Ra]|exact(conj(Yi3 after result _ _ Hit Ca)(YdM after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycl after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Ydbn m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y2f after m tx Fm Aa)High Fit M2 K2 Write)as(Rz&Az).
pose proof(Y2e m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yi3 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc1 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Y6q m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(Ynh after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Yddc input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(Yn _ _ _ _ _ _ Site Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycl;[exact Final|exact Rf]|exact(conj(Yi3 last result _ _ Final Cf)(YdM last result _ _ Final Ifin))].
}
{
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(YdcP true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycl ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YJY true ex mark tx target Entry A)Mm Addr Mark)as(Ra&Aa).
pose proof(YdcM mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycl ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YDD ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc1 mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yx3 _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycl;[exact Hit|exact Ra]|exact(conj(Yi3 after result _ _ Hit Ca)(YdM after result _ _ Hit(conj(YddV false after tx target Aa)(YddW after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycl after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YdcP false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YJY false after m tx target Fm Aa)M2 K2 Write)as(Rz&Az).
pose proof(Y2e m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(Yi3 after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc1 m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(YdcM m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YDD after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(YddX input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(Yn _ _ _ _ _ _ Site Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycl;[exact Final|exact Rf]|exact(conj(Yi3 last result _ _ Final Cf)(YdM last result _ _ Final Ifin))].
}
Qed.
End Qaj4.

Module Qd8.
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
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL QY QZ QBl QGi Qhz Qgl Qad4 QpU QdH Qd4 Qap Qa6 Qag Qc0 Qbn Qe2 QbM QkW Qbz Qj7.
Definition YmJ(i:N):=i=24 \/i=32 \/i=40.
Lemma YiL {F}(s t:state 64 F)ev:
FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") ->
(forall i,YmJ i ->Yj t ev i=Yj s ev i) ->Yad s ev ->Yad t ev.
Proof.
intros Key Cells(fp&Ptr&Low&Len&Fit);exists fp;unfold Yaa;unfold Yj in Cells;rewrite Key,!Cells by(unfold YmJ;auto);exact(conj Ptr(conj Low(conj Len Fit))).
Qed.
Lemma Yen {F}(s t:state 64 F)ev:Yy t=Yy s ->Yad s ev ->Yad t ev.
Proof. intro E;apply YiL;[rewrite(f_equal snd E:globals t=globals s)|intros;unfold Yj;rewrite(f_equal fst E:memory t=memory s)];reflexivity. Qed.
Lemma Yddj {F}(s t:state 64 F)f args p ls rt ev r:
Ydr Y7C f=true ->mapped s ->YF s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
Yad s ev ->Yad t ev.
Proof.
intros Name M Ev Enter Run P.
destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*;pose proof(Ywf _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i[24;32;40] ->Yj t ev i=Yj s ev i).
{ intros i In;assert(Away:forall j,List.In j Y5y ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply Ydn in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(YBA p en ev _ _ _(proj1 M)Ev(YyU _ _ Globals) (Ywf _ _ Calls)Check Away)as Safe.
exact(YgR p en _(proj1 M)Safe(p,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Keys:forall k,List.In k(List.map strlit["scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof((proj1(forallb_forall _ _))placed_slot_keys k K)as Q;exact(Ybx k 5 f((proj1(forallb_forall _ _))Q f(Ymc _ _ Name))vs p ls rt L en t r(proj1 M)Run). }
apply(YiL s t ev);[apply Keys;cbn;auto|intros i I;apply Keep;destruct I as[->|[->| ->]];cbn;auto|exact P].
Qed.
Lemma Yddk {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->
evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Ev Run Flow P;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(Yj s ev 16)as[sp]eqn:Sp.
assert(Read:eval s(Yba(strlit "ev")16)=Some(ValWord sp))by(apply(YeI s ev 16 sp Ev);[apply(Ycf s ev 16 M Fr);[lia|reflexivity]|exact Sp]).
destruct(YEq s t ev sp rv Ev Read Run)as(Gl&_&Rest).
apply(YiL s t ev);[now rewrite Gl| |exact P].
intros i I;unfold Yj;apply Rest;intro Eq;apply Ydn in Eq;unfold YmJ in I;change(dimword 64)with 18446744073709551616 in*;intuition lia.
- exact(Yen s t ev(YOG s t tag ex(proj1 M)Run)P).
Qed.
Lemma Yddl {F}(s t:state 64 F)ev r:
mapped s ->YH ev ->YF s ev ->Ygq s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Ev Stack Width Run Flow P.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
assert(Off:forall i,YmJ i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;unfold YmJ in I;rewrite Yq by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,YmJ i ->YdD6 ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;unfold YmJ in I;apply Ydn in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YiL s t ev);[| |exact P].
{ refine(YbG _ _(Ybx _ 6) (Yh guestFn_stack_push)_ s t _(proj1 M)Run);vm_compute;reflexivity. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold Yj;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYb s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdDB s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
*destruct(YbUZ s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YO3 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End Qd8.

Module Qaj5.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qbj Q7w Qgr QaiZ QaI.
Theorem Yddm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
R s ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros buf R Tables Lo Floor M Buf Run a High.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Bound:w2n buf+64<=w2n Yz)by lia.
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YVb s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yo;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.

lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around);
assert(Rentry:R entry)by(eapply(Ycl en entry);[reflexivity|exact Re]);
pose proof(Ydbi entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz end.

lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycl z u);[unfold u;reflexivity|exact Rz]).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
rewrite Mem,(Ydbu u mid bs pl rows n bo arr tx log builder msg fence first code_row "k" buf Ru Member Mu Key Write a High).
change(memory z a=memory s a);rewrite(Around a ltac:(right;lia));exact(f_equal(fun pair=>fst pair a)Before).
Qed.
Import Qap Qd8.
End Qaj5.

Module Qaj6.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw.
Local Opaque guestAst Yi evaluate.
Import Q9Q Qaj4 Qaj5 Q5P Qd8 QbM Qd4 Qap QlN.
Example ext_keeps_frame_pointer:keeps_key YXk Yb6B(Yh guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
End Qaj6.

Module Qaj7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Local Opaque Yi evaluate.

Definition normal_or_return(r:option(result 64)) :=
match r with None|Some(panSem.Return _)=>True|_=>False end.

Import Qay.
Theorem Yddn {F}(s t:state 64 F)sp v:
code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
evaluate(Yh guestFn_rlp_validate_items,s)=(Some(panSem.Return v),t) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp).
Proof.
intros C Ptr E.
unfold Yh in E;cbn[guestFn_rlp_validate_items body]in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite C in L.
destruct(mark_result pc ls rt s z sp mark L Ptr Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(zero&y& [= <-] &Body& ->).
match type of Body with evaluate(Seq ?handler _,?entry)=_=>set(start:=entry)in*;set(h:=handler)in*end.
assert(No:forall(a b:state 64 F)v,evaluate(h,a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct(YaCt _ _ _ _ _ _ a b _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(Ydq _ _ _ _ _ No Body)as(middle&Hand&Tail).
destruct(YaCt _ _ _ _ _ _ start middle _ Hand I)as(vs&body0&ls0&sh&result0&parsed&A&L0&Run&_& ->).
assert(Cp:code parsed=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
assert(NoR:forall(a b:state 64 F)v,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct(YbC _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(Ydq _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbC _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya start(strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
cbn[extra.OPT_MMAP eval set_locals locals]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_locals code]in Look;rewrite Cp in Look.
destruct(YaCu _ _ _ _ _ _ _ Look Ran)as[G Mem].
pose proof(Ypb _ _ _ Finish)as Final. subst y.
change(FLOOKUP(globals done0)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qaj7.

Module QJ8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbK QT Qah Qdo QQ Qaj7 QN.

Local Opaque evaluate Yi.

Definition scratch_key:=strlit "scratch_ptr".
Definition YlB(sp:word 64)(g:fmap mlstring(panSem.v 64)):=FLOOKUP g scratch_key=Some(ValWord sp).
Lemma YTK sp g k v:YaD5 Global k=true ->YlB sp g ->YlB sp(g|+ (k,v)).
Proof. intros Ok V;apply bool_decide_spec in Ok;unfold YlB,scratch_key in*;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||tauto. Qed.
Definition Yddo:=List.map strlit["acct_empty";"acct_new";"alloc";"get_code";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_fail";"rlp_item_header";"rlp_item_total_unchecked";"rlp_read_length";"scratch_mark";"sk_make";"trap_with";"trie_lookup";"trie_walk";"ws_account_leaf";"ws_get_code"].
Definition Yddp f:=existsb(fun g=>bool_decide(f=g))Yddo.
Example scratch_pure_closed:forallb(Qah.entry_ok scratch_key Yddp)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yddq f:=bool_decide(f=strlit "rlp_validate_items") ||Yddp f.
Lemma Yddr {F} sp:@Yso(YlB sp)F Yddq.
Proof.
intros f Q vs pc ls sh L s t v M S E;unfold Yddq in Q;apply orb_true_iff in Q as[V|Pure].
- apply bool_decide_spec in V;subst f.
assert(Fn:FLOOKUP Yi(strlit "rlp_validate_items")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_validate_items,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yddn(set_locals ls s)t sp v(proj1 M)S E).
- destruct(FLOOKUP Yi f)as[[args[b shape]]|]eqn:Decl;unfold lookup_code in L;rewrite Decl in L;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
unfold YlB in*;rewrite(Yap _ _ scratch_pure_closed(_,set_locals ls s)(proj1 M)(Yaz1 _ _ _ _ _ _ scratch_pure_closed Decl Pure)_ _ E);exact S.
Qed.
Definition Ydds:=List.map strlit["rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_list_to_slices"].
Definition Yddt:=Eval vm_compute in fold_left Yqa Ydds Yddq.
Lemma Yddu {F} sp:@Yso(YlB sp)F Yddt.
Proof. exact(Yoz Yqa(@Yso(YlB sp)F) (@YCx(YlB sp)(YTK sp)F)Ydds Yddq(Yddr sp)). Qed.
End QJ8.

Module Qaj8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN Qae Qaw QQ QJ QG Qaa QaT Qql Qu9 QgN Qax QqD QuX Qao QbN QfQ QeS Qad Qaf QbX Qcs QT QbE QU QiY QfM.
Open Scope N_scope.
Local Opaque evaluate.
Import QxK QAO QFJ QAq QjD Qbl Qay QaZ Qo9 Qdt Qbu Qam QaK QaP QaO.
Import asm.
Import lemmas.
Import panLang.
Import QZ QAO QaCv Qyp QaMj QrC QaMi Qwe Qkw QqE QaU Qbq QaO Qav Qo9 Qbw.
Example mpt_fail_safe:safe_caught_callee 4(strlit "mpt_fail")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Import QJ8 QaMk Qdo QbK Qay QaZ.
Lemma Yddv {F}(s t:state 64 F)sp r:
mapped s ->YlB sp(globals s) ->evaluate(YcNz,s)=(r,t) ->YaW r ->
r=None/\YlB sp(globals t).
Proof.
intros M Ptr E Flow;pose proof(proj1 M)as C.
unfold YcNz,Yafm in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as<- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|contradiction].
split;[reflexivity|rewrite C in L;exact(Yddu sp(strlit "rlp_decode_fully")eq_refl vs b ls sh L(dec_clock s)z v M Ptr Body)].
- destruct(bool_decide _)in E.
+destruct(FLOOKUP _ _)in E;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
exfalso;eapply YcO8;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
+injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(YcO5 15 _
((proj1(forallb_forall _ _))decoder_rlp_errors _(or_introl eq_refl))_ _ _ _ L(set_locals ls(dec_clock s))z _ C Body).
Qed.
Example decoder_tail_scratch_check:arena_check Yddt account_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yddw {F}(s t:state 64 F)sp v:
mapped s ->YlB sp(globals s) ->evaluate(decoder_body,s)=(Some(panSem.Return v),t) ->YlB sp(globals t).
Proof.
intros M Ptr E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&_&E1& ->).
destruct(returned_decl _ _ _ _ _ _ _ E1)as(y&z&_&E2& ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(en:=st)in*end.
change(evaluate(Seq YcNz account_tail,en)=(Some(panSem.Return v),z))in E2.
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;rewrite fix_clock_evaluate in E2.
destruct(evaluate(YcNz,en))as[[r|]mid]eqn:Call.
- injection E2 as -> <-;destruct(Yddv en mid sp _ M Ptr Call Logic.I)as[Bad _];discriminate Bad.
- destruct(Yddv en mid sp _ M Ptr Call Logic.I)as[_ V].
exact(YpB _(YTK sp)_(Yddu sp)_ decoder_tail_scratch_check mid z _(YQ _ _ _ _ Call M)V E2 Logic.I).
Qed.
End Qaj8.

Module QQ4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbK QT Qyp Qaj8 Qdo QQ QJ8 QN.

Local Opaque evaluate Yi.

Definition Yddx f:=bool_decide(f=strlit "decode_account_from_leaf") ||Yddp f.
Lemma Yddy {F} sp:@Yso(YlB sp)F Yddx.
Proof.
intros f Q vs pc ls sh L s t v M S E;unfold Yddx in Q;apply orb_true_iff in Q as[D|Pure].
- apply bool_decide_spec in D;subst f.
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(decoder_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Yddw(set_locals ls s)t sp v M S E).
- exact(Yddr sp f(proj2(orb_true_iff _ _)(or_intror Pure))vs pc ls sh L s t v M S E).
Qed.
Definition Yddz:=List.map strlit["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account"].
Definition Yde0:=Eval vm_compute in fold_left Yqa Yddz Yddx.
Example ext_scratch_check:arena_check Yde0(Yh guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yde1 {F}(s t:state 64 F)sp v:
mapped s ->YlB sp(globals s) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return v),t) ->YlB sp(globals t).
Proof.
intros M Sp Run.
pose proof(Yoz Yqa(@Yso(YlB sp)F) (@YCx(YlB sp)(YTK sp)F)Yddz Yddx(Yddy sp))as Env.
exact(YpB _(YTK sp)_ Env _ ext_scratch_check s t _ M Sp Run Logic.I).
Qed.
End QQ4.

Module Qaj9.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw.
Local Opaque guestAst Yi evaluate.
Import Q9Q Qaj4 Qaj5 Q5P Qd8 QbM Qd4 Qap QlN Qaj6 QQ4 QJ8 Qcg QbF QaF Qk4.
Definition Yde2 f:=Yddp f||existsb(fun g=>bool_decide(f=g))(List.map strlit["_rlp_validate_items_body";"decode_account_from_leaf";"ext_code_of";"get_account";"get_account_optional";"get_pre_state_account_optional";"rlp_decode_fully";"rlp_item";"rlp_item_total";"rlp_list_count";"rlp_list_to_slices";"rlp_validate_items";"scratch_alloc";"scratch_release";"ws_get_account_optional"]).
Definition live_keys:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Example ext_live_keys:forallb(fun k=>forallb(Qah.entry_ok k Yde2)(functions guestAst) &&keeps_key k Yde2(Yh guestFn_ext_code_of))live_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yde3 {F}(s t:state 64 F)ev rec v:
mapped s ->Ya3 s ev rec ->child_arena s rec ->
(forall i,i<280 ->Yj t ev i=Yj s ev i) ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return v),t) ->Ya3 t ev rec/\child_arena t rec.
Proof.
intros M(Active&Cont& (w&Empty) &base&height&cap&fp&top&B&H&C&Hc&Cf&Bl&Br&Top&Fp&Low&Ord&Bound) (fp' &sp' &Fp' &Sp' &Fit)Fields Run.
assert(G:forall k,List.In k live_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))ext_live_keys k In)as Checks;apply andb_true_iff in Checks as[Closed Check];exact(Yap _ _ Closed(_,s)(proj1 M)Check _ _ Run). }
assert(Pt:FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top))by(exact(Yde1 s t top v M Top Run)).
rewrite Top in Sp';injection Sp' as<-.
assert(Ft:FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite G;[exact Fp|unfold live_keys;cbn[List.In List.map];tauto]).
rewrite Fp in Fp';injection Fp' as<-.
split;[|exists fp,top;auto].
unfold Ya3,YF;split;[rewrite G;[exact Active|left;reflexivity]|split;[rewrite G;[exact Cont|right;left;reflexivity]|split]].
- exists w;rewrite G;[exact Empty|right;right;left;reflexivity].
- exists base,height,cap,fp,top;rewrite !Fields by lia;repeat split;tauto.
Qed.
End Qaj9.

Module QajA.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QaA Qa8 QcW QIl Qaq QhE Qun Qgr QwC QFG Qb8 Q6i Qap Qbz Qbh QaI Q7w QXy.
Theorem Yde4 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret floor child account storage:
let buf:=YE bs in mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YH child ->YeT s floor child account storage ->Ybg s child msg ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->exists top,YeT t top child account storage.
Proof.
intros buf M G Buf Lo Floor Fr Rows Links Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- exists floor;exact(child_rows_data s t floor child account storage(f_equal fst Data)Dom Byte Rows).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(YQ2 s en bs pl rows n bo arr tx log builder msg fence first G Before De Be)as Ge0.
pose proof(child_rows_data s en floor child account storage(f_equal fst Before)De Be Rows)as Re.
pose proof(Ynu s en child msg(f_equal fst Before)Links)as Le.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);
destruct(YdD3 entry z bs pl rows n bo arr tx log builder msg fence first child floor account storage(Ycl en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ge0)(Yit en entry _ _ _ _ eq_refl Re)Le Fr(conj Lo Floor)(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Rz&Lz);
pose proof(Ydbi entry z bs pl rows n bo arr tx log builder msg fence first(Ycl en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ge0)Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(Ycl z u bs pl rows n bo arr tx log builder msg fence first eq_refl Gz0)as Runtime.
pose proof(Yit z u _ _ _ _ eq_refl Rz)as Ru.
destruct(YEl u bs pl rows n bo arr tx log builder msg fence first child floor account storage Runtime Ru(proj1 Lz)(proj2 Lz))as(h&H&Al&Lim&R).
pose proof(YdCu u mid bs pl rows n bo arr tx log builder msg fence first h child account storage(Build_record_table 40 52 56 8)buf "k" Mu Runtime H Fr R(proj1 Lz)(proj2 Lz)ltac:(cbn;tauto)Key Write)as Rm.
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
exists h;apply(child_rows_data mid t h child account storage Mem);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Rm].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End QajA.

Module QajB.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qoh QaA.
Theorem Yde5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->
mapped s ->Ya s(strlit name)key ->evaluate(YdX(record_offset row)name,s)=(None,t) ->
forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->
YB b len a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Yk9 s t _ name tx(Yx item)key(proj1 M)TG Slot K Run)
as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybe en hp item).
{ pose proof(YkD s en hp hp _ _ Group(N.le_refl _)
(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)
(fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bound b len Own)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Ykj en fin hp item key(n2w 1)ret Re Ptr Limit Me T Key V Body b len a Low Size End(proj1(Yfg _ _)Apart b len Own)Cell).
Qed.
End QajB.

Module QajC.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QaA Qa8 QcW QIl Qaq QhE Qun Qgr QwC QFG Qb8 Q6i Qap Qbz Qbh QaI Q7w QXy Qas QlS Qcp Qa5 Qfi QaiZ QajB.
Lemma YWL {F}(s:state 64 F)hp next r:
YaP s hp r ->w2n hp<=w2n next ->YaP s next r.
Proof.
intros((Base&Wi&Str&Rep) &Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Wi|split;[exact Str|]]].
exact(Yly s s hp next _ _ _(table_lanes r)_ Rep Le Wi eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma Yde6 {F}(s:state 64 F)hp next child a b:
YeT s hp child a b ->w2n hp<=w2n next ->YeT s next child a b.
Proof.
intros(A&B&Wa&Wb&Ra&Rb&Sep)Le.
exact(conj A(conj B(conj Wa(conj Wb(conj(YWL s hp next a Ra Le)(conj(YWL s hp next b Rb Le)Sep)))))).
Qed.
Lemma Yde7 {F}(s t:state 64 F)child msg(fence first:word 64):
YH child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
(forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->
Ybg s child msg ->Ybg t child msg.
Proof.
intros(Hi&Fit&Al)Lo End Above Below Links.
assert(C:forall i,i<280 ->Yaa(memory t)child i=Yaa(memory s)child i).
{ intros i Small;unfold Yaa;f_equal;apply Above;rewrite Yq by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->Yaa(memory t)msg i=Yaa(memory s)msg i).
{ intros i Small;unfold Yaa;f_equal;apply Below;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
unfold Ybg in*;rewrite !C,!B by lia;exact Links.
Qed.
Theorem Yde8 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key child:
Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->
evaluate(YdX(record_offset row)name,s)=(None,t) ->YH child ->Ybg s child msg ->Ybg t child msg.
Proof.
intros R Member M Key Run Fr Links;pose proof R as(h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_).
apply(Yde7 s t child msg fence first Fr Fence Msg);[| |exact Links].
- exact(Ydbu s t bs pl rows n bo arr tx log builder msg fence first row name key R Member M Key Run).
- intros a Lo End;exact(Yde5 s t bs pl rows n bo arr tx log builder msg fence first row name key R Member M Key Run fence(w2n first-w2n fence)a(or_intror(conj eq_refl eq_refl))ltac:(unfold YB;lia)).
Qed.
End QajC.

Module QajD.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw.
Local Opaque guestAst Yi evaluate.
Import Q9Q Qaj4 Qaj5 Q5P QhE Qb8 QajA QajC QwC Qbz Qap QYU Qun.
Lemma ordered_region_links {F}(s t:state 64 F)child msg(fence first:word 64):
YH child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->
(forall a,w2n child<=w2n a ->memory t a=memory s a) ->
(forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->
Ybg s child msg ->Ybg t child msg.
Proof.
intros(Hi&Fit&Al)Lo End Above Below Links.
assert(C:forall i,i<280 ->Yaa(memory t)child i=Yaa(memory s)child i).
{ intros i Small;unfold Yaa;f_equal;apply Above;rewrite Yq by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->Yaa(memory t)msg i=Yaa(memory s)msg i).
{ intros i Small;unfold Yaa;f_equal;apply Below;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
unfold Ybg in*;rewrite !C,!B by lia;exact Links.
Qed.
End QajD.

Module QajE.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL QaiZ Qaj3 Qnw.
Local Opaque guestAst Yi evaluate.
Import Q9Q Qaj4 Qaj5 Q5P Qd8 QbM Qd4 QlN Qaj9 Qaj6 QQ4 Qcg Qk4 Qpa Qk3 QdH QhE QajD Qbz Qap.
Definition ordered_message_handles {F}(s:state 64 F)(bs msg:word 64):=
w2n bs<=w2n(Yaa(memory s)msg 152) /\w2n bs<=w2n(Yaa(memory s)msg 160).
End QajE.

Module QajF.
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
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM Qte Qacx QSK Qacz QuD Qadi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbM Qd8 QlN Qadj Qadk.
Theorem Yde9 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first value ret:
YH ev ->YH root ->mapped s ->
let tab:=Yaa(memory s)ev 168 in
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
Yd6 s tab ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n Yz<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0&fp&top&Ptr&Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B))Zero Tab Val Run.
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yx a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word tab)by(unfold tab;rewrite Av;apply Ybp).
pose proof(YdFj s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)tab value ret Tables(or_introl eq_refl)Field M Tab Zero Val Run)as(New&Regions&High).

exact High.
Qed.
Theorem YdeA {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
YH ev ->YH root ->mapped s ->
let tab:=Yaa(memory s)ev 168 in
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
YdFl s tab ->YdGG s tab key ->w2n key+20<=dimword 64 ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n Yz<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B))Space HighKey Fit Tab K V Run.
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yx a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word(Yx a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybp).
rewrite<-Addr in Space,Tab.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
assert(Sep:YzG(Yx a)(array_order(table_arrays_at a))(YcZ(table_arrays_at a))key(Yau a)).
{ destruct HighKey as[HighKey|Rel].
2:{ rewrite<-Addr in Rel. destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
destruct Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Yaa in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia). now rewrite Wa. }
left;unfold YbYx;change(w2n(array_order(table_arrays_at a))+(YcZ(table_arrays_at a)+1)*8<=w2n hp)in End;change(w2n hp<=scratchStart)in Limit;lia. }
rewrite<-Wa in Fit;pose proof(YdCp s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
assert(High:forall addr,w2n Yz<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YB;lia].
apply(proj1(Yfg(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcA s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }

exact High.
Qed.
Theorem YdeB {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:
YH ev ->YH root ->mapped s ->
let tab:=Yaa(memory s)ev 168 in
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
YwZ s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n Yz<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B)) (start&Start&Rel)Tab K V Run.
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yx a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word(Yx a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybp).
rewrite<-Addr in Tab,Rel;unfold Yo in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Yaa in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
destruct(YdGA s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep&Fit).
pose proof(YdCp s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n Yz<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YB;lia].
apply(proj1(Yfg(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcA s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }

exact High.
Qed.
End QajF.

Module QajG.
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
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qbo QaB QgB Qii QaH Qak QadZ QDr Qadj Qadk Qada Q9G QbM Qd8 QajF Qae.
Theorem YdeC {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:
YH child ->YH root ->mapped s ->
YfR s child rec root bs pl rows n bo arr tx log builder msg fence first ->
YdGI s child ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
forall addr,w2n Yz<=w2n addr ->memory t addr=memory s addr.
Proof.
intros Fr Root M Live Empty Run.
set(tab:=Yaa(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycf s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybp s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:YfR en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(YnL s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
assert(Post:forall addr,w2n Yz<=w2n addr ->memory fin addr=memory en addr).
{ destruct Empty as[Z|[(Space&addr&Addr&High&Fit)|(addr&Addr&Relative)]].
- exact(Yde9 en fin child rec root bs pl rows n bo arr tx log builder msg fence first(Word(n2w 1))rv Fr Root M At Z eq_refl eq_refl SetCall).
- unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
exact(YdeA en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M At Space High Fit eq_refl eq_refl eq_refl SetCall).
- unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
exact(YdeB en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M At Relative eq_refl eq_refl eq_refl SetCall). }
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
intros addr High;rewrite(f_equal(@memory _ _)FrT:memory t=memory fin);exact(Post addr High).
Qed.
End QajG.

Module QajH.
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
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qbo QaB QgB Qii QaH Qak QadZ QDr Qadj Qadk Qada Q9G QbM Qd8 QajG QlN Qae.
Theorem YdeD {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:
YH child ->YH root ->mapped s ->
YfR s child rec root bs pl rows n bo arr tx log builder msg fence first ->
YdGI s child ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yad s child ->Yad t child.
Proof.
intros Fr Root M Live Key Run;apply(YiL s t child).
- exact(Yb6C(Yh guestFn_warm_address)s t _(proj1 M)ltac:(vm_compute;reflexivity)Run).
- intros j I;unfold Yj;apply(YdeC s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Key Run).
destruct Fr as(Low&Roof&_);change(scratchStart<=w2n(child+n2w j)%w);change(w2n child+280<=2965299200)in Roof;unfold YmJ in I;rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End QajH.

Module QajI.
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
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QYd QajH Qd8 QbM QkF.
Lemma YdeE {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->YH ev ->YH root ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->Ya s(strlit "code_address")key ->YwZ s(Yaa(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Root P Live Word Key E Buf;destruct(Yc1 s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y6u s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
apply(Yen z t ev(f_equal(@Yy _)Frame)).
apply(YdeD en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M);[exact(YnL s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)|right;right;exists key;auto|exact Run|exact Buf].
Qed.
Theorem YdeF {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
P s ->YdGg s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->
evaluate(YSS,s)=(None,t) ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E Buf.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;exact Buf.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdGi s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
assert(Bm:Yad mid ev).
{ destruct(Yc1 s mid None _ _ C)as(p&ls&rt&rv&z&Enter&Call&Frame&_).
apply(Yen z mid ev(f_equal(@Yy _)Frame)).
exact(Yddj s z(strlit "charge_gas")_ p ls rt ev _ eq_refl M(proj1(proj1(proj2(proj2 Live))))Enter Call Buf). }
refine(YdeE mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YQ _ _ _ _ C M)Fr Root Pm _ At E Bm).
unfold Ya;now rewrite L.
Qed.
End QajI.

Module Qpm.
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
Import Qnr QlJ Qd8 QbM Qcg.
Definition YiG {F}(s:state 64 F)ev rec:=Ya3 s ev rec/\Yad s ev.
Lemma Ysm {F}(s t:state 64 F)ev rec:Yy t=Yy s ->YiG s ev rec ->YiG t ev rec.
Proof. intros E(S&B);split;[exact(YhZ s t ev rec E S)|exact(Yen s t ev E B)]. Qed.
Theorem Ysl {F}p(s t:state 64 F)ev rec fuel r:
Yef(effect_function YcH fuel)p=true ->mapped s ->YH ev ->
YiG s ev rec ->evaluate(p,s)=(r,t) ->YaW r ->YiG t ev rec.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>YiG x ev rec).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(Ysm x y ev rec E)).
refine(Yup p s P Transport _(YoW p s P Transport YcH _ M fuel)M p Static s r t(reached_root _ _)Live Run Flow).
- intros site f args Check Here x body ls rt o z Visit((Ex&Cur&Empty&Sx) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key YdAI ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YA3 f Check))as K.
exact(Ybx key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\Ybh z).
{ split;[unfold YF;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w&Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Ygq z ev ->Yad z ev ->P z)by(intros St Buf;split;[unfold Ya3;tauto|exact Buf]).
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+apply Finish;[exact(YdAc x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(Yddj x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(YdAb(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(Yddk(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yen x _ ev eq_refl Gx))].
+apply bool_decide_spec in Push;subst f;destruct(YCU x args body ls rt(proj1 Mx)Enter)as(-> &Width).
apply Finish;[exact(YdAa(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(Yddl(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yen x _ ev eq_refl Gx)).
Qed.
End Qpm.

Module QqT.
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
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qap QaG.
Local Opaque guestAst Yi evaluate.
Import QGe Qeh Q8d ProtectedGlobal Qah Qj3 Qaci QU Qab Qae Qad QAn QaA Qak QQ.
Import Parameters.

Import Qgy QbM Qbz QaAJ QaRJ QaJ Qa5B QaRI Qeh QdG.
Lemma YdeG {F}(s t:state 64 F)child rec ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YjL s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr").
Proof.
intros M Ev Cur Quiet Run.
destruct(Yayt _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\FLOOKUP(globals before)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr")).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(YdA9 s en z child(Some(panSem.Return v))M Ev Quiet Entry ltac:(discriminate)Body))as Same;injection Same as Mt Gt;rewrite Gt;split;[exact Cur|reflexivity].
- pose proof(YdA9 s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Quiet Entry ltac:(discriminate)Body)as Same.
destruct(Yhs handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
pose proof(eq_trans(f_equal(@Yy F)Hst)Same)as St;pose proof(f_equal snd St:globals st=globals s)as G.
assert(Cs:code st=Yi)by exact Hcode.
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite G.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite G.
destruct(YKF st u child rec rv Cs V R Hand)as(_&Cu&_).
assert(Key:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals st)(strlit "frame_mem_ptr")).
{ refine(YbG _ _(Ybx _ 5)Ymy _ st u _ Cs Hand);vm_compute;reflexivity. }
pose proof(f_equal(@Yy F)Res)as Fin;change(Yy before=Yy u)in Fin;injection Fin as Bm Bg;rewrite Bg;split;[exact Cu|rewrite Key,G;reflexivity]. }
destruct Pre as[R P];destruct(YJD _ _ _ _ R Tail)as(Gl&_);injection End as _ G;now rewrite G,Gl.
Qed.
Lemma YdeH {F}(s t:state 64 F)child rec ret:
mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH child ->w2n rec+104<=w2n child ->YjL s child ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yad s child ->Yad t child.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run P;destruct(YdAB s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_&Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold Yad,Yaa in*;rewrite !Fields by auto.
rewrite(YdeG s t child rec ret M Ev Cur Quiet Run);exact P.
Qed.
End QqT.

Module QDx.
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
Import QBo QdH Qad5 QdX Qcg.
Import lemmas.
Import Qpm Qd8 Qgy QbM QqT Qd3 QRR.
Lemma YdeI {F}(s t:state 64 F)ev rec err rv:
mapped s ->Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->
w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->
Yad s ev ->Yad t ev.
Proof.
intros M Empty Ev Cur Fr Gap Arg Run Buf.
destruct(exception_table_frame s t ev rec err rv M Empty Ev Cur Fr Gap Arg Run)as(_&Keep).
apply(YiL s t ev);[| |exact Buf].
- refine(YbG _ _(Ybx _ 5)Ymy _ s t _(proj1 M)Run);vm_compute;reflexivity.
- intros i I;unfold Yj;apply Keep;unfold YmJ in I;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[intros j J E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);cbn in J;intuition lia|
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
Lemma YM9 {F}(s t:state 64 F)ev rec:Yl t=Yl s ->YiG s ev rec ->YiG t ev rec.
Proof. intro E;apply Ysm;exact(f_equal(@Yy F)E). Qed.
Theorem YdeJ {F}(s t:state 64 F)ev rec op:
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
w2n rec+104<=w2n ev ->YiG s ev rec ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->YiG z ev rec) ->
evaluate(YA,s)=(None,t) ->YiG t ev rec.
Proof.
intros Fetch M Fr Gap G Transfer Call;set(en:=Ya0 s op)in*.
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(YM9 z(set_locals(locals s)z)ev rec eq_refl(Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YM9 z entry ev rec eq_refl Pre)as((Ez&Cz&Bz&Sz) &Gz).
destruct(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et&Ct&Bt&St).
apply(YM9 u t ev rec End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(YdeI entry u ev rec err v Mz Bz Ez Cz Fr Gap Arg Body Gz).
Qed.
Theorem YdeK {F}(s t:state 64 F)ev rec op fuel:
Yws YcH fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
w2n rec+104<=w2n ev ->YiG s ev rec ->
evaluate(YA,s)=(None,t) ->YiG t ev rec.
Proof.
intros Check Fetch M Fr Gap L Call;apply(YdeJ s t ev rec op Fetch M Fr Gap L);[|exact Call].
intros z r Run Flow;unfold Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
destruct(Yk4 _ _ _ Path(Ya0 s op)eq_refl)as(_&Eq&_);rewrite Eq in Run.
eapply(Ysl leaf(Ya0 s op)z ev rec fuel r Check M Fr(YM9 s(Ya0 s op)ev rec eq_refl L)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End QDx.

Module QGt.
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
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 QbB QDx Qpm QRR Qak.
Definition YFN {F}(s:state 64 F):=exists ev rec,YH ev/\w2n rec+104<=w2n ev/\YiG s ev rec.
Definition YdeL {F}(s:state 64 F)(op:word 8):=
Yws YcH 3(w2w op)=true \/(YdAY(w2w op)=true/\eval s(Yba(strlit "ev")16)=Some(ValWord(n2w 0))).
Lemma YdeM {F}(s t:state 64 F):Yl t=Yl s ->YFN s ->YFN t.
Proof. intros Eq(ev&rec&Fr&Gap&Stack);exists ev,rec;split;[exact Fr|split;[exact Gap|exact(YM9 s t ev rec Eq Stack)]]. Qed.
Lemma YdeN {F}(s t:state 64 F)(op:word 8):YdeL s op ->
eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YFN s ->
evaluate(YA,s)=(None,t) ->YFN t.
Proof.
intros Check Fetch M(ev&rec&Fr&Gap&Stack)Run;exists ev,rec;split;[exact Fr|split;[exact Gap|]].
destruct Check as[Static|(Pop&Empty)].
- exact(YdeK s t ev rec(w2w op)3 Static Fetch M Fr Gap Stack Run).
- apply(YdeJ s t ev rec(w2w op)Fetch M Fr Gap Stack);[|exact Run].
intros z r Body Flow;pose proof(proj2(YdAZ(Ya0 s(w2w op))z _ r Pop eq_refl(proj1 M)Empty Body))as Eq.
exact(YM9 s z ev rec Eq Stack).
Qed.
End QGt.

Module QajJ.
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
Import Qacq Q9F QaZ Qbf Qc0 Qbn Qad6 QdX QDx Qpm Qd8.
Lemma YdeO {F}(s t:state 64 F)ev rec a e dst r:
YH ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) ->
(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
YiG s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->
YiG t ev rec.
Proof.
intros Fr Low High A Width((V&C&B&Stack) &G)E.
destruct(YLh a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yj in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite Yq by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YiL s t ev);[now rewrite Gl| |exact G].
intros off I;unfold Yj;apply Keep;right;unfold YmJ in I;rewrite Yq by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YdeP {F}(s t:state 64 F)ev rec i j sp rv:
mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
YiG s ev rec ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
YiG t ev rec.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev&_&_&St) &_);pose proof St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
assert(Rd:forall k v,List.In k[8;16] ->Yj s ev k=panSem.Word v ->eval s(Yba(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(YeI s ev k v Ev);[apply(Ycf s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Yba(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Yba(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Yba(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdCR(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdCT s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdCS base sp i);set(pb:=YdCS base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdCR(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdCT s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcRf _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcRf _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcO _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(YcO _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdCU base sp i cap ev Gap Size Li)as(LoA&HiA);destruct(YdCU base sp j cap ev Gap Size Lj)as(LoB&HiB).
pose proof(YdeO s6 u ev rec _ _ pa None Fr ltac:(unfold pa;lia)HiA A ltac:(intros v H;rewrite VB in H;injection H as<-;exact WidthB) (YM9 s s6 ev rec eq_refl Live)WriteA)as Lu.
destruct(Ybj _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YdeO u z ev rec _ _ pb None Fr ltac:(unfold pb;lia)HiB B ltac:(intros v H;rewrite VA in H;injection H as<-;exact WidthA)Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-;eapply(YM9 z);[reflexivity|exact Lz]|discriminate End].
Qed.
End QajJ.

Module Q2u.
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
Import Qad8 QDx Qpm QajJ QQ8 QGt.
Lemma YdeQ {F}(s t:state 64 F)ev rec item sp r:
mapped s ->YH ev ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->
YiG s ev rec ->evaluate(swap_call,s)=(r,t) ->YaW r ->
YiG t ev rec.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YM9 u(set_locals(locals s)u)ev rec eq_refl);exact(YdeP en u ev rec(n2w 0)item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(YM9 s en ev rec eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YdeR {F}(s t:state 64 F)ev rec item r:
mapped s ->YH ev ->Ya s(strlit "item")item ->
YiG s ev rec ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yaf r ->
YiG t ev rec.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ysl _ s x ev rec 1 _(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(Ysl _ s x ev rec 1 _(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YQ _ _ _ _ Charge M)as Mx.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(YhE _ _ _ _ Charge);exact Item).
assert(H:eval x(Yba(strlit "ev")16)=Some(ValWord sp))by(apply(YeI x ev _ _ V);[apply(Ycf x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Yba(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(YM9 x(empty_locals x)ev rec eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(YdeQ x u ev rec item sp _ Mx Fr It Height Test Lx Swap Flow).
*pose proof(YdeQ x u ev rec item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(Ysl swap_end u t ev rec 1 r eq_refl(YQ _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem YdeS {F} b(s t:state 64 F)ev rec r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->
YiG s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
YiG t ev rec.
Proof.
intros Range O M Fr Live Run Good;pose proof(YdCY b Range)as L.
unfold QQ8.routed_leaf in L;destruct(Ygc _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yk4 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdCa(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdCa;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdCc b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdCd b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YdeR en u ev rec _ result M Fr A Live Body G)as Lu.
exact(Ysm u t ev rec End Lu).
Qed.
End Q2u.

Module QajK.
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
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ.


Import QdX QdH Qbj Qrn QaI QhE Qb8 Qd8 Qpm.
Theorem YdeT {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
YiG s ev rec ->evaluate(YPn,s)=(r,t) ->Yaf r ->YiG t ev rec.
Proof.
intros M Fr Arg Size Hp Hi Live Run Good;pose proof Live as((V&C&B&Stack) &G).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\
w2n hp+32<=w2n Yz/\evaluate(Y2Z,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCN s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCP s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)(w2n nbytes) /\evaluate(YQu,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCO x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCQ x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with scratchStart in Fit;lia. }
assert(Lu:YiG u ev rec).
{ split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
apply(YiL s u ev);[now rewrite Gl|intros i I;apply Upper;unfold YmJ in I;intuition lia|exact G]. }
pose proof(Ysl YQu u z ev rec 2 r immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
exact(Ysm z t ev rec(eq_trans End Last)Lz).
Qed.
End QajK.

Module Q2I.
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
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qa1 Qgw QXS Q0Q Q1a QGQ QajK QDx Qpm.
Lemma YdeU {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
YiG s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->
YiG t ev rec.
Proof.
intros M Fr Arg Size Hp Hi Live Run Good;rewrite(YbVB s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YPn,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(Ysl(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Good).
- pose proof(Ysl(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(YhE s u _ _ E);exact Arg).
assert(Hu:FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp)).
{ rewrite(YbG(strlit "heap_ptr")_(Ybx _ 4) (push_charge nbytes)eq_refl s u None(proj1 M)E);exact Hp. }
exact(YdeT u t ev rec hp nbytes r(YQ _ _ _ _ E M)Fr A Size Hu Hi Lu Run Good).
Qed.
Theorem YdeV {F} b(s t:state 64 F)ev rec hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
YiG s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
YiG t ev rec.
Proof.
intros Range O M Fr Hp Hi Live Run Good;pose proof(YbtH b Range)as L.
unfold routed_leaf in L;destruct(Ygc _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yk4 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtK b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybtd b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(YdeU en u ev rec hp _ result M Fr A Size Hp Hi(YM9 s en ev rec eq_refl Live)Body G)as Lu.
exact(Ysm u t ev rec End Lu).
Qed.
End Q2I.

Module QVk.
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
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 QbB QDx Qpm QRR Qak QGt Q2u Q2I Qae.
Definition YdeW {F}(s:state 64 F):=exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yz.
End QVk.

Module QajL.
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
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM Qte Qacx QSK Qacz QuD Qadi Qbp Qrn Qbf QaB Qadm Qabw Qo0 Qbc QdI Qbo Qap Qado QVk QbM Qd8.
Lemma YdeX {F}(s t:state 64 F)name src rest ret:
mapped s ->YdeW s ->
evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists u last,mapped u/\(forall addr,w2n Yz<=w2n addr ->memory u addr=memory s addr) /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k) /\evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M(hp&Ptr&Ceiling)Run.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdT en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in H;unfold Yo in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yab hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaD(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YQ _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yab hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yo u stop)by(unfold Yo;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
exists u,last;split;[exact(YQ _ _ _ _ Copy Mb)|split;[|split;[exact Keys|split;[exact Tail|now rewrite Exit]]]].
intros addr Above;rewrite(Kept addr);[exact(f_equal(fun m=>m addr)Mem)|right].
change(w2n stop<=scratchStart)in Limit;change(scratchStart<=w2n addr)in Above;lia.
Qed.
End QajL.

Module QajM.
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
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM Qte Qacx QSK Qacz QuD Qadi Qbp Qrn QaB Qadm Qabw Qo0 Qbc QdI Qbo Qap Qbg Qado Qbf QEN Qadp QEs Qadj QVk QbM Qd8 QajL.
Theorem YdeY {F}(s t:state 64 F)(P:state 64 F->Prop)ret:
(forall x y, (forall a,w2n Yz<=w2n a ->memory y a=memory x a) -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->P x ->P y) ->
mapped s ->evaluate(YiM,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z/\YdeW z) ->P t.
Proof.
intros Frame M Run Code.
assert(Same:forall x y:state 64 F,Yy y=Yy x ->P x ->P y)by(intros x y Eq;apply Frame;[intros;now rewrite(f_equal fst Eq:memory y=memory x)|intros;now rewrite(f_equal snd Eq:globals y=globals x)]).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdGV,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yao4 _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
destruct(Code b ls rt val z ltac:(exists vs;auto)Call)as(Bz&Hz).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdGW,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(YbQ 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YQ _ _ _ _ Validate Mm).
assert(Bg:P gate)by exact(Same z gate Ec Bz).
assert(Hg:YdeW gate)by(destruct Hz as(h&Hp&Hi);exists h;split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h));rewrite(f_equal snd Ec:globals y=globals mid);exact Hp|exact Hi]).
change(evaluate(Seq YRx YdGX,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YRx,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Same gate after(Ydk _(YbQ 12)YRx(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)Bg).
- pose proof(Ydk _(YbQ 12)YRx(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
assert(Ha:YdeW after)by(destruct Hg as(h&Hp&Hi);exists h;split;[rewrite(f_equal snd Data:globals after=globals gate);exact Hp|exact Hi]).
rewrite cost_buffer_shape in Decision;destruct(YdeX after fin(strlit "da")YdGZ YdGY ret(YQ _ _ _ _ Guard Mg)Ha Decision)as(u&out&Mu&High&Keys&Q&Eq).
assert(Bu:P u)by(exact(Frame after u High Keys(Same gate after Data Bg))).
apply(Same out fin(f_equal(@Yy _)Eq)).
exact(Same u out(Ydk _(YbQ 12)YdGY(proj2(proj2 delegation_readers))u out _(proj1 Mu)Q)Bu).
Qed.
End QajM.

Module QajN.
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
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM Qte Qacx QSK Qacz QuD Qadi Qbp Qrn QaB Qadm Qabw Qo0 Qbc QdI Qbo Qap Qbg Qado Qbf QEN Qadp QEs Qadj QVk QbM Qd8 QajM.
Theorem YdeZ {F}(s t:state 64 F)ev ret:
mapped s ->YH ev ->evaluate(YiM,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->Yad z ev/\YdeW z) ->Yad t ev.
Proof.
intros M Fr Run Code;apply(YdeY s t(fun u=>Yad u ev)ret);[|exact M|exact Run|exact Code].
intros x y High Keys;apply(YiL x y ev).
- apply Keys;discriminate.
- intros i I;unfold Yj;apply High;destruct Fr as(Low&Roof&_).
change(w2n ev+280<=2965299200)in Roof;unfold YmJ in I;change(scratchStart<=w2n(ev+n2w i)%w);rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End QajN.

Module QG8.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QgL Qaij Qcp.
Lemma YCC {F}(s t:state 64 F)bs tx addr:
Yd5 s bs tx addr ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Yd5 t bs tx addr.
Proof.
intros[High|(A&B)]Eq Dom Byte;[now left|right].
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as G.
assert(Carry:forall base off,(exists hp item,Yo s hp/\Yan s base off(Yx item) /\YaP s hp item/\Yau item=20/\Y69 hp item addr) ->
exists hp item,Yo t hp/\Yan t base off(Yx item) /\YaP t hp item/\Yau item=20/\Y69 hp item addr).
{ intros base off(h&item&P& (D&Cell) &R&Sz&Pos);exists h,item;split;[unfold Yo;now rewrite G|].
split;[split;[now rewrite Dom|unfold Yj in*;now rewrite Mem]|exact(conj(YhG s t _ _ Mem Dom Byte R)(conj Sz Pos))]. }
exact(conj(Carry tx 8 A)(Carry bs 72 B)).
Qed.
Definition Ydea {F}(s:state 64 F)bs tx ret:=
exists flag addr fee,ret=panSem.RStruct[ValWord(n2w flag);ValWord addr;ValWord(n2w fee)] /\Yd5 s bs tx addr.
Lemma Ydeb {F}(s t:state 64 F)bs tx ret:
Ydea s bs tx ret ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->Ydea t bs tx ret.
Proof. intros(flag&addr&fee&Val&Key)E D B;exists flag,addr,fee;exact(conj Val(YCC s t _ _ _ Key E D B)). Qed.
End QG8.

Module QajO.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD QSK Qcp QaA Q25 Q7w Qr2 QwP QM8 Qail Qaij QO4 QOs Qg6 QjI QeP.
Lemma Ydec {F}(s t:state 64 F)base off hp stop:
(exists h item,Yo s h/\Yan s base off(Yx item) /\YaP s h item/\Yau item=20) ->
Yo s hp ->Yo t stop ->aligned 3 hp ->w2n hp+20<=w2n stop ->w2n base+off+8<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
exists item,Yan t base off(Yx item) /\YaP t stop item/\Yau item=20/\Y69 stop item hp.
Proof.
intros(h&item&H& (D&Cell) &R&Width)Ptr Next Al End Room Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
pose proof R as((Base&W&Str&Rep) &_);pose proof Rep as(_&_&_&_&Roof&_).
exists item;split;[split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]|].
split;[apply(Yqr t hp stop item ltac:(lia));apply(Yep s t _ _ R Dom Byte)|].
- intros b len a Seg[L E];destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&Cap);apply Keep;lia.
- split;[exact Width|right;split;[exact Roof|split;[exact Al|now rewrite Width]]].
Qed.
Lemma Yded {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
YZo s tx ->YcG s bs ->Yo s hp ->Yo t stop ->aligned 3 hp ->w2n hp+20<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
Y9z true t tx hp/\YXn t bs hp.
Proof.
intros(h&old&fresh&warm&H&A&Lim&BsLo&TxLo&Fence&Msg&Hi&_)Acc Block Ptr Next Al End Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(Ydec s t tx 8 hp stop Acc Ptr Next Al End ltac:(lia)Dom Byte Keep)as(i&S&R&W&P).
destruct(Ydec s t bs 72 hp stop Block Ptr Next Al End ltac:(lia)Dom Byte Keep)as(j&Sj&Rj&Wj&Pj).
split;[exists stop,i;auto 8|exists stop,j;auto 8].
Qed.
End QajO.

Module QajP.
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
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM Qte Qacx QSK Qacz QuD Qadi Qbp Qrn Qbf QaB Qadm Qabw Qo0 Qbc QdI Qbo Qap.
Definition copy_twenty name(src:exp 64):prog 64:=
panLang.Call(Some(None,None))(strlit "memcpy")[Var Local name;src;panLang.Const(n2w 20)].
Definition alloc_copy_twenty name src rest:prog 64:=
DecCall name One(strlit "alloc")[panLang.Const(n2w 24)](Seq(copy_twenty name src)rest).
Lemma copy_twenty_frame {F}(s t:state 64 F)name src dst:
mapped s ->Ya s name dst ->w2n dst+20<=dimword 64 ->evaluate(copy_twenty name src,s)=(None,t) ->
locals t=locals s/\globals t=globals s/\YdH s t(w2n dst)20.
Proof.
intros M Key Room Run;destruct(Yc1 s t None _ _ Run)as(b&ls&rt&ret&z& (vs&Args&Look&_) &Body&Frame&Loc).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local name))with(FLOOKUP(locals s)name)in Args;rewrite Key in Args;destruct(eval s src)as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YW9 en z dst 20 ret eq_refl eq_refl ltac:(reflexivity)Room Body)as Cells;pose proof(YNx en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[change(globals(Yl t)=globals s);rewrite Frame;exact Globals|]].
intros q Away;change(memory(Yl t)q=memory s q);rewrite Frame;exact(Cells q Away).
Qed.
Import Qadn Qadj Qado QajO Qg6 QM8 QOs QO4 QgL Qaz Q1c Q7L QeI Qr2 Qbj.
Theorem Ydee {F}(s t:state 64 F)name src rest bs pl rows n bo arr tx log builder msg fence first ret:
YdR s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->
exists hp u last,Yo s hp/\Ya u name hp/\YdR u bs pl rows n bo arr tx log builder msg fence first/\Yd5 u bs tx hp/\
reached(alloc_copy_twenty name src rest)s rest u/\evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros(Tables&Cache&Acc&Block)M Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Ceiling&BsFit&TxFit&Fence&Msg&First&Rest).
unfold Yo in Ptr.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdT en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in H;unfold Yo in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yab hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaD(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YQ _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaS.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yab hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yo u stop)by(unfold Yo;rewrite BG,FLOOKUP_UPDATE;reflexivity).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
destruct(Yded s u bs pl rows n bo arr tx log builder msg fence first hp stop Tables Acc Block Ptr S Al ltac:(lia) (eq_trans D2 D1)(eq_trans B2 B1)ltac:(intros q Bound;rewrite(Kept q)by(left;exact Bound);exact(f_equal(fun m=>m q)Mem)))as(Au&Bu).
assert(Old:forall a,w2n a+8<=w2n hp ->memory u a=memory s a)by(intros q Bound;rewrite(Kept q)by(left;exact Bound);exact(f_equal(fun m=>m q)Mem)).
assert(Ru:Yam u bs pl rows n bo arr tx log builder msg fence first).
{ apply(YVb s u bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr S);[apply aligned_align| | | |exact(eq_trans D2 D1)|exact(eq_trans B2 B1)|exact Old].
- split;[lia|exact Limit].
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- rewrite BG,FLOOKUP_UPDATE;reflexivity. }
pose proof(Ydbp s u hp stop tx(YE bs)Cache Ptr S ltac:(lia)ltac:(lia) (eq_trans D2 D1)(eq_trans B2 B1)Old)as Cu.
exists hp,u,last;split;[exact Ptr|split;[unfold Ya;rewrite Names;exact K|split;[exact(conj Ru(conj Cu(conj(YddV true u tx hp Au)(YddW u bs hp Bu))))|split;[right;exact(conj Au Bu)|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]]]]].
Qed.
End QajP.

Module QajQ.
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
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qada Qacy QfB Q2O Qnw QzW QaI QjI Qae Qbj Qa5 Qdj QaH QdM Qte Qacx QSK Qacz QuD Qadi Qbp Qrn QaB Qadm Qabw Qo0 Qbc QdI Qbo Qap Qbg Qado Qbf QEN QEs Qadp QgL QG8 QajP.
Theorem Ydef {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first orig ret:
let P:=fun u=>YdR u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->Ya s(strlit "addr")orig ->w2n Yz<=w2n orig ->w2n orig+20<=dimword 64 ->
evaluate(YiM,s)=(Some(panSem.Return ret),t) ->
(forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->
P t/\Ydea t bs tx ret.
Proof.
intros P M Original High Fit Run Code.
assert(Transfer:forall x y:state 64 F,Yl y=Yl x ->P x/\Ydea x bs tx ret ->P y/\Ydea y bs tx ret).
{ intros x y E(Px&Key);split;[eapply Yim;[exact Px|exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]|exact(Ydeb x y _ _ _ Key(f_equal(@Yy _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))]. }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdGV,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yao4 _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Transfer last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdGW,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(YbQ 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
assert(Py:P y)by(exact(Yim z y _ _ _ _ _ _ _ _ _ _ _ _ Pz Ec D B)).
apply(Transfer fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YQ _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Yim y gate _ _ _ _ _ _ _ _ _ _ _ _ Py eq_refl eq_refl eq_refl)).
change(evaluate(Seq YRx YdGX,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YRx,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-.
pose proof(Ydk _(YbQ 12)YRx(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
pose proof(evaluate_invariants _ _ _ _ Guard)as(Dg&_&Bg&_).
split;[exact(Yim gate after _ _ _ _ _ _ _ _ _ _ _ _ Pg Data Dg Bg)|].
assert(Kg:Ya gate(strlit "addr")orig)by(unfold gate,mid,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Original).
change(evaluate(If(Cmp Equal(Var Local(strlit "v"))(panLang.Const(n2w 0)))(panLang.Return(YdGb 0(strlit "addr")0))panLang.Skip,gate)=(Some(panSem.Return ret),after))in Guard.
destruct(proj2(YdGd _ _ _ _ _ _ _ Guard)ret eq_refl)as(w&W&E).
unfold Ya in Kg;rewrite Kg in W;injection W as<-;exists 0,orig,0;split;[exact E|left;auto].
- pose proof(Ydk _(YbQ 12)YRx(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
pose proof(evaluate_invariants _ _ _ _ Guard)as(Dg&_&Bg&_).
pose proof(Yim gate after _ _ _ _ _ _ _ _ _ _ _ _ Pg Data Dg Bg)as Pa.
pose proof(YQ _ _ _ _ Guard Mg)as Ma.
rewrite cost_buffer_shape in Decision.
destruct(Ydee after fin(strlit "da")YdGZ YdGY bs pl rows n bo arr tx log builder msg fence first ret Pa Ma Decision)as(hp&u&out&Hp&Key&Pu&Ku&Site&Q&Eq).
apply(Transfer out fin Eq);pose proof(path_mapped _ _ _ _ Ma Site)as Mu.
pose proof(Ydk _(YbQ 12)YdGY(proj2(proj2 delegation_readers))u out _(proj1 Mu)Q)as EndData.
pose proof(evaluate_invariants _ _ _ _ Q)as(Dq&_&Bq&_).
split;[exact(Yim u out _ _ _ _ _ _ _ _ _ _ _ _ Pu EndData Dq Bq)|].
destruct(YdGf u out hp ret Key Q)as(fee&E);exists 1,hp,fee;exact(conj E(YCC u out _ _ _ Ku EndData Dq Bq)).
Qed.
End QajQ.

Module QajR.
Import QIl QPZ QaA QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM Qkc QfQ Qao Qcs Qcv Qdy Qcq Qf7 Qgg QcB Qcw Qj0.
Import alignment.
Import QgK QFb Qsm QiL QYc QOg QAn Qa8 Qxj QBs Qca Qx1 QgG Qbo QcW QSJ QIl Q7m Q5P Qf8 QYN QiW Qap QhE Qb8 Q7J Q8k QwC QYU Q6i Q7K Qun QaI Qbj Qaz Q1c QwP Qr2 Qgr QM8 QMe Qg6 QWF QOs QUm QO4 Q8I QeI Q7L Q8N Q8Y Q9c QXy QajQ QG8 QgL QEs.
Theorem Ydeg input ctxt s0 k sys s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YiM s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->
let P:=fun u=>YdR u bs pl rows n bo arr tx log builder msg fence first in
P s ->Yaj bs tx ->Ya s(strlit "addr")addr ->w2n Yz<=w2n addr ->w2n addr+20<=dimword 64 ->
evaluate(YiM,s)=(Some(panSem.Return ret),t) ->P t/\Ydea t bs tx ret.
Proof.
intros D start Sys Site U P Time Floor Ready Rs Order Arg High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
apply(Ydef s t bs pl rows n bo arr tx log builder msg fence first addr ret Ms Arg High Fit Run).
intros b ls rt val z Enter Call.
pose proof Enter as(vs&Args&Look&Tick);cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(u:=en)in*end.
assert(Reach:reached YiM s(Yh guestFn_ext_code_of)u).
{ change YiM with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdGV).
eapply reached_child;[constructor|eapply bound_run;exact Enter]. }
apply(Yddf input ctxt s0 k sys u z lower addr val bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Site Reach)U P Time Floor).
- exact(Yim s u _ _ _ _ _ _ _ _ _ _ _ _ Rs eq_refl eq_refl eq_refl).
- exact Order.
- reflexivity.
- left;auto.
- exact Call.
Qed.
End QajR.

Module QajS.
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
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6.
Lemma gas_keeps_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
YH ev ->YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
globals t=globals s ->
(forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->
YwZ s(Yaa(memory s)ev 168)key ->YwZ t(Yaa(memory t)ev 168)key.
Proof.
intros Fr(_&_&_& (Av&Sv) &a&b&Tables& (floor&Rows) &A&B)Gl Mem(hp&Hp&Rel).
destruct(YEl s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots& ((HL&NR&_) &_) &_).
assert(Tab:Yaa(memory s)ev 168=Yx a)by congruence.
assert(Hd:Yaa(memory t)ev 168=Yaa(memory s)ev 168).
{ unfold Yaa;rewrite Mem;[reflexivity|]. intros i[<-|[<-|[]]]E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Word:forall i,i<=80 ->Yaa(memory t)(Yx a)i=Yaa(memory s)(Yx a)i).
{ intros i Small;unfold Yaa;rewrite Mem;[reflexivity|]. intros j J;apply Yp5;[exact Fr|cbn in J;intuition lia|rewrite Yq by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold Yo;now rewrite Gl|]. rewrite Hd,Tab in*;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Import Qaj2 QgL.
Theorem Ydeh {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->YH ev ->YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
let Ready:=fun u=>YdR u bs pl rows n bo arr tx log builder msg fence first in
Ready s ->Yd5 s bs tx key ->evaluate(delegation_charge,s)=(None,t) ->Ready t/\Yd5 t bs tx key.
Proof.
intros M Fr Live Ready Ix Key E;destruct(Yc1 s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Gl:globals t=globals s)by(change(globals(Yl t)=globals s);rewrite Frame;exact(YdFh en z _ _(or_intror eq_refl)(proj1 M)Run)).
assert(Mem:forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(Yl t)addr=memory s addr);rewrite Frame.
assert(Safe:YeW(Yh guestFn_charge_gas)en addr).
{ apply(YBA(Yh guestFn_charge_gas)en ev(Ydr[]) [64;184]addr(proj1 M) (proj1(proj1(proj2(proj2 Live)))) (YyU[]0 eq_refl) (Ywf[]_ eq_refl)eq_refl Away). }
exact(YgR(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Run). }
pose proof Ix as((hp&old&fresh&warm&H&Al&Lim&Rest) &_).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(Yddg s t bs pl rows n bo arr tx log builder msg fence first hp key Ix Key H Gl D B).
intros addr Bound;apply Mem;intros i In Eq;rewrite Eq in Bound.
destruct Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct In as[<-|[<-|[]]];rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;lia.
Qed.
End QajS.

Module QajT.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qg6 Qbd Qaij QOs QO4 QM8.
Theorem Ydei {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab addr key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Y9z true s tx addr ->YXn s bs addr ->Yj s msg 152=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y9z true t tx addr/\YXn t bs addr.
Proof.
intros Tables Acc Block Slot M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&BsRows&TxRows&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Field) &_);change(Yj s msg 152=Word(Yx r))in Field;rewrite Slot in Field;injection Field as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YoS s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ykj s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Carry:forall base bytes off q,
YS bs pl rows n bo arr tx log builder fence first base bytes ->
off+8<=bytes ->List.In q(old++fresh) ->Yan s base off(Yx q) ->
YaP s hp q ->Y69 hp q addr ->
Yan t base off(Yx q) /\YaP t stop q/\Y69 stop q addr).
{ intros base bytes off q Own Fit Iq(D&Cell)Row Pos;split.
- destruct(Bounds base bytes Own)as(L&N&End);split;[now rewrite Dom|unfold Yj in*].
rewrite(W base bytes _ L N End(proj1(Yfg _ _)Away _ _ Own));[exact Cell|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(YdcI _ _ _ _(proj1 Span)Pos)].
apply(Yqr t hp stop q(proj1 Span));apply(Yep s t _ _ Row Dom Byte).
assert(Ne:Yx r<>Yx q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq.
apply(List.NoDup_remove_2(map Yx(old++fresh))(map Yx siblings)(Yx r)ND).
apply in_or_app;left;rewrite Eq;now apply in_map. }
pose proof(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)as Sep.
intros base' len a Seg C;pose proof Row as((Lo&Wi&Str&Rep) &_).
destruct(YcA s hp _ _ _ _ Rep Lo Str base' len Seg)as(L&N&End).
exact(W base' len a L N End(proj1(Yfg _ _)Sep _ _ Seg)C). }
assert(Find:forall base rs items row q,
(forall i,List.In i items ->List.In i(old++fresh)) ->List.Forall2(YaR s base)rs items ->List.In row rs ->
YaP s hp q ->Yan s base(record_offset row)(Yx q) ->List.In q(old++fresh)).
{ intros base rs items row q Side Bind Member Row QS.
destruct(Ybl s base rs items row Bind Member)as(pre&actual&post&Eq& ((_&Sc) &_)).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya7 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));pose proof(proj2 QS);congruence).
congruence. }
split.
- destruct Acc as(h&q&Ptr&S&R&Size&Pos);unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Find tx tx_rows fresh(Build_record_table 8 20 24 32)q(fun i I=>in_or_app _ _ _(or_intror I))TxRows(or_introl eq_refl)R S)as I.
destruct(Carry tx 72 8 q ltac:(left;right;auto)ltac:(lia)I S R Pos)as(S' &R' &P').
exists stop,q;exact(conj Hp(conj S'(conj R'(conj Size P')))).
- destruct Block as(h&q&Ptr&S&R&Size&Pos);unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
pose proof(Find bs _ old YaF q(fun i I=>in_or_app _ _ _(or_introl I))BsRows Member R S)as I.
destruct(Carry bs 80 72 q ltac:(left;left;left;auto)ltac:(lia)I S R Pos)as(S' &R' &P').
exists stop,q;exact(conj Hp(conj S'(conj R'(conj Size P')))).
Qed.
End QajT.

Module QWc.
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
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK QgG Q8e Qb1 Qaz QAI Qbs QbM QlN QaAE Qgr QaI QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qoh Qnw QSK QzW QeP Qbb Qbd Qaij QOs QO4 QM8 Qg6 QeI.
Theorem Ydej {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->YbW s bs tx ->Yj s msg 152=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbW t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Cell) &_);change(Yj s msg 152=Word(Yx r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YoS s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Ykj s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yj.
apply(W base len _ L Le End(proj1(Yfg _ _)Away base len Own));unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
apply(Ydbo s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp(proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i(old++fresh)) ->List.Forall2(YaR s base)rs items ->List.In rw rs ->
Yan s base(record_offset rw)(Yx q) ->List.In q(old++fresh) /\Yau q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(Ybl s owner rs items rw Bind Member)as(p&actual&z&Eq& ((_&Sc) &Wi&_)).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya7 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q(old++fresh) /\Yau q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find YaF _ old bs ltac:(intros;apply in_or_app;auto)Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find(Build_record_table 8 20 24 32)_ fresh tx ltac:(intros;apply in_or_app;auto)Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq&Width).
assert(Ne:Yx r<>Yx q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2(map Yx(old++fresh))(map Yx siblings)(Yx r)ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(Yfg _ _)(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)b len Seg)C).
Qed.
End QWc.

Module QajU.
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
Import QCg Qqa QtD QEr QDF QCq Qad.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QDq QRZ QS6 QgD QeP QaA QaQ QcN Qas Qaq QbG QbZ QaF Qbo QaB QgB Qii QaH Qak QadZ QDr Qadj Qadk Qada Q9G QbM Qd8 QOs QO4 Qgr Qaz QgL QG8 QWc QVB Qr2 QeI QajT.
Theorem Ydek {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:
YH child ->YH root ->mapped s ->YfR s child rec root bs pl rows n bo arr tx log builder msg fence first ->
let Ready:=fun u=>YdR u bs pl rows n bo arr tx log builder msg fence first in
Ready s ->Yd5 s bs tx addr ->Ya s(strlit "addr")addr ->YdGI s child ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Ready t/\Yd5 t bs tx addr.
Proof.
intros Fr Root M Live Ready(R&Cache&Idx)Mode Addr Supported Run.
pose proof(YdGJ s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Supported Run)as(_&_&_&_&a0&b0&Rt&_).
set(tab:=Yaa(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycf s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybp s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:YfR en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(YnL s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_&_&_& (Av&Sv) &a&b&Tables&Rest).
assert(Field:Yj en msg 152=Word tab)by(change(Yj s msg 152=Word tab);change(Yaa(memory s)child 168=Yaa(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybp).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
pose proof(Ydbl en fin bs pl rows n bo arr tx log builder msg fence first(YE bs)warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv Tables(Yw8 s en _ _ Cache eq_refl eq_refl eq_refl eq_refl) (or_introl eq_refl)eq_refl Field M eq_refl eq_refl eq_refl SetCall)as Cf.
pose proof(Ydej en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables(YdM s en _ _ eq_refl Idx)Field M eq_refl eq_refl eq_refl SetCall)as Ifin.
split;[exact(conj Rt(conj(Yw8 fin t _ _ Cf(f_equal(@globals 64 F)FrT)(f_equal(@memaddrs 64 F)FrT)(f_equal(@be 64 F)FrT)(f_equal(@memory 64 F)FrT))(YdM fin t _ _ FrT Ifin)))|].
destruct Mode as[High|(Acc&Block)];[now left|right].
destruct(Ydei en fin bs pl rows n bo arr tx log builder msg fence first tab addr addr(n2w 1)rv Tables(YJY true s en _ _ eq_refl Acc) (YDD s en _ _ eq_refl Block)Field M eq_refl eq_refl eq_refl SetCall)as(Af&Bf).
exact(conj(YJY true fin t _ _ FrT Af)(YDD fin t _ _ FrT Bf)).
Qed.
End QajU.

Module Q8Z.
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
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QYd QajH Qd8 QbM QkF QgL QG8 QajS QajU.
Lemma Ydel {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:
mapped s ->YH ev ->YH root ->YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
let Ready:=fun u=>YdR u bs pl rows n bo arr tx log builder msg fence first in Ready s ->Yd5 s bs tx key ->
Ya s(strlit "code_address")key ->YwZ s(Yaa(memory s)ev 168)key ->
evaluate(delegated_warm,s)=(None,t) ->Ready t/\Yd5 t bs tx key.
Proof.
intros M Fr Root Live Ready Ix Mode Word Key E;destruct(Yc1 s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y6u s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Ydek en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M
(YnL s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(Yim s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)(YCC s en _ _ _ Mode eq_refl eq_refl eq_refl)Addr
ltac:(right;right;exists key;auto)Run)as(Iz&Kz).
split;[eapply Yim;[exact Iz|exact(f_equal(@Yy _)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)]|exact(YCC z t _ _ _ Kz(f_equal(@Yy _)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame))].
Qed.
Theorem Ydem {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:
mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
YfR s ev rec root bs pl rows n bo arr tx log builder msg fence first ->
let Ready:=fun u=>YdR u bs pl rows n bo arr tx log builder msg fence first in Ready s ->Ydea s bs tx ret ->
YdGg s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret ->
(forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->
evaluate(YSS,s)=(None,t) ->Ready t/\Ydea t bs tx ret/\locals t=locals s.
Proof.
intros M Fr Root Geo Live Ready Ix(flag&addr&num&Shape&Mode)Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;split;[exact Ix|split;[exists flag,addr,num;auto|reflexivity]].
- pose proof(Project key fee R)as Word;rewrite R in Shape;injection Shape as _ Addr _;subst addr;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdGi s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
destruct(Ydeh s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Live Ix Mode C)as(Im&Km).
assert(Wm:Ya mid(strlit "code_address")key)by(unfold Ya;now rewrite L).
destruct(Ydel mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YQ _ _ _ _ C M)Fr Root Pm Im Km Wm At E)as(It&Kt).
split;[exact It|split;[exists 1,key,fee;auto|]].
destruct(Yc1 mid t None _ _ E)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);exact(eq_trans Names L).
Qed.
End Q8Z.

Module QajV.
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
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QFc Qbo Qhz Q2H Qadj Qbf Qa6 Q5l Qadp QYd QEs Qadq QBJ.
Definition after_price rest:=Dec(strlit "code_address")One(RField 1(Var Local(strlit "dl")))(Seq YSS rest).
Definition price_and_warm name rest:=DecCall(strlit "dl")(Comb[One;One;One])(strlit "calculate_delegation_cost")[Var Local name](after_price rest).
Import QajI QajN QVk QbM Qd8.
End QajV.
