From Candidate Require Import ProofBatch0040 ProofBatch0135 ProofBatch0047 ProofBatch0055 ProofBatch0019 ProofBatch0136 ProofBatch0044 ProofBatch0142 ProofBatch0087 ProofBatch0059 ProofBatch0035 ProofBatch0054 ProofBatch0070 ProofBatch0084 ProofBatch0117 ProofBatch0116 ProofBatch0078 ProofBatch0045 ProofBatch0077 ProofBatch0007 ProofBatch0065 ProofBatch0000 ProofBatch0067 ProofBatch0001 ProofBatch0003 ProofBatch0002 ProofBatch0034 ProofBatch0023 ProofBatch0012 ProofBatch0025 ProofBatch0013 ProofBatch0024 ProofBatch0011 ProofBatch0089 ProofBatch0032 ProofBatch0021 ProofBatch0028 ProofBatch0064 ProofBatch0039 ProofBatch0046 ProofBatch0053 ProofBatch0130 ProofBatch0119 ProofBatch0085 ProofBatch0090 ProofBatch0088 ProofBatch0082 ProofBatch0057 ProofBatch0074 ProofBatch0079 ProofBatch0086 ProofBatch0006 ProofBatch0051 ProofBatch0128 ProofBatch0101 ProofBatch0076 ProofBatch0063 ProofBatch0080 ProofBatch0069 ProofBatch0068 ProofBatch0029 ProofBatch0093 ProofBatch0095 ProofBatch0052 ProofBatch0118 ProofBatch0020 ProofBatch0036 ProofBatch0075 ProofBatch0037 ProofBatch0018 ProofBatch0132 ProofBatch0058 ProofBatch0134 ProofBatch0081 ProofBatch0041 ProofBatch0026 ProofBatch0056 ProofBatch0014 ProofBatch0010 ProofBatch0092 ProofBatch0004 ProofBatch0131 ProofBatch0138 ProofBatch0103 ProofBatch0022 ProofBatch0066 ProofBatch0125 ProofBatch0091 ProofBatch0126 ProofBatch0104 ProofBatch0071 ProofBatch0073 ProofBatch0072 ProofBatch0120 ProofBatch0049 ProofBatch0114 ProofBatch0129 ProofBatch0060 ProofBatch0042 ProofBatch0009 ProofBatch0005 ProofBatch0133 ProofBatch0061 ProofBatch0038 ProofBatch0050 ProofBatch0043 ProofBatch0062 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0115 ProofBatch0105 ProofBatch0123 ProofBatch0124 ProofBatch0139 ProofBatch0099 ProofBatch0083 ProofBatch0017 ProofBatch0100 ProofBatch0098 ProofBatch0106 ProofBatch0122 ProofBatch0121 ProofBatch0097 ProofBatch0127 ProofBatch0112 ProofBatch0113 ProofBatch0111 ProofBatch0137 ProofBatch0141 ProofBatch0094.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module Qcvy.
  Import QaT Qck9 Q5l QY1 Qio Qcjy QckM Qa0 Qcvt.
Import QbK1 SiteTracker QaV Qb3.
Import QckQ QckU QbF9 QyN QcDo QpI QdF QaU Qdv QaD Qas QJ Q22 Qcvx QU Qck5 Q9N Qck4 Qw2 Qat QQ QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq QY Qac QaV Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QVk QkY Q7D QZ Qa9.
Import QckN QJl Qek Qmv QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import QckO QckP Qby Q22 Qcvw.
Section Words.
Context {Yjm:MessageWords}.
Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL call ->reached YcL call Yjr hs ->Ya hs(strlit "authority")key ->Ycg 20 owns key ->lreach Yjr hs q u ->YJ q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yah o ->lower<=clock t ->YH child ->(forall a len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->YbW bs tx log bo arr floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yl head msg 152=Word tab -> (forall x,reached YcL call(Yh guestFn_jset)x ->YbC x log) ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcL call p x ->Ya x(strlit "addr")key ->Ycg 20 R key ->evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->live R x ->Ydl x tx ->(live R y/\Ydl y tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y)) ->live owns s ->Ydl s tx ->(live owns t/\Ydl t tx) /\(loop_rollback msg bs tx log fence s ->loop_rollback msg bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(reached_trans _ _ _ _ _ _ Hs(Y8 _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YfVo call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(YhiV hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcD u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_&_& (hp&a0&b0&H&_) &_) &_).
pose proof Geo as(BL&LB&BA&AT&AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret M Base(reached_trans _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply Ylb)ltac:(apply Sub;left;left;apply active_key_region)ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp/\len=32))row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (reached_trans _ _ _ _ _ _ Visit Rj))ltac:(left;apply Sub;left;right;split;reflexivity)_ _ _(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee St).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex YiK en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X&RX)EvalX.
pose proof(YaP _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp/\len=32))p x y v(fun _ _ O=>or_introl O)Kind(reached_trans _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a&len&O&Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End Words.
End Qcvy.
Module Qcvz.
  Import Qck9 QckM Qcjy QJs QJX Q22 Qcvt Q9N QckW QckX QPC Q2G Q7P QFq Q3u QckT Qdv QbM2 QckS QcDi QiN Qck4 Qck5.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QiN QdO QbE QcG QGI Q2G Qac Qab Qb4Z QJX QJs QxM Qek Qb3.
Import panLang.
Import Q7P QFq Q3u Qaj Qby.
Import QPC QkM Qx9 QAm Qdv QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QkM QfO Qht QaD Qae QfA Qb3 Qas QZ Qac QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT QU Qae QxM QbE.
Import QGS QJm Qcb9 Q2G Qa9 QUS QcbA Qb4Y Qck7 QVk QkY Q7D Qap Qek QcbB QfA QfO Qht.
Section Words.
Context {Yjm:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start commit en ->lower<=clock t ->YbC en log ->mapped en ->Ya en(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YH ev ->YbW bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written<=w2n second ->Yl head msg 152=Word tab ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->live en ->live t/\(Ydl en tx ->Ydl t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout&Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence/\L x/\(Ydl en tx ->Ydl x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St&hp&H&A) &Ls&Ready&TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0&B0&L0&Fee&St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(YiuH start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq&Hq&Rq).
exists hq;split;[unfold Yn;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0&Sl&Ry).
exists r0;split;[unfold Yl;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YFx s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YYF s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(Y3J en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C&Lu&ReadyU&Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YSH u v value Mu(YenI u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm&_&Bm&_);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(Ym2 en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:YbC u log).
{ destruct Names as(J&Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(YiuI start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv&KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A&B&L0&Fee&St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzr en u tx(proj1 Map)Visit Ts)as(dst&arg&val&_&Slot&Tab&Arg&Value).
pose proof(Yzb en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns Yxp dst key val value Mu ltac:(apply Base;left;right;split;reflexivity)_ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL&LB&BA&AT&AF).
refine(proj1(YeqM en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
destruct Lu as(_& (Sc&_) &_).
destruct Sc as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
pose proof(proj2(Final(YI _ _ _ _ Run Map)))as(Lt&Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data(proj1(proj2 Lt))).
Qed.
End Storage.
End Words.
End Qcvz.
Module Qcw0.
  Import Qck9 QY1 Qcjy Q22 Qcvt Qck8 Q9N QcDy QZM Qby QckZ Qck5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QJ QQ Qdx QkY QtS QfO Qht Qad Qaa QU Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaj Qab ProtectedGlobal Qb12.
Import Qc7 QhA.
Import QGS Qcb9 Qcb3 Qap Qaa QcK.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qck7 QKD QVk.
Section Words.
Context {Yjm:MessageWords}.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Ydl u tx).
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem loop_nonce(s t:S)ret:mapped s ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YH ev ->owns fence(w2n first-w2n fence) ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->P s -> (forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->forall en last v,reached(Yh guestFn_increment_nonce)s(Yh f)en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->evaluate(Yh f,en)=(Some(panSem.Return v),last) ->P last/\(Track en ->Track last)) ->P t/\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0&Rows0);split;[|exact(YDt ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }
set(R:=fun u:S=>mapped u ->P u/\(Track s ->Track u)).
assert(Lift:forall u v,Yj v=Yj u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu&Ju);split.
2:{ intros First;destruct(Ju First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(YiuK s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YI _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_introl eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_&_& (h&a0&b0&H&Al&Cap&_) &_) &_) &_).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0) &J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl))))) (message_words_low sub y bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a Fit))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA y msg).
{ exact(YIH sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm0&Mf&End&_).
pose proof(Yne sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YHz sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Ywj sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yv7 sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+split.
*refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YwO sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo&Up&_);change(w2n ev+280<=2965299200)in Up.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End Words.
End Qcw0.
Module Qcw1.
  Import Qckb Qck9 Qa4 QnT Qag Q22 Qcvt Qck8 Q9N QU QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaV QcK.
Local Opaque evaluate Yi guestAst.
Import QyN QXd.
Import SourceSemantics Parameters.
Import QKD Qmv Qaa Qae Qad.
Import QpI SiteTracker QVk.
Import QGS Qcb9 Qcb3 Qap.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qck5.
Import Qck2 Qcdh QcDx QsA Qy4 Qag Qhr Qca QkM.
Section Words.
Context {Yjm:MessageWords}.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q args body rt o initial key0(watch:word 64->Prop)child addresses:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg9 head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach Yg9 head q u ->YJ q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(body,entry)=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->w2n fence<=w2n written -> (forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->YH child ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0/\len=24)in live entry/\Ydl entry tx ->cache_below entry written -> (live t/\Ydl t tx) /\cache_below t written/\ (loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Fields) &Rows0)Below.
pose proof(Yhie head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(Yhic head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(Y8 _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcOd _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YqA _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
pose proof(Yv7 entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_&_&_&_&_&_&_&Bs&Tx&_).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt&Ct&Pt).
split.
2:{ split;[exact Bt|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ Fee St).
exact(YbU journal_key _(YbM journal_key 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YikY entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yl;apply Kept;right.
destruct Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Words.
End Qcw1.
Module Qcw2.
  Import Qck9 QckB Qcjn Qcjy Qio QaT Q22 Qcvt Qcvu Qck8 Q9N Qck4 Qck5 Qb3 QU Qaq Qckf QbJf Qek QaR Qat Qah QQ QcK Qap QN Qaj QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq Qac QaV Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgn Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QaR QVk QkY Q7D QZ Qa9.
Import Q9s Qckg QWs QbNM QaB QRD Qr8 QckE QaD Qas QDI Qdt QhA.
Section Words.
Context {Yjm:MessageWords}.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yng x ->QJ.entry_call x(strlit "recover_authority")[Yt4]b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Yis start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child in(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->w2n written+88<=w2n second ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head child 168=Word tab ->let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yah o ->live x/\Ydl x tx ->exists key,rv=ValWord key/\ reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(Yk7 owns key)written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child owns(fun p len=>p=key/\len=24)t/\Ydl t tx/\Ycg 20(Yk7 owns key)key/\ (loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old&Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YJ Yng(strlit "recover_authority")[Yt4])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yx y=Yx s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z Yng child[Yt4]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))as(key&Ptr&Erv&Recovered&RowsZ&RT&Q).
set(watch:=(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key/\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YI _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YI _ _ _ _ Run Mx).
destruct(YdG u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)as(arg& -> &A&K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as<-.
destruct(Yfuy call t o(proj1 Mc)Eval Fin)as(ret& ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaG _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid&SetRun&EndRun).
destruct(YT3 warm_addresses call mid None(proj1 Mc)SetRun I)as(pb&ll&rr&v&fin&Callee&Body& ->).
destruct(YCt call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(SlotHead:Yl call child 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yl call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:Y7 sub bs tx msg fence first(Yk7 owns key)).
{ pose proof RT as(hz&_&_&_&Hz&Az&Lz&_).
destruct(YBr z bs tx msg fence first hz _ RT Hz)as(os&fs&wm&_&_&_&_&Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=Yk7 owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final&RowsF).
pose proof(YI _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm&_&Bm&_).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex(Inc _ _ Own)Order Fr fin t Mf(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YDt fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback msg bs tx log fence entry).
{ destruct Track as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z Yng[Yt4]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group(proj1(proj2(proj2(proj1 LiveE))))InitJ)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs&Ss).
assert(MsgSlot:Yl sub msg 152=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v Full ltac:(now left)I MsgSlot Mc Dst Key Val Body ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)Fs Ss)as(Ff&Sf).
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.
End Words.
End Qcw2.
Module Qcw3.
  Import Q5l QY1 QOt QSR QaE QnT QhW Q22 Qck8 Q9N QcE2 QcE0 Qck4 Qck5 QQZ Q7D Qa4 Qah QfF Qaj.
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
Import Qaz QZ Qan.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaT Qa9 QY QQ QN QT Qaf QJ QZ QaQ QaE QiN QdO QcG Qac Qab QJX QJs Qaa.
Import panLang.
Import Q7P QFq Qaj Qby Qaa.
Import QPC Qhr Qx9 QAm Qcw Qag QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qclc QcHE QkY Q9K Qah QdZ Qai QG QAD.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qae Qas QAD.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qc7 Qai QdZ Qan QhW Qh9 QY Qbo QAD.
Import panProps.
Import Qah.
Import finite_map.
Import string.
Import mlstring.
Import Qby.
Import panLang.
Import Qdx Q7P Qat Qa9.
Local Opaque evaluate Yi guestAst.
Import QcHE Q7P QbM2 QcHF.
Import QGS QJm Qcb1 QbJ0 QaEz Qgk Qdg Qap QcHe QdZ QckA QbNL Qaa QkY Q7D QZ QZM Qlq Qa9 QAD.
Import Qck7 Q7q QRj QKD QVk Qck9 Q22 Qcvt.
Section Words.
Context {Yjm:MessageWords}.
Local Example tail_names_checked:List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after child ->reached YaA after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth after_block_read entry ->evaluate(after_block_read,entry)=(r,t) ->YaX r ->lower<=clock t ->owns(n2w 88)(w2n bs+80-88) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in live entry/\Ydl entry tx ->(live t/\Ydl t tx) /\ (owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YeV tx log entry ->(untouched_message msg)entry tx fence ->YeV tx log t/\(untouched_message msg)t tx fence).
Proof.
intros D start U Pa Origin Root(Fr&_&rec0&Cur&Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y6O entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(Yv7 entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(Yne entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&NibEarly).
assert(Order:Ybe start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry pl D Origin(reached_trans _ _ _ _ _ _ At Rel)Npl)as(nib1&Name1&GapPl).
rewrite Bound in Name1;injection Name1 as<-.
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&a&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y9i input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Ht&Atop&Sp2&_).
destruct(Yie after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next&Hn&Grow).
unfold Yn in Ht;rewrite Ht in Hn;injection Hn as<-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbU key _(YbM key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yao _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YkW entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qag.entry_ok journal_key Yr6)(functions guestAst)=true/\ keeps_key journal_key Yr6 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(Yao _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)Fee St);apply Names;cbn;tauto. }
destruct(YHk _ depth(proj1 M)To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y7s depth entry _(YN _ _(proj1 M)_ _ To)Order0 Rel)as(fp&sp&Fp&Spp&Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(Ydyt input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(Yhig entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht Atop(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>Y0k entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(Yhii entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Ywj entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry a D Origin(reached_trans _ _ _ _ _ _ At Rel)NibA)as(na&Na&GapA).
rewrite Bound in Na;injection Na as<-;apply Keep;lia. }
destruct(Y60 child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YXJ entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhpb t tx hp top Rows Sp1))))|].
split.
*unfold Yl in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(SameJ:forall j,j<=168 ->Yl t msg j=Yl entry msg j).
{ intros j Hj;unfold Yl;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End Words.
End Qcw3.
Module Qcw4.
  Import QSR QY1 Qcjy Qaz.
Import Q5l Q22 Qck8 Q9N QcEe QcER Qck4 Qw2 Qck5 Qag Qaq.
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
Import Qaz.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QQ QN QT QJ QaQ Qb5 QiN QdO QcG QGI Qac Qab Qb4Z QJX QJs Qb3 Qaa.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM Qx9 QAm Qag QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qr5 Qa6 Qbz Qaq Qio QaH QfF QkY QcK QkM QfK Qeu Qak QdF QaD Qae QfA Qb3 Qas Qaa Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT Qae.
Import QGS QJm Qcb9 Qa9 Qap QUS Q2H QDI Qaq Qbo Qc7 QcbF Qck7 Qck9 QcDV QKD QVk QZM Q7D QyN Q22 Qcvt.
Section Words.
Context {Yjm:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex u/\Ydl u tx).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem authorization_key_write(s t:S):mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay& (Sc&Ix) &Tb&Wt) &Seed) &Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(Yne s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YE bs))by(apply Yk3;lia).
assert(Hi:w2n(YE bs)+64<=w2n tx)by lia.
assert(Ht:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k _;rewrite Gl;reflexivity).
destruct(YhjQ s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YE bs)Lay Ix Me H Ht Al(conj(N.le_refl _)Cap) (fun old fresh warm _ _ _ G a C=>Yhi0 s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt&Ixt).
split;[|exact(Yhjl s t bs tx msg fence first owns(YE bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(Ywj s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(Yv7 s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a;right;destruct Fr as(Low&High&_);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall tab xs u p loc sh o t,reached body call(YlP tab)u ->YJ(YlP tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Theorem loop_key_sites lower(origin:S)body call:mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YE bs)) ->reached YcL origin body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->loop_set_sites lower body call ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &dst& ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key YdE YcL=true) (reached_trans _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
destruct(YcD x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjU en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BsKey KeyLog _ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ Before ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ylb.
- intros;apply W;lia.
Qed.
End Storage.
End Words.
End Qcw4.
Module Qcw5.
  Import Q5l QY1 QOt QSR QaE Q22 Qck8 Q9N QcDy Qckk Qck4 Qck5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QcG QbKo QkY Qas QfA Qgk Qby Qae Qaa QaG QaM Qab QJ QG QQ QN QT QaH QfF ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QhA QaG QS7 QRj Qak Qw3 Q7D QZJ Qap QyN Qmv.
Import QHK QbI.
Import Qck7 QGS Qcb3 Qcb9 QbRb Qbf Ql3.
Import HostMemory.
Section Words.
Context {Yjm:MessageWords}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@YqE f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Ql3.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YqE in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):let call:=set_locals ls(dec_clock x)in let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 frame msg tab a)frame addresses Ex in mapped x ->YF x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->owns fence(w2n first-w2n fence) ->YqE f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->live call/\Ydl call tx ->(live t/\Ydl t tx) /\ (w2n log+YP<=w2n tx ->YeV tx log call ->(untouched_message msg)call tx fence ->YeV tx log t/\(untouched_message msg)t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv&Gr& (Cold&Cache) &Fields) &Rows0).
destruct Inv as(Lay&Scan&Tabs&Watch).
assert(Old:forall a,Yjq pl bo a \/Yi4 frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(YiuR x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.
pose proof Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_&Tx&Fm&Mf&End&_).
pose proof(Yeod x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(Yh0 body call a(proj1 M)(YUW x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter) (_,_) (reached_root _ _)(QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _(message_words_low call t bs tx msg fence first owns hp(proj1(proj1 Gr))Ptr(fun a Fit _=>Low a Fit))Fee0 St);now rewrite Globals. }
split;[|exact(YHz call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
split.
{ destruct After as(A0&S0&T0&K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA&_)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0&_&_&_&H0&_&_&B0&B1&B2&B3&B4&_).
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top A(conj(N.le_refl _)Cap)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B _ Cold Cache).
+now rewrite Globals.
+intros;now rewrite Globals.
+intros;now apply Low.
- refine(YwO call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+now rewrite Globals.
+intros;now apply Low.
+apply Word;exact(Y1L frame Fr).
Qed.
End Words.
End Qcw5.
Module Qcw6.
  Import Qck9 QY1 Qcjy QnT Q22 Qcvt Qck8 Q9N QcDy QZM Qck6 QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaU Qbo QaV QcK Qbk.
Local Opaque evaluate Yi guestAst.
Import QyN QXd.
Import SourceSemantics Parameters.
Import QKD QbJb QbJZ QfO Qht Qmv Qaa Qad Qbk.
Import QpI SiteTracker QVk.
Import QbLJ QGS Qcb9 Qcb3 Qap.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qck5 QbK1 QcDj QcDJ QeS QkM.
Section Words.
Context {Yjm:MessageWords}.
Local Example accepted_calls:allcalls(strlit "recover_authority")Yjr=[] /\ allcalls(strlit "validate_authorization_checks")Yjr=[].
Proof. vm_compute;split;reflexivity. Qed.
Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex/\ (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg) /\ Yjf s written second/\forall a,watch a ->memory s a=memory head a.
Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u/\Ydl u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Local Abbreviation Track:=(loop_rollback msg bs tx log fence).
Theorem accepted_body_run(m last:S)r:mapped start ->reached QG.entry_call start Yg9 head ->lreach Yg9 head Yjr m ->evaluate(Yjr,m)=(r,last) ->YaX r ->lower<=clock last -> (forall q f xs u b ls rt o t,YLN f=true ->f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->lreach Yjr m q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->live call ->live t/\(Track call ->Track t)) ->live m ->live last/\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x/\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls&Rs) &J0);split.
2:{ intros First;destruct(J0 First)as(A&C&L&Fee&St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YDt s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YLN f=true ->lreach Yjr m q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(Ygi _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old&J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post&J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,Ybpf q=true ->lreach Yjr m q s ->evaluate(q,s)=(o,t) ->YaX o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout&Tables&Pair&Words) &_& (Cold&Cache) &Fields) &Rows0) &J0);pose proof(Y8 _ _ _ _ Lex)as Visit.
pose proof(Yfjn start s q(proj1 M)(reached_trans _ _ _ _ _ _ Global(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(Yfji s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Y8 _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(Yv7 s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(YmB _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(Ywj s mid written second hp _ Pair H Top(YmB _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0(Names journal_key ltac:(discriminate)) (message_words_low s mid bs tx msg fence first owns hp(proj1(proj1 Tables))H(fun a Fit _=>Cells a(or_introl Fit)))Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Lim&_).
pose proof(Yne s h0 hp H0 H)as Eq0;subst h0.
refine(YHz s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48 H Top(YmB _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_ D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+intros k[->| ->];apply Names;discriminate.
+intros a Low _;apply Cells;now left.
- refine(YwO s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached) (Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+intros a Low _;apply Cells;now left.
+unfold Yl;apply Cells;right.
destruct rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz&Cap);change(w2n(Yac hp(n2w 24))<=scratchStart)in Cap.
rewrite Yq by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach Yjr m YXC mid)by(exact(Yqu _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YEx YXC mid Joint(fun _=>false)Yiu2 Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(Yqu _ _ _ _ _ _ At V)as Caller.
pose proof(Y8 _ _ _ _ Caller)as VC.
pose proof(Ybz _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaP _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(Yiu3 f Write)as(W&Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia) (Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YI _ _ _ _ Pub Mm) (f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(YhiP m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.
End Words.
End Qcw6.
Module Qcw7.
  Import QaE Qcjx QckB Qcjy Qcji Qcvl Qcvs Qcvu Qio QckH Qcvv Qck1 Qck8 QckV Q9N Qcvy QckY Qdv Qcvz QdF Qcka QcDo Qcw0 Qck4 Qck2 Qckc Qaw Qcw1 QcDt Qck5 Qckd Qca QkM QcDJ Q9s Qckh Qcw2 QckG Qag Qa6 Qcvc QDI Qcw3.
Import Qck9 Qckj Qbz QKM QaD Qas Q22 Qcvt Qcw4 QAD Qgn Qckf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi Qaq QcK Qcu QQt QRa Qaw QtS QfO Qht QcG QaR QbKo QkY QaD Qb3 Qas Qgk Qby Qae QZ Qaa Qad QaG QaM Qdg QY Qab Qaj QaU QJ QG QQ QN QT Qac QaH QfF QU Qai Qbk ProtectedGlobal Qag.
Import QAD QEs QLH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaG.
Import QZJ Qb3 Qap.
Import QKD QHK.
Import QbLt Qat SiteTracker QVk QbLI.
Import Qckl Qck7 Qckm Q22 Qcw5 Qcju Qcvd QQZ QXd QQs QbJ6 QyN Qcq Qmv Qbo Qab.
Import QdZ Qan QaR Qai QkY QS7.
Import Q7D Q4D Qbk.
Import QEs QYy QLH QKM QZy QhA Qek.
Import Q6w QDI.
Import Q4C QaD Qas Qaz.
Import QUS Q0q Qgk Qaw Qaa QcK QXH Qw3 Qcu Qag Qaq QGS QtS QfO Qht QJ QVV QJm Qx9 QSb Qdv QAD.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qaw Qb3 Qbk QaG Qht QQ QaH Qdg Qgk QAi Qac Qai QJ QaU Qab Qaj QQt QcG QtS QfO QkY QfF QY QaR QN QG Qae Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap Qckn QbJf Qek QfO.
Import Qcko Qckq Qckr QcDn QeS SiteTracker QKD QXd QpI.
Import Q22 Qcw6.
Section Words.
Context {Yjm:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition joint_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcL call ->Yx call=Yx after -> (exists depth,reached YaA after Ya4 depth/\Yx depth=Yx after/\reached Ya4 depth YcL call) ->YF call frame ->YAt after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YCT head YnM written 20 24 second ->Yzs head second upper 20 24 ->Data frame head ->YU7 call head written ->reached YcL call Yg9 head ->evaluate(Yg9,head)=(r,last) ->YaX r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last/\(loop_rollback msg bs tx log fence head ->loop_rollback msg bs tx log fence last) /\forall a,Yi4 frame msg tab a ->memory last a=memory head a.
Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->Yis start pl ->w2n YG<=w2n pl ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->wrapper_packet_origin start lower YaA after msg packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->Ytl after msg bs ->YQp after msg stop ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx -> (registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA after msg) ->process_cache_exit start after bs arr tx msg fence first packet ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall p x,reached YaA after p x ->YbC x log) ->Ydl after tx ->joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth&ToDepth&EqDepth&ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbk.reached_byte_order _ _ _ _ Global),(Qbk.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yz2 after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan&CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr&Low&High&_);unfold sourceBase in Low;lia).
destruct(YfpH call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(YfpM written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base(Yfh4 head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
pose proof(proj1(proj1 Scan))as(hp&os&fs&ws0&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yn in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as<-.
destruct FreeHead as(w& (Field&Head) &BeforeTab&MsgB&TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as<-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yy<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA&_)];[|left;lia].
exact(Y60 frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YE bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower YaA after msg packet YaA after D Origin(reached_root _ _))as(bs0&Bs0&Key0).
rewrite Bs in Bs0;injection Bs0 as<-;exact Key0. }
assert(Link:Yl head msg 152=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yl head tab 72=Word(n2w 0)).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yl head frame 168=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo&Hi&_);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback msg bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x/\Ydl x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key/\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yk7 owns key)hp second watch frame owns(Extra key)x/\Ydl x tx).
set(P:=fun x=>P0 x/\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x/\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(Yk7 owns key)L0 x y(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YDt x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yk7 owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',lreach Yg9 head Yng sc ->QJ.entry_call sc(strlit "recover_authority")[Yt4]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in(exists q,lreach Yng sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yah o' ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in P sc ->exists key,rv=ValWord key/\ Ext key t' /\Ycg 20(Yk7 owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q&Path)En Run Fin live(Old&J0).
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lex))as Rc.
pose proof(reached_trans _ _ _ _ _ _ Rc(Y8 _ _ _ _ Path))as Ru.
assert(Cur:YF u frame).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite<-E in WarmStep.
destruct(WarmStep(reached_trans _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Sub Order Link Free TabHead Cur En Run Fin Old)as(k0&V0&Live0&RowsK&Query0&J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }
pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YDt x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(Yitz after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Yfh4 head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result&Ry) &J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:Y7 y bs tx msg fence first owns).
{ exact(Yen y bs tx msg fence first(Yk7 owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yk7 owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop), (forall b0 len,owns b0 len ->R b0 len) ->reached YcL call b entry ->mapped entry -> (forall field x,reached b entry(YlP field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Ycg 20 R key) ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_& <-).
pose proof(reached_trans _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(proj1 Mcall) (eq_refl:keeps_key sk_key YdE YcL=true)Inside));exact Key. }
assert(Child:YF x frame).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 sub bs tx msg fence first Kx/\Ycg 20 Kx key end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];match type of Visit0 with|reached _ _(YlP ?field)_=>destruct(Keys field x Visit0 ltac:(discriminate))as(key&Name&Query);exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite<-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth(reached_trans _ _ _ _ _ _ ToCall(reached_trans _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW&NextW).
split;[exact PostW|].
intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }
assert(ReadStep:forall q f xs u b ls rt o y selected,let R:=Yk7 owns selected in YLN f=true ->List.In f loop_readers ->lreach Yg9 head q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(b,entry)=(o,y) ->Yah o ->lower<=clock y -> (f=strlit "get_code" \/exists key,Ya entry(YiuO f)key/\Ycg 20 R key) ->E0 selected entry ->E0 selected y/\(loop_rollback msg bs tx log fence entry ->loop_rollback msg bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(YlP field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Ycg 20 R key).
{ intros field x Vis Ne.
rewrite(Qca.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(YiuP entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc&Keep).
destruct Addr as[Bad|(key&Nm&Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time(reached_trans _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }
assert(Validate:forall sc q u xs b ls rt o y,lreach Yg9 head Yng sc ->P sc ->lreach Yng sc q u ->YJ q(strlit "validate_authorization_checks")xs ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yah o ->lower<=clock y ->exists key,Ya u(strlit "rec")key/\Ext key y/\Ycg 20(Yk7 owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(Yqu _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lq))as Mu.
destruct(YiuW sc u q xs b ls rt owns Ext Mu Path Here Enter Carry(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz(ex_intro _ YTm Path0)En Run Logic.I Old))as(key&Name&Arg&Live&Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok&J1).
exact(conj Ok(fun F0=>J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_&_&_&Words) &DataLast) &_) &J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(YiuZ head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(YiuV head sc y o lower P(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
*pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite<-E in StepR.
split.
1:exact(StepR(reached_trans _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite<-E in Ret.
exact(Ret(reached_trans _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx)))) (proj2 Live First)).
*destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key&_&Result&_).
exact(Drop key z Result).
+intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key&_&Res&_);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y9B check[Yt4;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' &Name' &Result&Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as<-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=Yk7 owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y/\(Track m ->Track y))by exact(conj(proj1 Bdy)(fun F0=>proj2 Bdy(proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key) (Inc _ _ Own)Order Rec Outside m y o M(reached_trans _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(Yqu _ _ _ _ _ _ Lex Path)as Lq.
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YF u frame)by(unfold YF;rewrite G;exact Active).
destruct(YqE f)eqn:Fee.
+destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF&KeepF).
split;[exact PostF|].
intros(A0&B0&L0&F0&S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+destruct(classic(f=strlit "get_code"))as[->|Ncode].
*exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
*destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YjI _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(YiuU head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(YhiZ f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v, (forall a len,R a len ->R0 a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcL call p x ->Ya x(strlit "addr")key ->Ycg 20 R0 key ->evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in live x ->Ydl x tx ->(live y0/\Ydl y0 tx) /\(loop_rollback msg bs tx log fence x ->loop_rollback msg bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
destruct Cases as[->| ->].
- refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX(reached_trans _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(YiuM _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)input ctxt s0 k lower x nextstate key rv D E U Pa(reached_trans _ _ _ _ _ _ Global VisX)ClockX(JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall VisX)))Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX&KeepX&TrackX).
exact(conj(conj FinalX(KeepX Rx))TrackX). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yaa _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out M Base0 Global(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link(fun x AtX=>JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(YhiV m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcD u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaP _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(reached_trans _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YjI _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yaa _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0&_&_&_).
pose proof New as(_&_& (_&Hi) &_).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R q xs b rt out upper key watch frame owns M Base0(reached_trans _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name ltac:(lia)Outside Rec Prior Below)as(PostT&_&KeepT).
exact(conj PostT KeepT).
Qed.
Theorem split_authorization_loop after frame:w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->joint_authorization_loop after frame ->cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame/\ journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&_&Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New(DataH&Rest)Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&J&_).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End Words.
End Qcw7.
Module Qcw8.
  Import Qcji Q5l Qcjq Q4C Qw2 Qio Q22 Qcvl Qcvq QAD Qaq.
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
Import Qaz.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QQ QN QT QJ QaQ QaE QiN QdO QcG QGI Qac Qab Qb4Z QJX QJs Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM Qx9 QAm QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qclc QcHE QkY Q9K QG QAD.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qr5 Qaq Qio QaH QfF QkY QcK QkM Qeu Qak QdF QaD Qae QfA Qb3 Qas Qac Qaz QcG QaV QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT Qae.
Import QGS QJm Qcb9 Qa9 Qap QKM QUS Q2H QDI Qaq Qbo Qc7 QAD.
Section Words.
Context {Yjm:MessageWords}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Definition journal_read_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\ (forall tab xs u p loc sh o t,reached body call(YlP tab)u ->YJ(YlP tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem storage_journal_sites input ctxt s0 k lower root after body call:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->journal_read_sites lower body call ->account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &tab& ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin(reached_trans _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
destruct Seed as(Seed&Fee&St).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcD x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjU en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BSKey KeyLog _ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ LogBefore ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ylb.
- intros;apply W;lia.
Qed.
End Storage.
End Words.
End Qcw8.
Module Qcw9.
  Import Qcji Q5l QnT Qcjq Q4C Qw2 QhW Qio Q22 Qcvl Qcvq QAD QfF Qaj.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QN QT Qaf QJ QZ QaQ QaE QiN QdO QcG Qab QJX QJs Qb3 Qaa.
Import panLang.
Import Q7P QFq Qaj Qby Qaa.
Import QPC QkM Qhr Qx9 QAm Qcw Qag QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qclc QcHE QkY Q9K QdZ Qai QG QAD.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QTV QkY QcG QT QG QJ Qaf Qae Qas QaD Qb3 QAD.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qc7 Qai QdZ QhW Qh9 QY Qbo QAD.
Import panProps.
Import QkM.
Import finite_map.
Import string.
Import mlstring.
Import Qby.
Import panLang.
Import Qdx Qb4Y Q7P Qat Qa9.
Local Opaque evaluate Yi guestAst.
Import QcHE Q7P QbM2 QcHF.
Import QGS QJm Qcb1 QbA6 Qb47 Qig QbJ0 QaEz Qgk Qdg Qap QcHe Qb4Y Qaa QdZ.
Section Words.
Context {Yjm:MessageWords}.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after ev ->reached YaA after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth YaN en ->reached YaN en after_block_read s -> (forall b len,base b len ->owns b len) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(after_block_read,s)=(r,t) ->YaX r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut(((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)) &Fee&St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YN _ _ C _ _ Hit)as Code.
destruct(Y6O s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybe(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read s w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
pose proof(Y9i input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YkW s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(Yie after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
assert(Check:List.forallb(Qag.entry_ok journal_key Yr6)(functions guestAst)=true/\ keeps_key journal_key Yr6 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YE bs) (w2n w)Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow) (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore(Yao _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(Yeol input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yen s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(Yie after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) (Yao _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YXJ s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts)) (fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YRg t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YHk _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y7s depth s _(YN _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yq by lia;reflexivity).
split.
-- exact(eq_trans(Yf4e input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yl t msg i=Yl s msg i).
{ intros;unfold Yl;apply Keep;rewrite Yq by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Words.
End Qcw9.
Module QcwA.
  Import Q4D Qcji Qcjj Qcjk Qcjp Qcjq Qcjo Qcvh Qcvi QaE Q22 Qcvl Qcvm Qcvn Qcvo Qcvp Qcvq Qcw8 Qcw9.
Import QRx QYy QKM QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q Qgk Qln QcK QXH Qv7 QCX Qcu Qak Qag Qaq QGS QfO Qht QsQ QJ Qch Qig QVV QJm Qx9 QSb QAD.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch Qb3 QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ Qab Qaj QQt QcG QfO QkY QfF QY QN QG Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap Qcvf QaH.
Import Q22 Qcvr.
Section Words.
Context {Yjm:MessageWords}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Theorem journal_helpers input ctxt s0 k(after depth:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->wrapper_packet_origin start lower YaA after msg packet ->Covered ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->opened_child_layout after frame ->YF after frame ->mapped depth ->reached preparation after Ya4 depth ->Yx depth=Yx after ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->owns fence(w2n first-w2n fence) -> (forall en,reached Ya4 depth YaN en ->YgY en(frame+n2w 112)%w) ->YjN7 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->Qcvr.delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->Yl after frame 112=Word msg ->forall site f args x body ls rt o y,YFB f=true ->YJ site f args ->reached Ya4 depth site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At0 Eq BSKey KeyLog LogBefore Region Order(_&Plain)Auth NZ.
pose proof(reached_trans _ _ _ _ _ _(Yto after)At0)as At.
pose proof(proj1 Layout)as Rec.
assert(Ev:YF depth frame)by(unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycr depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 M);apply(Ycr depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YF call frame).
{ unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yaf _ _(proj1 active_writer_table)Ya4 depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YFB in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te&Env&Zero).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(Yd2Q depth x frame msg te site(proj1 M)Ev Dom ltac:(unfold Yl in*;rewrite Mem;exact NZ)ltac:(unfold Yl in*;rewrite Mem;exact Env)ltac:(unfold Yl in*;rewrite Mem;exact Zero)Visit)as Bad.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(Ybz Ya4 depth site x _ args YaN ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At0 Eq Entry Cur(proj1 Data0))as(Recipient&Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(Ybz Ya4 depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore input ctxt s0 k u z leaf name xs p loc sh r Decls Begin(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Sub))Rec RegionR Init(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower YaA after p sub Decls Begin Origin(reached_trans _ _ _ _ _ _ At Sub) (path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(Ybz YaN call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry(reached_trans _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last QhA.Yt1 fn setloc out result CoverR Rec MapA(or_introl eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh QhA.Yt1 Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last fn setloc out result CoverR Rec Map0(reached_trans _ _ _ _ _ _ Root Visit0) (wrapper_path_key input ctxt s0 k lower YaA after msg packet _ a Decls Origin Visit0)Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(Yfot u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.
End Tail.
End Words.
End QcwA.
Module QcwB.
  Import Qcju Qcjw QyN Qmv Qab QhN QaR Qai QkY QS7 QcbK Qbk QYy QZy QhA QcbE QcbF QaD Qas Qaz QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH QGS QtS QfO Qht QJ Qch Qig QVV Qw2 QJm Qx9 Qcb8.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch Qaw Qb3 Qbk QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ QaU Qab Qaj QQt QcG QtS QfO QkY QbL QfF QY QaR QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap QhN QaR Qai QkY QS7.
Import Q4D Qbk.
Import QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH QGS QtS QfO Qht QJ Qch Qig QVV Qw2 QJm Qx9 QSb.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch Qaw Qb3 Qbk QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ QaU Qab Qaj QQt QcG QtS QfO QkY QbL QfF QY QaR QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qap QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH QGS QtS QfO Qht QJ Qch Qig QVV Qw2 QJm Qx9 QSb.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch Qaw Qb3 Qbk QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ QaU Qab Qaj QQt QcG QtS QfO QkY QbL QfF QY QaR QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qap Qcve Qcvd Q4D QT8 Qckm Qdg Q22 Qcw7.
Open Scope N_scope.
Import QT8 Qcvf Qcvj Qcve Qcjx Qcji Qcjy Q4D Qcvd Qay Qao QSR Q5T QOt Q22 Qcvl Qcvs Qcw7 QcwA.
Section Words.
Context {Yjm:MessageWords}.
  Theorem ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->cut<=clock s ->YeV tx log s/\(untouched_message msg)s tx fence.
Proof.
intros D start U P Root(Orders&Origin&Names& (Layout&Link&Handles&Msg&_) &Live&Fields&Scan0& (Recipient&Target) &Rows&Storage0&Fee)Words Run Time.
pose proof(conj Storage0 Words)as Storage.
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;exact I).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YE bs)(Yds(YE bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(Ylb _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child BsKey KeyLog ltac:(lia)Joint)as(Loop&JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(YjN9 start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p s child D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as Sites.
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
assert(Keep:forall q:S,YeV tx log q/\(untouched_message msg)q tx fence ->Y7 q bs tx msg fence first owns ->Yx s=Yx q ->memaddrs s=memaddrs q ->be s=be q ->YeV tx log s/\(untouched_message msg)s tx fence).
{ intros q(Fq&Uq)Tq Eq Dq Bq.
exact(same_journal bs msg tx log fence first owns ltac:(lia)q s Tq Region Eq Dq Bq Fq Uq). }
destruct(Yaz YA preparation p)as(work&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dp&_&Bp&_).
destruct(YDx p s work(proj1 Ma)Run W)as[(Same&_)|(depth&finish&v&j&_&Entry&Body&_&Same&_&_&To)].
- exact(Keep p(conj Fee Storage) (proj1(proj1 Live))Same Dp Bp).
- pose proof(reached_trans _ _ _ _ _ _(Yto p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbH _ _ _ _ Depth)as Dom;pose proof(Qbk.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached Ya4 depth YaN en ->YgY en(child+n2w 112)%w).
{ intros en Hit.
destruct(Ycd _ _ _ U P)as(Up&Pp).
refine(YvO start p depth en cut child _ M(Qaw.Yaa _ _ _ D)Up Pp(reached_trans _ _ _ _ _ _ Root(Yto p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD&StorageD).
assert(LiveD:Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA depth msg)by exact(Yz2 p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YF depth child)by(unfold YF;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Md);apply(Ycr depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body I ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
destruct End as(DataF&JF).
exact(Keep finish JF(proj1(proj1(proj1 DataF)))Same ltac:(congruence)ltac:(congruence)).
Qed.
End Words.
End QcwB.
Module QcwC.
  Import QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q Qgk QbL QcK QXH Qag Qaq QGS QJ QVV Qw2 QJm Qx9 QSb QAD.
Import Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qa4 QU QxH Qb3 QaG Qah QQ QaH Qgk QAi Qac Qai QMz QWK Qd8 QJ QaU Qab Qaj QQt QcG QkY QbL QfF QY QN QG Qae Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV QdI Q0G Qap.
Import alignment.
Import Qib QT8 Qcvf QU6 Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbP.
Import QaE Qx9 QOt QSR Q5T QY1 Q5l QxH Qio QbnU Qxd Qcvg Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import Qaf Qj9 Qf5 QXv QdF.
Section Words.
Context {Yjm:MessageWords}.
  Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Reg:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in reached QG.entry_call start prologue p ->YF p child ->YH child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->forall site x args b ls rt r y,reached prologue p site x ->YJ site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Reg(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yia)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(wd&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_& (_&_&_&tab&_&_&_&_&Value&Span&_) & (_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yl in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(Y1W x y(strlit "run_precompile")args Yia ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Ygy4 input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key Yr3 ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];exact(Yao _ _ Cl(Yia,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YE bs) (w2n wd)Le BsKey KeyLog(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(Ylb _ _ _ _ _ _ _ _ _ _ _))Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl))Fee St).
Qed.
Local Lemma count_kept_at_start:forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::Ysi)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_launched_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->words_kept msg p ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->cut<=clock y ->ordinary_live start bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop head/\ fee_rows msg tx log fence head.
Proof.
intros D start U P Seeds Rp Open KeptP Prep PX Store Same Snap Txs StartRun Head Cut.
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop).
set(Live:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
pose proof(evaluate_clock _ _ _ _ StartRun)as Tx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Ts:cut<=clock s)by lia.
destruct(ordinary_preparation input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp Open Prep Ts)as(LiveS&Fields&Active).
pose proof(ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp Open KeptP Prep Ts)as FeeS.
destruct Open as(Orders&Origin&Names&_).
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjNA input ctxt s0 k cut p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)as(Gl&HF&Slot&rec&Cur&Fr&Low&Gap).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;left;left;left;exact I0).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I0|I0];[exact(Sub _ _ I0)|right;exact I0]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->Rows u ->Rows v).
{ intros u v h top Lu F J Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Fu). }
assert(RX:reached QG.entry_call start Ycj x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YI _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(YhJ s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|exact FeeS]).
destruct(Yj28 x y(proj1 Mx)StartRun)as(en&mid&rv&Edge&In&InitRun&Back).
assert(AtStart:reached Ycj x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_left_run _ _ _)]|exact Edge]. }
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x en In LiveX)as Initial.
pose proof(FrameRows x en In LiveX FeeX)as FeeEn.
enough(Live mid/\Rows mid)as(Lm&Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head(eq_trans Head Back)Lm)|].
exact(FrameRows mid head(eq_trans Head Back)Lm Fm). }
pose proof(reached_trans _ _ _ _ _ _ RX AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
assert(Time:cut<=clock mid).
{ pose proof(YaP _ _ _ _(reached_child _ _ _ _ _ _(reached_root start_call x)Edge))as A.
rewrite StartRun,InitRun in A;cbn[snd]in A;lia. }
pose proof(f_equal(@globals 64 _)In:globals en=globals x)as Gen.
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
assert(EvEn:YF en child)by(unfold YF;now rewrite Gen).
assert(Name:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gen.
pose proof(Ye8 input ctxt s0 k QG.entry_call _ en(strlit "evm_empty")D RootEn ltac:(cbn;auto))as Empty.
destruct(classic(YkC en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1&os1&fs1&ws1&Ptr1&Align1&High1&_).
destruct(YeE4 en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::Ysi)count_kept_at_start ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(YhJ en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(Ycd _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
refine(Yivq Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E(Lu&Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words(Lu&Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte(fun q I0=>Keys q(or_intror I0))Words Lu)|].
pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _(Keys _(or_introl eq_refl))Fu).
constructor;[exact Ph|unfold Yn;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(YaP _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals en);exact EvEn. }
assert(SlotU:Yl u child 112=Yl s child 112).
{ exact(eq_trans(f_equal(fun q=>Yl q child 112)(eq_trans SameU In))Slot). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s x u hp child LiveS HF(eq_trans SameU In)SlotU Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u child cut(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ PX(reached_trans _ _ _ _ _ _ AtStart Site))as FromP.
assert(O:wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u cut D eq_refl U P(reached_trans _ _ _ _ _ _ RootEn Site)O(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
assert(Emit:forall rn,YWO(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Yiht input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YhJ x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(Yiha Step u z0 r cut _(path_mapped _ _ _ _ Me Site) (conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yn;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ RootEn Site)Visit)Room Cover BsKey KeyLog Sn Rc QS QR(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP(reached_trans _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yao _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
rewrite(with_count_same rn y0 End)in Fy;exact Fy.
Qed.
End Words.
End QcwC.
Module QcwD.
  Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH QGS QJ QVV QJm Qx9 QSb.
Import Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaH Qgk QAi Qai QJ Qab Qaj QQt QcG QkY QfF QN QG Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap.
Import alignment.
Import Qib QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qx9 QOt QSR Q5T QY1 Q5l Qxd Qcvg Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import QcwC.
Theorem YjNB input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->cut<=clock y ->ordinary_live start bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop head/\ YeV tx log head/\YqH head tx fence/\ forall i,List.In i message_offsets ->Yl head msg i=Yl p msg i.
Proof.
intros D start U P Seeds Rp Open Prep PX Store Same Snap Txs StartRun Head Cut.
set(W:=(fun i v=>v=Yl p msg i):MessageWords).
assert(K:@words_kept W msg p).
{ unfold words_kept,kept_words,W;intros i _;reflexivity. }
pose proof(@QcwC.ordinary_launched_journal W input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x y head child)as L.
specialize(L D U P Seeds Rp Open K).
specialize(L Prep).
specialize(L PX Store Same Snap Txs StartRun Head Cut).
destruct L as(Live&Fee&St&Words).
split;[exact Live|split;[exact Fee|split;[exact St|]]].
unfold words_kept,kept_words,W in Words;exact Words.
Qed.
End QcwD.
Module QcwE.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZa QaEp Qv7 Qbf Qdb Qdg Qdx QbK QZJ Qch Qap Qea QaK Qam QZ QU Qcu Qag QJ Qaf Qac QQ QN QT Qc9 Qak.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import Qar6 Qad7 Qaa QaG Qad8 QdT QbF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgk Q2A Q0u QeW Qap QQ QT QN QJ QU QZ Qab QHK QyN QaH Qdg Qaf Qv7 Qag Qcu Qac Qaa QcK Q17.
Open Scope N_scope.
Import QaG QzZ Qgk Qap QbQ Qch.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZa QaEp Qv7 Qbf Qdb Qdg Qdx QbK QZJ Qch Qap Qea QaK Qam QZ QU Qcu Qag QJ Qaf Qac QQ QN QT Qc9 Qak.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import Qar6 QaG Qad8 QdT QbF QaH Q2A QeW Qad7 Qcju Qcjw QyN Qmv Qc9 Qab QkY QS7 QcbK QYy QZy QhA QcbE QcbF Qas QUS Q0q Qgk Qaa QcK QXH Qv7 Qcu Qak Qag QGS QJ QbK Qch QJm Qx9 Qcb8 QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch QU QaG QQ QaH Qdg Qgk QAi Qac QJ Qab QQt QcG QkY QfF QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import Qap QkY QS7.
Import Q4D.
Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaa QcK QXH Qv7 Qcu Qak Qag QGS QJ QbK Qch QJm Qx9 QSb QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch QU QaG QQ QaH Qdg Qgk QAi Qac QJ Qab QQt QcG QkY QfF QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import Qap QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaa QcK QXH Qv7 Qcu Qak Qag QGS QJ QbK Qch QJm Qx9 QSb QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch QU QaG QQ QaH Qdg Qgk QAi Qac QJ Qab QQt QcG QkY QfF QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import Qap Qcve Qcvd Q4D QT8 Qckm Qdg.
Open Scope N_scope.
Import QT8 Qcvf Qcvj Qcve Qcjx Qcji Qcjy Q4D Qcvd Q2A.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Example gas_used_decl:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Definition link_field(ev a:word 64):=exists i,List.In i[16;112;168;176] /\a=(ev+n2w i)%w.
Lemma link_field_offset ev a:link_field ev a ->exists i,List.In i[16;112;168;176] /\a=(ev+n2w i)%w.
Proof. exact(fun H=>H). Qed.
Lemma link_store {F}(s t:state 64 F)ev a e off:YH ev ->YF s ev ->link_field ev a ->(off=192 \/off=200) ->Qad7.word_locals s ->word_value e=true ->evaluate(Store(YfP(strlit "ev")off)e,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(_&Bound&_)Current Field O Loc One Run.
destruct(link_field_offset _ _ Field)as(i&I& ->).
change(w2n ev+280<=2965299200)in Bound.
assert(Roof:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Addr:w2n(ev+n2w off)%w=w2n ev+off)by(rewrite Yq by lia;reflexivity).
destruct(YMV _ e s t None(ev+n2w off)%w 8(YdQ s _ ev off Current)ltac:(rewrite Addr;lia)ltac:(intros v V;rewrite(Yd9k s e v Loc One V);reflexivity)Run)as(_&Keep).
apply Keep;unfold Ymy;rewrite Addr;rewrite Yq by(cbn in I;intuition lia);cbn in I;intuition lia.
Qed.
Theorem depth_prepare_link_field {F}(en t:state 64 F)ev msg ret a:mapped en ->YF en ev ->Yl en ev 112=panSem.Word msg ->Yer ev ->YH ev ->w2n msg+176<=scratchStart ->link_field ev a -> (forall p s,reached Ya4 en p s ->Qad7.word_locals s) ->YdyV en a ->evaluate(Ya4,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells Fr MsgFit Field Loc Calls Run.
assert(Above:scratchStart<=w2n a).
{ destruct(link_field_offset _ _ Field)as(i&I& ->);destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
set(P:=@YnW F a(memory en a)).
assert(Plan:Yez Ya4 en P Ya4).
{ refine(YAr Ya4 en P(YyH a(memory en a))Y21 YbRE _ _ Ya4 direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold Y21 in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+apply(YyH _ _ s z);[|exact Prior].
exact(YdJ no_reads Yh3 p Pure s z outcome(proj1 Ms)Eval).
+apply YbRD in Stores;unfold P,YnW in*.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)Ya4 en p s(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(YNe _ _ _ _ _ Eval Flow)as ->.
*rewrite(link_store s z ev a(Var Local(strlit "used"))200 Fr Current Field(or_intror eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*rewrite(link_store s z ev a(panLang.Const(n2w 0))192 Fr Current Field(or_introl eq_refl)(Loc _ _ Visit)eq_refl Eval);exact Prior.
*assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(YbpQ en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(Yl s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(Yfl s ev 72 w Current Slot Read)as Value.
destruct(YbT s z _ _ _ _(Ybj s _ msg(n2w 48)LocalMsg)Value Eval)as(_&_&Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite YxH in Eq by(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+unfold P,YnW in*.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yal s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(YyH _ _ s z);[|exact Prior].
exact(YdJ _ Yh3(Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End QcwE.
Module QcwF.
  Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QbL Qaa QcK QXH Qcu Qag QGS QJ QVV QJm Qx9 QSb.
Import Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaG Qah QQ QaH Qgk QAi Qac Qai QJ Qab Qaj QQt QcG QkY QbL QfF QY QN QG Qby Quf Qcm8 QhQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap.
Import alignment.
Import Qib QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qam QaK.
Import Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import QcwC.
Import Qcvg Qcm6 QcwD QcHV Qib.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeW.
Import Qb2 QboR.
  Theorem YjNC input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->setter_tables_from start(lower+1+1) ->Yih start(lower+1) ->Yit start(lower+1) ->reached QG.entry_call start YaA p ->ordinary_open_state start(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->Ybi p child msg ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->YF head child/\Yl head child 16=Word(n2w 0) /\Yl head child 112=Word msg/\Ybi head child msg.
Proof.
intros D start U P Seeds Setters Auth Busy Rp Open Links Prep PX Store Same Snap Txs StartRun Head Cut.
destruct(YjNB input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x y head child D U P Seeds Rp Open Prep PX Store Same Snap Txs StartRun Head Cut)as(_&_&_&Words).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ StartRun)as Ty.
destruct(ordinary_preparation input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp Open Prep ltac:(lia))as(LiveS&_&Active).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjNA input ctxt s0 k(lower+1)p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)as(Gl&_&_&rec&Cur&Fr&Low&Gap).
destruct Open as(_&_&_& (Layout&Link&_) &_).
assert(Site:reached QG.entry_call start preparation p)by exact(reached_trans _ _ _ _ _ _ Rp(YrU p)).
destruct(Ycd _ _ _ U P)as(Up&Pp).
assert(Prepared:forall i,List.In i[16;112;168;176] ->Yl s child i=Yl p child i).
{ apply(Yivx input ctxt s0 k(lower+1)p s child D Up Pp Setters Auth Site Layout Prep);lia. }
pose proof(YhpE input ctxt s0 k p child D Site(proj1(proj2 Layout)))as Zero.
assert(RX:reached QG.entry_call start Ycj x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
assert(Snapped:forall i,List.In i[16;112;168;176] ->Yl x child i=Yl s child i).
{ destruct Snap as(snap&Snap);intros i I.
assert(Ea:eval z(YfP(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w)).
{ apply YdQ;rewrite(f_equal snd Same:globals z=globals s),<-Gl;exact Cur. }
destruct(YbT _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_&_&Keep).
unfold Yl;rewrite<-(f_equal fst Same:memory z=memory s);apply Keep.
destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi.
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia. }
pose proof(Yivu input ctxt s0 k lower x y child D U P Setters Auth Busy RX ActiveX Cut StartRun)as Started.
assert(All:forall i,List.In i[16;112;168;176] ->Yl head child i=Yl p child i).
{ intros i I;rewrite<-(Prepared i I),<-(Snapped i I),<-(Started i I);unfold Yl;now rewrite(f_equal(@memory _ _)Head:memory head=memory y). }
split.
{ unfold YF;rewrite(f_equal(@globals _ _)Head:globals head=globals y).
pose proof(Yao _ _(proj1 active_writer_table)(start_call,x)(proj1 Mx)eq_refl _ _ StartRun)as K;rewrite K;exact ActiveX. }
split;[rewrite All by(cbn;auto);exact Zero|].
split;[rewrite All by(cbn;auto);exact Link|].
destruct Links as(A&B);unfold Ybi in*.
change(theWord(Yl p child 168)=theWord(Yl p msg 152))in A;change(theWord(Yl p child 176)=theWord(Yl p msg 160))in B.
change(theWord(Yl head child 168)=theWord(Yl head msg 152) /\theWord(Yl head child 176)=theWord(Yl head msg 160)).
rewrite !All,!Words by(unfold message_offsets;cbn;auto);exact(conj A B).
Qed.
End QcwF.
Module QcwG.
  Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QaD QZ Qdv Qvo QaE QBA Qx2 QaL Qb50 QaJ Qat QaT QbE Qa0.
Import QOU QcdH Qyg Qpa QcU QaR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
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
Import QaD Q1K Qml QeK Qas QZ Qdv QaE QOU QLN QaR Qau Qat Qaz.
Import QSR QsP Qvo.
Open Scope N_scope.
Theorem YjND(s:state 64 HostMemory.HostMemory)bs pl rows count bo arr tx log builder msg fence first:Yak s bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n log+YP<=w2n tx ->YbC s log ->YqH s tx fence ->YAU s tx log ->exists address,YbN s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)[].
Proof.
intros Active Base LogBound(Journal&Cap) ((address&_& (_&Addr) &EmptyRoot&Low&_) &Next) (History&rn&Count&Limit&Targets).
destruct Active as(hp&old&fresh&warm&Ptr&Al&Lim&Bs&Tx&Fence&Msg&Bound&BsName&Ts&Bl&Tr&Wa&Group&ND&Bounds).
destruct(Ybv s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs&outer&ys&Eq&Slot&Width&Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(Yan s tx 32(Yo outer))in Slot.
assert(address=Yo outer)by(rewrite(proj2 Slot)in Addr;now injection Addr);subst address.
pose proof(proj1(proj1 Group outer I))as Ready.
assert(Row:YaT s hp outer)by exact(conj Ready(or_introl EmptyRoot)).
assert(Address:w2n log+YP<=w2n(Yo outer))by lia.
assert(Terminal:Yhr s(Yo outer)(n2w(Yaw outer)*n2w 8)%w(YgF[])).
{ pose proof Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&Head&_).
pose proof(Head 64 next(or_intror(or_introl eq_refl)))as NextSlot.
pose proof(Next _(proj2 Slot))as E;rewrite(proj2 NextSlot)in E;injection E as ->.
eexists;exists(n2w 1).
destruct Lay as(_&_&_&_&_&_&_&_&Nodes&_);refine(conj Nodes(conj NextSlot _)).
intros i v Bound0;change(0<w2n i<1)in Bound0;lia. }
assert(Dir:YnR s tx hp log(n2w 0)outer[]).
{ refine(conj Ts(conj Slot(conj _(conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r[]|intros r q[]]. }
assert(NotOuter:forall i,w2n i<w2n rn ->Yl s(YhU log i)0=Word(Yo outer) ->False).
{ intros i Lt EqI;destruct(Targets i Lt)as(tab&key&val&Cell&_&_&off&Member& (_&At)).
rewrite EqI in Cell;injection Cell as<-.
rewrite map_app in ND;apply NoDup_app_remove_r in ND;rewrite map_app in ND;apply NoDup_app_remove_l in ND.
exact(Yiaw s tx fresh _ _ off Tr ND(proj2 Slot)Member At eq_refl). }
exists(Yo outer),[];split;[|apply Yerx].
exists rn;refine(conj Count(conj Limit(conj _(conj _(conj _(conj History(conj _ _))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _(conj eq_refl(conj Dir(conj _(conj _ _)))))); [lia|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros r[]].
- intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&Key&Old&Allowed).
exists tab,key,val;exact(conj Cell(conj Key(conj Old(or_introl Allowed)))).
- exists hp,old,fresh,warm;exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj Group(conj ND Bounds))))))))))))))).
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_);exact Gr.
- intros p(q&Bad&_);contradiction.
Qed.
Lemma YjNE(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first(owns:word 64->N->Prop):Y7 s bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->sourceBase<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n log+YP<=w2n tx ->YbC s log ->YqH s tx fence ->YAU s tx log ->Yow s bs pl rows n bo arr tx log buf msg fence first ->Yrb s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Tables Sub Base Key Bound Names Cold Journal(ws&item&Loc&Placed&Cache&Gap&Group).
assert(Active:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ destruct Tables as(h&o&f&w&Ptr&A&Cap&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa& (Ready&Pair) &ND&Bounds).
exists h,o,f,w;do 13(split;[assumption|]).
split;[split;[|exact Pair]|split;[exact ND|intros b k R;exact(Bounds b k(Sub b k R))]].
intros r I;destruct(Ready r I)as(R&Ap);split;[exact R|].
intros b len c k B C;exact(Ap b len c k(Sub b len B)C). }
destruct(YjND s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active Base Bound Names Cold Journal)as(address&Rows).
pose proof Cache as(top&_&_&_&_&_& (_&Tab) &_&Room&_).
assert(Apart:YfZO ws item bs).
{ pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child&Slot&End&_).
unfold Yl in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
intros b len[(-> & ->)|Seg];unfold YU;[lia|].
destruct(Loc b len Seg)as([Low|High] &_);lia. }
  exists ws,(YE bs),(fun _ _=>False);split.
- exact(YeA s bs tx msg fence first _ _ Group(fun b len Bad=>False_rect _ Bad)).
- exists item,address,[];refine(conj(conj Placed _)(conj Loc(conj Gap(conj _(conj Rows _))))).
+refine(YRo s ws item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros b len R;specialize(Apart b len R);unfold YU in*;lia.
+intros b len Bad;contradiction.
+intros q Bad;contradiction.
Qed.
End QcwG.
Module QcwH.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 Qw5 Qxc QeH QdO Qe2 Qh9 QhW Qc1 Qan Qah Qai QQ QG QN QJ Qaf Qae QbV Qbi QbO Qa0 QaT Qc2 Qbm Qat Qau Qaz Qas Qcx QZ Qab QU Qad Qc7 QaQ.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import extra.
Import panLang.
Import QKy QxE Qby QT.
Local Abbreviation account:= (Yh guestFn_get_account).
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
Import QdO Qb5 Qld QeB QlO QQ Qau Qat Qae Qa9 Qe2 QJ Qaf QG Qai Qag Qcx Qas Qab QN QT Qad QxT QCf.
Open Scope N_scope.
Import QcY8 QxT Qla Q64 Q9f QKy QxE QF9 Qr5 QK0 QUt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qe7 QGw QcH QcF7 QiN QaE.
  Class ReadZone:Type:=read_zone:word 64->N->Prop.
Section Zone.
Context {zone:ReadZone}.
Definition withdrawal_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=YpG s bs pl rows n bo arr tx log buf cell directory floor zone.
Lemma YjNF {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Qe2.withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. exact(YhZs s bs pl rows n bo arr tx log buf cell directory floor zone). Qed.
Lemma withdrawal_scan_catalog_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:Yj t=Yj s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof. exact(Y0X s t bs pl rows n bo arr tx log buf cell directory floor zone). Qed.
  Lemma YjNG {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top(lo:N):mapped s ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Qe2.withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->lo<=floor ->(lo<=w2n bs \/lo<=w2n arr+128) -> (forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros M Group(h&ps&rs&zs&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Scan H T Grow Dom Byte LoF LoA Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as ->.
assert(Pieces:forall b len,YeW s hp directory ps rs zs b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len Piece a[Lo Hi].
pose proof(Ywb s hp directory ps rs zs floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece).
pose proof(Yon s hp directory ps rs zs Dir b len Piece);apply Keep;lia. }
pose proof(YqC s t hp top directory ps ps rs zs Dir M Dom Byte T Grow(or_introl eq_refl) (Names _(or_introl eq_refl))Pieces)as DirT.
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix hp os fs H Block Tx Full)as(index&Global&_&Low&Ready&Apart&_).
apply(history_scan_region t bs pl rows n bo arr tx log buf cell directory floor zone Scan).
exists top,ps,rs,zs;split;[exact DirT|].
apply(YhZr s t hp top directory ps ps rs zs zone index Dir Reads Pieces Global(Names _(or_intror(or_introl eq_refl)))Ready).
destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Content Grow Width eq_refl Dom Byte).
intros b len a Seg[Lo End];pose proof(Ydw s hp index b len(conj Base(conj Width(conj Wide Content)))Seg)as(Sl&Sh).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)b len)by(apply Apart;[left;split;reflexivity|exact Seg]).
unfold YU in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix;unfold sourceBase in Base.
apply Keep;[|lia];destruct LoA as[LoB|LoB];[destruct Prefix;lia|lia].
Qed.
Theorem active_catalog_older_frame {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ya6 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
cbv zeta;intros;eapply Yibk;eassumption.
Qed.
Lemma scan_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top:let builder:=BuilderKeyBuffer buf in mapped en ->Ya6 en bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->w2n bs<=floor ->Yn en hp ->Yn last top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs last=memaddrs en ->be last=be en -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group C Below H T A Span Dom Byte Keep Names.
refine(YjNG en last bs pl rows n bo arr tx log buf cell directory floor hp top(w2n bs)M Group C(Q64.scan_catalog_above_block en last bs pl rows n bo arr tx log buf cell directory floor hp top M Group(YjNF _ _ _ _ _ _ _ _ _ _ _ _ _ C)Below H T A Span Dom Byte Keep Names)H T(proj1 Span)Dom Byte Below(or_introl(N.le_refl _))Keep _).
intros k I;apply Names;destruct I as[<-|[<-|[]]];cbn;tauto.
Qed.
Theorem descriptor_gap_scan_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->YIZ s bs pl rows n bo arr tx log builder ->w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->Ya6 t bs pl rows n bo arr tx log builder/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ YIZ t bs pl rows n bo arr tx log builder/\ forall extra,YcQ bs pl rows n bo arr tx log buf extra s ->YcQ bs pl rows n bo arr tx log buf extra t.
Proof.
intros builder M Group C Gap Before After FloorHi Gl Dom Byte Keep.
destruct(Q9f.descriptor_gap_scan_layout s t bs pl rows n bo arr tx log buf cell directory floor M Group(YjNF _ _ _ _ _ _ _ _ _ _ _ _ _ C)Gap Before After FloorHi Gl Dom Byte Keep)as(G&Scan&Rest).
split;[exact G|split;[|exact Rest]].
pose proof C as(hp&ps&rs&zs&Dir&_).
refine(YjNG s t bs pl rows n bo arr tx log buf cell directory floor hp hp(w2n arr)M Group C Scan(proj1 Dir)_(N.le_refl _)Dom Byte FloorHi(or_intror(N.le_add_r _ _)) (fun a A _=>Keep a(or_intror A)) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)).
unfold Yn;rewrite Gl;exact(proj1 Dir).
Qed.
Theorem YjNH input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor area nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->YpG en bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YpG last bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros D start At Nib Nlo U P G Front Floor FloorS C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct C as(hp&parts&records&zones&Dir&Snap&Ix&Address&Bound&Regions&Reads).
pose proof G as(h&old&fresh&Ptr&_&Hi&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Geo:forall b len,YeW en hp directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Ywb en hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YeDK input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)as(top&Span&Final&Snapshot&_).
pose proof(YeDN input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkW en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,YeW en hp directory parts records zones b len ->forall a,YD b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo&End).
destruct(Geo b len Piece)as(Nibble&Sponge).
pose proof(Yon en hp directory parts records zones Dir b len Piece)as(_&_&Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Group&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Group)as(item&Name&_&_&Ready&Apart&_).
assert(SameName:FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false)).
{ exact(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)Code(proj2 witness_preserves_index)_ _ Run). }
apply(YhZr en last hp top directory parts parts records zones area item Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(Yh1 _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.
Theorem ordinary_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra en ->withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YcQ bs pl rows n bo arr tx log buf extra last/\ withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor/\ forall b len a,extra b len ->YD b len a ->memory last a=memory en a.
Proof.
intros D start At Nib NB SB NF SF EF U P L C Run Cut.
destruct(QKy.ordinary_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor extra nib rv D At Nib NB SB NF SF EF U P L(YjNF _ _ _ _ _ _ _ _ _ _ _ _ _ C)Run Cut)as(Lt&_&Words).
split;[exact Lt|split;[|exact Words]].
exact(YjNH input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor zone nib rv D At Nib NB U P(proj1 L)SB NF SF C Run Cut).
Qed.
Theorem withdrawal_catalog_owned_record_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret(external:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 s bs pl rows n bo arr tx log builder ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s h owns(old++fresh) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yo q<>tab/\YV q b len) /\YD b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall h old fresh,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ (forall b len a,external b len ->YD b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
exact(Yibl s t bs pl rows n bo arr tx log buf cell directory floor in_block row tab key value ret external zone Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run).
Qed.
Theorem ordinary_journal_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log hp next buf cell directory floor extra:let builder:=BuilderKeyBuffer buf in mapped s ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yn s hp ->Yn t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t hp log -> (forall nm,List.In nm[strlit "bs";strlit "ts";Yag false;strlit "bal_accounts"] ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M L C H Ht Align Span Before Past Aft Fl D B W Names.
destruct(QcF7.ordinary_journal_frame s t bs pl rows n bo arr tx log hp next buf cell directory floor extra M L(YjNF _ _ _ _ _ _ _ _ _ _ _ _ _ C)H Ht Align Span Before Past Aft Fl D B W Names)as(Lt&Scan).
split;[exact Lt|].
refine(YjNG s t bs pl rows n bo arr tx log buf cell directory floor hp next(w2n arr+128)M(proj1 L)C Scan H Ht(proj1 Span)D B Fl(or_intror(N.le_refl _))_ _).
- intros a A Top;apply W;[exact Top|lia].
- intros k[<-|[<-|[]]];apply Names;cbn;tauto.
Qed.
End Zone.
End QcwH.
Module QcwI.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO Qe2 QQ QG QN QJ QY QaT Qat Qas Qcx Qaa QZ Qab QU Qac QaQ.
Import panLang.
Import Qzn Qbk QT.
Import QtC Q8d QaM ProtectedGlobal Qak QFu.
Import Q9f QUU Q9e Q7O QrS QUt QyP QnG QkC Q9I QcwH.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Theorem descriptor_path_to_sender_layout {F}(start st alloc pub:state 64 F)count txs bs pl rows n bo arr tx log buf cell directory floor:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yci7 st ->caller_path mark YFm alloc Yci7 st ->reached QG.entry_call start YuL pub ->Ya pub(strlit "ntx")count ->w2n bo+88<=w2n txs ->w2n txs+w2n count*16+16<=w2n arr ->FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo) ->memaddrs st(bo+n2w 24)%w ->Yl st bo 24=Word txs ->w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->YIZ st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ya6 st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor ->Ya6 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor/\ (forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a) /\ forall extra,YcQ bs pl rows n bo arr tx log buf extra st ->YcQ bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B At Path Pub Count Lo Hi Bo Dom Slot Bs Tx Floor Gap Group C.
change Yci7 with(Seq(Y20 false)(Seq(Y20 true)YuZ))in Path.
destruct(Yehp _ _ _ _ _ _ Path eq_refl)as(mid&First&Rest).
destruct(Yehp _ _ _ _ _ _ Rest eq_refl)as(v&Second&Tail).
assert(Root:reached QG.entry_call start(Y20 false)st)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yehx false start st pub count M Pub Count Root)as(j&Index&J).
destruct(proj2(YeSi start st M B At))as(bytes&len&Enc).
assert(L:w2n(YmG txs(n2w j))=w2n txs+j*16)by(rewrite(proj1(YAm txs j 8));apply Yq;pose proof(w2n_lt arr);lia).
assert(H:w2n(YmG txs(n2w j)+n2w 8)%w=w2n txs+(j*16+8))by(rewrite(proj2(YAm txs j 8));apply Yq;pose proof(w2n_lt arr);lia).
assert(Ne:(bo+n2w 24)%w<>YmG txs(n2w j)).
{ intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt txs);lia);lia.
}
destruct(YciC st mid v bo txs j bytes len Bo Dom Slot Index Ne Enc First Second)as(Gv&Dv&Bv&Keep).
assert(AtV:reached QG.entry_call start YuZ v).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second].
}
pose proof(cut_path_reaches _ _ _ _ _ Tail)as Reach.
pose proof(reached_trans _ _ _ _ _ _ AtV Reach)as AtA.
pose proof(path_mapped _ _ _ _ M AtV)as Mv.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
pose proof(YdNa _ _ _ _ _ Tail chain_id_prefix_read_only(proj1 Mv))as Data.
assert(Frame:forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a).
{ intros a Region;rewrite(f_equal fst Data:memory alloc=memory v);apply Keep;intro Eq;subst a;lia.
}
destruct(descriptor_gap_scan_layout st alloc bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M At)Group C Gap Bs Tx Floor(eq_trans(f_equal snd Data)Gv)ltac:(rewrite(proj2 Ma),<-(proj2 Mv);exact Dv)ltac:(rewrite(Qbk.reached_byte_order _ _ _ _ AtA),<-(Qbk.reached_byte_order _ _ _ _ AtV);exact Bv)Frame)as(Ga&Ca&_&Regions).
exact(conj Ga(conj Ca(conj Frame Regions))).
Qed.
End Zone.
End QcwI.
Module QcwJ.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO Qe2 Qai QQ QG QN QJ Qae QaT Qat Qas Qcx Qab Qac QaQ.
Import panLang.
Import QKy Qzn QT.
Import Q7C QtC Q8Z Q8d QS2 QaM Qmm Qnx Qar QxE ProtectedGlobal Qa4 Qak QFu.
Import Q9J QcwH.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Ydv false).
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation encoder:=(Yh guestFn_encode_transaction).
Local Example encode_keeps_globals:forallb(fun key=>call_global_check key(preserves_key key 24)encoder)Yei5=true.
Proof.
vm_compute;reflexivity.
Qed.
Local Example encode_decl:FLOOKUP Yi(strlit "encode_transaction")=Some([(strlit "tx",One)],(encoder,Comb[One;One])).
Proof.
vm_compute;reflexivity.
Qed.
Theorem ordinary_encoder_to_descriptors {F}(start m alloc:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body m ->lower<=clock m ->caller_path mark YFm alloc body m ->exists st,caller_path mark YFm alloc Yci7 st/\ reached QG.entry_call start Yci7 st/\ mapped st/\ FLOOKUP(globals st)(strlit "bo")=FLOOKUP(globals m)(strlit "bo") /\ forall hp,Yn m hp -> (forall a,w2n a+8<=w2n hp ->memory st a=memory m a) /\ forall bs pl rows n bo arr tx log buf cell directory floor,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf cell directory floor ->Ya6 st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor/\ forall extra,YcQ bs pl rows n bo arr tx log buf extra m ->YcQ bs pl rows n bo arr tx log buf extra st.
Proof.
intros M B U P At Cut Path.
change body with(Seq YbEP Y94)in Path.
destruct(Yehp _ _ _ _ _ _ Path eq_refl)as(enc&Index&Tail).
change Y94 with(DecCall(strlit "enc")(Comb[One;One])(strlit "encode_transaction") [Var Local(strlit "tx")]Yci7)in Tail.
destruct(YSE mark YFm alloc enc(strlit "enc")(Comb[One;One])(strlit "encode_transaction")[Var Local(strlit "tx")]Yci7 eq_refl Tail)as(pc&ls&rt&v&last&Enter&Run&Edge&Way).
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(YI _ _ _ _ Index Mm)as Me.
destruct Enter as(vs&Args&Look&Tick);rewrite(Yal _ _ _ _ _ _ _ _ _(proj1 Me)encode_decl Look)in Run.
set(st:=set_var(strlit "enc")v(set_locals(locals enc)last)).
assert(Names:forall key,List.In key Yei5 ->FLOOKUP(globals st)key=FLOOKUP(globals m)key).
{ intros key In;pose proof encode_keeps_globals as All;rewrite forallb_forall in All.
change(FLOOKUP(globals last)key=FLOOKUP(globals m)key).
rewrite(YbU key _(YbM key 24)encoder(All key In) (set_locals ls(dec_clock enc))last _(proj1 Me)Run).
apply(proj2(Yehy m enc Index));destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
}
exists st;split;[exact Way|split].
- eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Index]|exact Edge].
- split;[exact(YI _ _ _ _ Run Me)|split;[apply Names;cbn[Yei5 List.In];tauto|]].
intros hp Hp.
destruct(YeYd start m lower M B U P At Cut)as(h&fp&sp&Ap&O).
pose proof(proj1 Ap)as H;unfold Yn in Hp;rewrite Hp in H;injection H as<-.
destruct(Yehy m enc Index)as(Mem&Gl).
assert(Ae:YaH enc hp fp sp).
{ destruct Ap as(A&Fp&Sp);unfold YaH;rewrite !Gl by discriminate;auto.
}
destruct(Yci6(set_locals ls(dec_clock enc))last hp fp sp v Me Ae O Run)as(top&Post&Ord&Grow&Low).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory st a=memory m a).
{ intros a End;change(memory last a=memory m a);rewrite(Low a End);exact(f_equal(fun x=>x a)Mem).
}
split;[exact Keep|].
intros bs pl rows n bo arr tx log buf cell directory floor Group C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(evaluate_invariants _ _ _ _ Index)as(Di&_&Bi&_).
pose proof Ord as(_&Limit&_&_&_&Al&_).
destruct(active_catalog_older_frame m st hp top bs pl rows n bo arr tx log buf cell directory floor Mm Group C Hp(proj1 Post)Al(conj Grow Limit)(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)ltac:(intros key In;apply Names;cbn[Yei5 List.In]in*;tauto))as(Gt&Ct).
split;[exact Gt|split;[exact Ct|]];intros extra L.
exact(Y3N m st bs pl rows n bo arr tx log buf extra hp top L Gt Hp(proj1 Post)Grow(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)).
Qed.
End Zone.
End QcwJ.
Module QcwK.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO Qe2 Qai QQ QG QN QJ Qae QaT Qat Qas Qcx Qaa QZ Qab Qac QaQ.
Import panLang.
Import Qzn QT.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import QUt QhN Q9I Q9J QET Qh5 QqO Q2a QcwH QcwI QcwJ.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Local Definition receipt_gap_region(bo arr b:word 64)(len:N):=b=bo/\len=Yds bo arr.
Theorem ordinary_sender_allocation_layout {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydv false)m ->caller_path mark YFm alloc(Ydv false)m ->lower<=clock m ->mapped first ->YoE start first bo arr ->YlW bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->Ya6 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor/\ (forall hp a,Yn m hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a) /\ forall extra,YcQ bs pl rows n bo arr tx log buf extra m ->YcQ bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B U P At Path Cut Mf(pub&count&txs&rcs&Pub&Count&Fields&Lo&Sz&Hi) (Out&_)Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_encoder_to_descriptors start m alloc lower M B U P At Cut Path)as(st&Tail&St&Ms&BoName&After).
destruct(proj2(proj2(proj2 Fields))24 txs(or_intror(or_intror(or_introl eq_refl))))as(_&Dom&W).
destruct Out as(h&sk&hdr&tab&Heap&_&_&Order& (Bo&_& (endhp&EndHp&Bound&Cap) &_) &_).
unfold Yn in EndHp;rewrite Heap in EndHp;injection EndHp as<-.
destruct(After h Heap)as(Older&Transfer).
pose proof(path_mapped _ _ _ _ M At)as Mm.
assert(DomS:memaddrs st(bo+n2w 24)%w)by(rewrite(proj2 Ms),<-(proj2 Mf);exact Dom).
assert(SlotS:Yl st bo 24=Word txs).
{ unfold Yl;rewrite Older;[exact(eq_trans Slot W)|rewrite Yq by(pose proof(w2n_lt arr);lia);lia].
}
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor Group Scan)as(Gs&Cs&Layout).
pose proof(layout_receipt_gap st bs pl rows n bo arr tx log buf(Layout _(receipt_gap_layout m bs pl rows n bo arr tx log buf Group ltac:(lia)(Gap tx log buf Group))))as GapS.
destruct(descriptor_path_to_sender_layout start st alloc pub count txs bs pl rows n bo arr tx log buf c dir floor M B St Tail Pub Count Lo ltac:(lia) (eq_trans BoName Bo)DomS SlotS Bs ltac:(lia)ltac:(lia)GapS Gs Cs)as(Ga&Ca&Keep&Lift).
split;[exact Ga|split;[exact Ca|]].
split;[|intros extra L;exact(Lift _(Layout _ L))].
intros hp a Hp Above End.
unfold Yn in Hp;rewrite Heap in Hp;injection Hp as<-.
exact(eq_trans(Keep a Above)(Older a End)).
Qed.
Theorem ordinary_sender_allocation_frame {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydv false)m ->caller_path mark YFm alloc(Ydv false)m ->lower<=clock m ->mapped first ->YoE start first bo arr ->YlW bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->Ya6 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor/\ forall hp a,Yn m hp ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G&C&Words&_);exact(conj G(conj C Words)).
Qed.
Theorem ordinary_sender_allocation_witness {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydv false)m ->caller_path mark YFm alloc(Ydv false)m ->lower<=clock m ->mapped first ->YoE start first bo arr ->YlW bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->Ya6 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor/\ forall hp a,Yn m hp ->w2n arr<=w2n a ->w2n a+8<=w2n hp ->memory alloc a=memory m a.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G&C&Words).
split;[exact G|split;[exact C|]].
intros hp a H Lo Hi;exact(Words hp a H(or_intror Lo)Hi).
Qed.
Theorem ordinary_sender_allocation_cells {F}(start first m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydv false)m ->caller_path mark YFm alloc(Ydv false)m ->lower<=clock m ->mapped first ->YoE start first bo arr ->YlW bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->cells c -> (forall off,List.In off[48;56] ->Yl alloc pl off=Yl m pl off) /\ (forall off,List.In off[56;64] ->Yl alloc bo off=Yl m bo off).
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap.
intros C.
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(_&_&Keep).
destruct Inv as((h&sk&hdr&tab&Hp&_&_&Order& (_&_& (endhp&EndHp&Bound&Cap) &_) &_) &Cats).
destruct(Cats c C)as((_&_&Pl&_) &_).
unfold Yn in EndHp;rewrite Hp in EndHp;injection EndHp as<-.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yl;apply(Keep h _ Hp);rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
Qed.
End Zone.
End QcwK.
Module QcwL.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdO Qe2 Qai QQ QG QN QJ Qae Qa0 QaT Qat Qas Qcx Qaa QZ Qab Qc7 QaQ.
Import panLang.
Import Qzn QT.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import QUt Q9I Q9J QET Qh5 QqO Q2a Qei Qdr Qc4 QcFP QcwH QcwK.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Theorem ordinary_sender_allocation_storage {F}(start first pre m alloc:state 64 F)lower bs pl rows n bo arr cells tx log buf c dir floor:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydv false)m ->caller_path mark YFm alloc(Ydv false)m ->lower<=clock m ->mapped first ->YoE start first bo arr ->YlW bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n bo ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->reached QG.entry_call start Qc4.fresh_tx_call pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->Ya6 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor/\ exists storage,Yl alloc tx 32=Word storage/\ YeB alloc storage/\ w2n tx+72<=w2n storage/\ forall hp,Yn m hp ->w2n storage+88<=w2n hp.
Proof.
intros M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap Site Fresh.
destruct(ordinary_sender_allocation_witness start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M B U P At Path Cut Mf Seed Inv Fl Buf Tx Group Scan Bs Slot Gap)as(G&C&Words).
split;[exact G|split;[exact C|]].
destruct(YPJ start pre m M B Site Fresh)as(base&h&Low&Step&Ts&Hp&Al&Size&Tables).
pose proof Group as(_&_&_&_&_&_&_&_&_&T&_);rewrite T in Ts;injection Ts as<-.
set(row:=Build_record_table 32 20 24 8).
assert(I:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(YcRs _ _ _ _ _ row I Tables)as(storage&stop&After& ((_&Sl) &Room&ks&ns&ord&half&Layout&Head&Root&Rest) &End).
rewrite Step in After.
exists storage;unfold YeB,Yl.
split;[rewrite(Words h _ Hp);[exact Sl|rewrite Yq by(pose proof(w2n_lt h);lia);lia|rewrite Yq by(pose proof(w2n_lt h);lia);lia]|].
split;[rewrite(Words h _ Hp);[exact Root|rewrite Yq by(pose proof(w2n_lt h);lia);lia|rewrite Yq by(pose proof(w2n_lt h);lia);lia]|].
split;[exact After|intros hp H;unfold Yn in H;rewrite Hp in H;injection H as<-;lia].
Qed.
End Zone.
End QcwL.
Module QcwM.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ Qae QaT Qat Qas Qcx Qab QU Qad Qac QaQ.
Import panLang.
Import QKy Q63 Q8Q Qzn QYu Qa4 ProtectedGlobal Qaw Q64 Qb5 QiI Qbk QT.
Import QVw QcwH.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example sender_directory_globals:globals_check(strlit "bal_accounts")(preserves_key(strlit "bal_accounts")24)YDB=true/\ globals_check(Yag false)(preserves_key(Yag false)24)YDB=true.
Proof.
vm_compute;split;reflexivity.
Qed.
Local Example sender_globals:globals_check(strlit "bs")(preserves_key(strlit "bs")24)YDB=true/\ globals_check(strlit "ts")(preserves_key(strlit "ts")24)YDB=true.
Proof.
vm_compute;split;reflexivity.
Qed.
Theorem ordinary_recovery_from_binding input ctxt s0 k alloc key hp s t lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start sender_body s ->evaluate(YDB,s)=(None,t) ->lower<=clock t ->reached QG.entry_call start YFm alloc ->Yn alloc key ->Yn s hp ->Ya s(strlit "sender")key ->aligned 3 key ->aligned 3 hp ->w2n key+24<=w2n hp<=w2n Yy ->memory s=memory alloc ->globals s=globals alloc|+ (strlit "heap_ptr",ValWord hp) ->forall bs pl rows n bo arr tx log buf extra,w2n YG<=w2n bs ->YcQ bs pl rows n bo arr tx log buf extra alloc ->query_owned(Yn0 extra key)key/\ YcQ bs pl rows n bo arr tx log buf(Yn0 extra key)t/\ w2n bs+80<=w2n key/\ (forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory t a=memory alloc a) /\ forall cell directory floor,w2n bs<=floor ->withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros D start U P At Run Cut Before Hkey Hptr Sender Al Ahead(Space&Limit)Mem G.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
intros bs pl rows n bo arr tx log buf extra Sponge Layout.
pose proof Layout as(Group&_).
pose proof Group as(h&old&fresh&Ptr&_&_&BsTx&TxKey&Bs&Ts&_).
unfold Yn in Ptr;rewrite Hkey in Ptr;injection Ptr as<-.
destruct(Yehj input ctxt s0 k s D At)as(bs' &ws&Name&Low&Stable).
rewrite G,FLOOKUP_UPDATE in Name;change(FLOOKUP(globals alloc)(strlit "bs")=Some(ValWord bs'))in Name.
rewrite Bs in Name;injection Name as<-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->Yn t hp/\memory t a=memory alloc a).
{ intros a L E;destruct(Yehi start s t lower hp key a ws M Base U P At Run Cut Sender Hptr ltac:(lia)ltac:(lia)E ltac:(lia)Stable)as(End&W).
split;[exact End|rewrite W,Mem;reflexivity].
}
pose proof(proj1(Keep bs ltac:(lia)ltac:(lia)))as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Dom:memaddrs t=memaddrs alloc)by(rewrite Domain,(proj2 Ms);symmetry;exact(proj2(path_mapped _ _ _ _ M Before))).
assert(Be:be t=be alloc)by(rewrite Byte,(Qbk.reached_byte_order _ _ _ _ At);symmetry;exact(Qbk.reached_byte_order _ _ _ _ Before)).
assert(Names:forall name,List.In name[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)name=FLOOKUP(globals alloc)name).
{ intros name[<-|[<-|[<-|[<-|[]]]]];first[rewrite(globals_check_sound _ _(YbM _ 24)_(proj1 sender_globals)s t None(proj1 Ms)Run) |rewrite(globals_check_sound _ _(YbM _ 24)_(proj2 sender_globals)s t None(proj1 Ms)Run) |rewrite(globals_check_sound _ _(YbM _ 24)_(proj1 sender_directory_globals)s t None(proj1 Ms)Run) |rewrite(globals_check_sound _ _(YbM _ 24)_(proj2 sender_directory_globals)s t None(proj1 Ms)Run)];rewrite G,FLOOKUP_UPDATE;reflexivity.
}
assert(Active:Ya6 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ refine(Yd3c alloc t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)key hp Group Hkey End Ahead ltac:(lia)_ _ Dom Be(fun a L E=>proj2(Keep a L E))).
- exact(Names _(or_introl eq_refl)).
- exact(Names _(or_intror(or_introl eq_refl))).
}
split;[exact(Yeho extra key Al ltac:(pose proof(w2n_lt hp);lia))|].
split.
- refine(Yefk alloc t bs pl rows n bo arr tx log buf extra(Yn0 extra key)key hp Layout Active Hkey End ltac:(lia)Dom Be(fun a L E=>proj2(Keep a L E))_).
intros b len[Old|[-> ->]];[now left|right;change(w2n YG)with 2701132496 in Sponge;lia].
- split;[lia|split;[exact(fun a L E=>proj2(Keep a L E))|]].
intros cell directory floor Below Scan.
exact(scan_catalog_above_block alloc t bs pl rows n bo arr tx log buf cell directory floor key hp(path_mapped _ _ _ _ M Before)Group Scan Below Hkey End Ahead ltac:(lia)Dom Be(fun a L E=>proj2(Keep a L E))Names).
Qed.
End Zone.
End QcwM.
Module QcwN.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO Qe2 QQ QN QJ Qae QaT Qat Qas Qab QaQ.
Import panLang.
Import QKy ProtectedGlobal QT.
Import Qaj QxE Q9g QcwH.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Lemma ordinary_lookup_data {F}(s t:state 64 F)bs pl rows n bo arr tx log buf extra cell directory floor:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros M Data Dom Byte L C;pose proof L as(Group&_).
pose proof Group as(h&_&_&H&A&Limit&_).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
assert(Stop:Yn t h)by(unfold Yn;now rewrite Gl).
destruct(active_catalog_older_frame s t h h bs pl rows n bo arr tx log buf cell directory floor M Group C H Stop A ltac:(lia)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Mem)ltac:(intros;rewrite Gl;reflexivity))as(Gt&Ct).
split;[|exact Ct].
exact(Y3N s t bs pl rows n bo arr tx log buf extra h h L Gt H Stop(N.le_refl _)Dom Byte(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End Zone.
End QcwN.
Module QcwO.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY Qae QaT Qat Qas Qcx Qab QU Qac QaQ.
Import panLang.
Import Qzn QYu Qaw Q7J Qbk QT QaI QVw Qaj.
Import Q8d QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QkC Q9I Q9J QET Qh5 Qb32 Q2a Q9g Q65 QWQ QcA Q93 Qbl Q8p QcwH QcwM QcwN.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation price:= (YfK "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Local Example admission_prefix_checks:first_before mark price(Ydv false)=Some YFm/\ spine_slot price(strlit "sender")sender_body=true/\ YmY validation(before_mark price Yeg1)=true.
Proof.
vm_compute;repeat split;reflexivity.
Qed.
Theorem ordinary_admission_route_layout input ctxt s0 k m p lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydv false)m ->lower<=clock p ->caller_path price Ygv p(Ydv false)m ->exists alloc key,caller_path mark YFm alloc(Ydv false)m/\ Yn alloc key/\Ya p(strlit "sender")key/\ forall bs pl rows n bo arr tx log buf c dir floor extra,let regions:=Yn0 extra key in w2n YG<=w2n bs ->w2n bs<=floor ->YcQ bs pl rows n bo arr tx log buf extra alloc ->withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n key/\query_owned regions key/\YcQ bs pl rows n bo arr tx log buf regions p/\ withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
destruct admission_prefix_checks as(First&Slots&Read).
destruct(YxQ mark price _ _ _ _ _ Path First)as(alloc&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(reached_trans _ _ _ _ _ _ At A)as Ra.
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ta.
destruct(YSE price Ygv p alloc(strlit "sender")One(strlit "alloc") [Const(n2w 24)]sender_body eq_refl Tail)as(pc&ls&rt&v&z&_&_&Edge&Body).
pose proof(reached_child _ _ _ _ _ _ Ra Edge)as Rb.
destruct(YelW _ _(path_mapped _ _ _ _ M Ra)Edge(fun hp=>Yehn start alloc lower hp M Base U P Ra ltac:(lia)))as(key&hp&Hkey&Hptr&Sender&Al&Ah&Space&Mem&G).
pose proof(Yzk _ _ _ _ _ _ Body Slots)as Slot.
rewrite sender_call_layout in Body.
destruct(Yehp _ _ _ _ _ _ Body eq_refl)as(post&Run&End).
pose proof(cut_path_reaches _ _ _ _ _ End)as E.
assert(Post:reached QG.entry_call start Yeg1 post).
{ eapply reached_child;[exact Rb|rewrite sender_call_layout;exact(seq_right_run _ _ _ _ Run)].
}
pose proof(ordinary_recovery_from_binding input ctxt s0 k alloc key hp _ post lower D U P Rb Run ltac:(pose proof(Yas _ _ _ _ E);lia)Ra Hkey Hptr Sender Al Ah Space Mem G)as Recover.
destruct(YfS _ _ _ _ _ End)as(last&Before&Data).
assert(Env:@read_env HostMemory.HostMemory validation)by(intros f F;unfold validation in F;apply bool_decide_spec in F;subst;exact YaeQ).
pose proof(path_mapped _ _ _ _ M Post)as Mp.
pose proof(YgH _ Env _ Read _ _ _(proj1 Mp)Before)as Kept.
pose proof(reached_trans _ _ _ _ _ _ Post E)as Rp.
exists alloc,key;split;[exact Head|split;[exact Hkey|split;[unfold Ya;rewrite Slot;exact Sender|]]].
intros bs pl rows n bo arr tx log buf c dir floor extra regions SB Below Layout Scan.
destruct(Recover bs pl rows n bo arr tx log buf extra SB Layout)as(Q&L&Fit&Old&Sc).
destruct(ordinary_lookup_data post p bs pl rows n bo arr tx log buf(Yn0 extra key)c dir floor Mp(eq_trans(eq_sym Data)Kept)ltac:(rewrite(proj2(path_mapped _ _ _ _ M Rp));exact(eq_sym(proj2 Mp)))ltac:(rewrite(Qbk.reached_byte_order _ _ _ _ Rp);symmetry;exact(Qbk.reached_byte_order _ _ _ _ Post))L(Sc c dir floor Below Scan))as(Lp&Cp).
split;[exact Fit|split;[exact Q|split;[exact Lp|split;[exact Cp|]]]].
intros a Lo Hi;rewrite(f_equal fst(eq_trans(eq_sym Data)Kept):memory p=memory post);exact(Old a Lo Hi).
Qed.
Theorem ordinary_admission_route input ctxt s0 k m p lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydv false)m ->lower<=clock p ->caller_path price Ygv p(Ydv false)m ->exists alloc key,caller_path mark YFm alloc(Ydv false)m/\ Yn alloc key/\Ya p(strlit "sender")key/\ forall bs pl rows n bo arr tx log buf c dir floor,let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in w2n YG<=w2n bs ->w2n bs<=floor ->Ya6 alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf c dir floor ->w2n bs+80<=w2n key/\query_owned regions key/\YcQ bs pl rows n bo arr tx log buf regions p/\ withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory p a=memory alloc a.
Proof.
intros D start U P At Cut Path.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P At Cut Path)as(alloc&key&Head&Heap&Sender&Step).
exists alloc,key;split;[exact Head|split;[exact Heap|split;[exact Sender|]]].
intros bs pl rows n bo arr tx log buf c dir floor regions SB Below Group Scan.
exact(Step bs pl rows n bo arr tx log buf c dir floor(Yqs bs pl rows n bo arr tx log buf)SB Below(YelL _ _ _ _ _ _ _ _ _ _ Group)Scan).
Qed.
End Zone.
End QcwO.
Module QcwP.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ Qae QbV QbE Qa0 QaT Qat Qas Qcx Qaa QZ Qab QU Qc7 QaQ.
Import panLang.
Import Qaw QT QaI QVw.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import QUt QkC Q9I Q9J QET Qh5 QqO Q2a Q65 Q8p QcFP Qdr Qc4 Q9O QcwH QcwL QcwO.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation price:= (YfK "price").
Local Definition validation(f:funname) :=bool_decide(f=strlit "validate_transaction").
Theorem ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Ydv false)m ->lower<=clock p ->caller_path price Ygv p(Ydv false)m ->mapped first ->YoE start first bo arr ->YlW bo arr pl rows n bs cells m ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->reached QG.entry_call start Qc4.fresh_tx_call pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->exists key storage,let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in Ya p(strlit "sender")key/\w2n bs+80<=w2n key/\query_owned regions key/\ YcQ bs pl rows n bo arr tx log buf regions p/\ withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor/\ Yl p tx 32=Word storage/\YeB p storage/\w2n tx+72<=w2n storage.
Proof.
intros D start U P At Cut Path Mf Seed Im Fl Buf Tx Group Scan SB BO Ptr Gap Site Fresh.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At Cut Path)as(alloc&key&Head&Hp&Sender&Transfer).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Time.
destruct(ordinary_sender_allocation_storage start first pre m alloc lower bs pl rows n bo arr cells tx log buf c dir floor M(Yaa _ _ _ D)U P At Head ltac:(lia)Mf Seed Im Fl Buf Tx Group Scan BO Ptr Gap Site Fresh)as(G&C&storage&Sl&Rt&Order&_).
assert(Below:w2n bs<=w2n arr)by(destruct Im as((h&sk&hdr&tab&_&_&_&Ord&_) &_);lia).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor SB ltac:(lia)G C)as(Fit&Q&L&Sc&Words).
destruct G as(h&os&fs&H&Al&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&Uq&Gr&B).
unfold Yn in H;rewrite Hp in H;injection H as<-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybv _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl alloc tx 32=Word(Yo q))in Field;rewrite Sl in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Ydw alloc key q(Yo q)88(proj1(proj1 Gr q I))ltac:(left;auto))as(_&Bound).
rewrite<-Addr in Bound.
exists key,storage;cbv zeta;refine(conj Sender(conj Fit(conj Q(conj L(conj Sc(conj _(conj _ Order))))))).
- unfold Yl;rewrite Words;[exact Sl|rewrite Yq by(pose proof(w2n_lt key);lia);lia|rewrite Yq by(pose proof(w2n_lt key);lia);lia].
- unfold YeB,Yl;rewrite Words;[exact Rt|rewrite Yq by(pose proof(w2n_lt key);lia);lia|rewrite Yq by(pose proof(w2n_lt key);lia);lia].
Qed.
End Zone.
End QcwP.
Module QcwQ.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO Qe2 Qah QQ QG QN QJ Qaf QY Qae QaT Qat Qas Qcx Qab Qac QaQ.
Import panLang.
Import QKy QeI Q64 QiI QT.
Import Q8Z Q8d QaM Qb5 ProtectedGlobal Qak QFu.
Import Q9I Q9J QET Qh5 QqO Qb3I QyX Qb1Z QcY Qbd QaW QvW Qa6 Qag Qb9 QEK Qb3J QcwH.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation body:=(Ytc).
Local Definition names:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Local Example keep_names:YefA YemA names body=true.
Proof.
vm_compute;reflexivity.
Qed.
Theorem ordinary_admission_price input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor extra:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body s ->w2n bs<=floor ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ forall a,w2n bs<=w2n a ->memory t a=memory s a.
Proof.
intros D start Out Site Floor Layout Scan Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good Bad Out)as(q&st&Mark&Visit&Tail).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Tail Site)as Full.
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
destruct(YcrO input ctxt s0 k st D Visit)as(owner&ws&B&W&Space).
pose proof Layout as(Group&_).
pose proof Group as(h&_&_&H&A&Limit&_&_&Bs&_).
rewrite(proj2(Yaf _ _(proj1 QvW.block_pointer_after_init)_ _ _ _ Cs(proj2 QvW.block_pointer_after_init)Full))in Bs.
rewrite Bs in B;injection B as<-.
assert(Ws:FLOOKUP(globals s)Yiu=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _ workspace_table_checked Yev st body s Cs eq_refl Full));exact W.
}
assert(High:forall a,w2n bs<=w2n a ->memory t a=memory s a)by(intros a Above;exact(YePI start s t ws rv M R Ws Run a ltac:(lia))).
assert(Names:forall nm,List.In nm names ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm).
{ intros nm Member;pose proof keep_names as Ok;unfold YefA in Ok;rewrite List.forallb_forall in Ok;specialize(Ok nm Member);apply Bool.andb_true_iff in Ok as(Cl&Sf).
exact(Yao _ _ Cl(body,s)(proj1 Ms)Sf _ _ Run).
}
assert(Ht:Yn t h)by(unfold Yn;rewrite Names by(left;reflexivity);exact H).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Grp:Ya6 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ exact(Yd3c s t bs pl rows n bo arr tx log _ h h Group H Ht A ltac:(lia) (Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))Dom Byte(fun a L _=>High a L)).
}
split;[exact(Y3N s t bs pl rows n bo arr tx log buf extra h h Layout Grp H Ht(N.le_refl _)Dom Byte(fun a L _=>High a L))|].
split;[|exact High].
exact(scan_catalog_above_block s t bs pl rows n bo arr tx log buf cell dir floor h h Ms Group Scan Floor H Ht A ltac:(lia)Dom Byte(fun a L _=>High a L)(fun nm I=>Names nm(or_intror I))).
Qed.
End Zone.
End QcwQ.
Module QcwR.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QhX QaE QiN QbE Qa0 Qae Qaa QbO Qc2 Qau QZ Qat QbV Qa9 Qe2 QdO QQ.
Import Parameters.
Import QK0.
Import Ast.
Import QcF7 QlH QLG QT Qe2 Qab QJ QU Qaz QaT Qac Qb31 QcF9 QcwH.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Theorem ordinary_sender_jset_storage {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:mapped s ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yl s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ forall storage,Yl s tx 32=Word storage ->Yl t tx 32=Word storage/\Yl t storage 56=Yl s storage 56.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit&Cover)Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(Y2i(Yh guestFn_jset)s s t hp log tab key value ret M H Limit ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write).
assert(Hn:Yn en next)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yl en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
}
pose proof(YcyX en fin rv(proj1(path_mapped _ _ _ _ M At))Body)as Names.
assert(Gf:globals t=globals fin)by(exact(f_equal(@globals _ _)Frame)).
rewrite Gf,(Names(strlit "journal")ltac:(cbv[Yys List.map List.In];tauto)), (Names(strlit "journal_cap")ltac:(cbv[Yys List.map List.In];tauto)),Gl,!FLOOKUP_UPDATE.
split;[exact J|split;[exact Cap|]].
intros storage Slot32.
assert(S32:Yl en tx 32=Word storage).
{ unfold Yl;rewrite Write;[exact Slot32| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
}
destruct(YelR bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body storage S32 ltac:(discriminate))as(Stable&Root).
change(Yl(Yj t)tx 32=Word storage/\Yl(Yj t)storage 56=Yl s storage 56).
rewrite Frame;split;[exact Stable|];change(Yl fin storage 56=Yl s storage 56);rewrite Root.
pose proof Layout as((h&os&fs&Hp&_&_&_&_&_&_&_&Trs&_&Group&_) &_).
unfold Yn in Hp;rewrite H in Hp;injection Hp as<-.
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybv _ _ _ _ _ Trs InPeer)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl s tx 32=Word(Yo q))in Field;rewrite Slot32 in Field;injection Field as Addr.
assert(I:List.In q(os++fs))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q I)as(Ready&Apart).
assert(Seg:YV q(Yo q)88)by(left;auto).
pose proof(Ydw s hp q _ _ Ready Seg)as(_&LimitQ).
assert(Jr:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx log YP).
{ left;unfold YbE;right;right;right;left;right;auto.
}
pose proof(Apart _ _ _ _ Jr Seg)as Away;unfold YU in Away.
unfold Yl;apply Write;rewrite Addr,Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Zone.
End QcwR.
Module QcwS.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qavb Qe2 Qas Qat QeO Qrz QbE Qc2 QbO QaT Qbm Qaz QZ QU Qab QN QT QJ QQ QcH Qau Qavn Qc7 Qkt Qa0 QaQ QLG QF9 Qa9 QK0 QcwH.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (YdP(YbE bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation YcQ:= (QK0.YcQ bs pl rows count bo arr tx log buf extra).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Lemma ordinary_catalog_set(s t:state 64 F) (block:bool)row tab key value ret:YcQ s ->scan s ->List.In row(if block then block_rows++[YaL]else tx_rows) ->Yl s(if block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcI key(record_key_size row)a ->exists b len,extra b len/\YD b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcQ t/\scan t/\forall b len a,extra b len ->YD b len a ->memory t a=memory s a.
Proof.
intros L Catalog In Slot M T K V Fit Query Body.
split;[exact(proj1(QK0.YeYb bs pl rows count bo arr tx log buf extra s t block row tab key value ret L In Slot M T K V Fit Query Body))|].
destruct L as(G&Bounds&Apart).
exact(withdrawal_catalog_owned_record_set s t bs pl rows count bo arr tx log buf cell directory floor block row tab key value ret extra G Catalog CellFit BufFit KeyFit In Slot M T K V Fit ltac:(intros h os fs Bl Tr Gr a Q;destruct(Query a Q)as(b&len&R&W);exists b,len;exact(conj(or_intror(or_introl R))W))Bounds Apart Body).
Qed.
Lemma ordinary_record_mark(s t:state 64 F)addr ret:mapped s ->YcQ s ->scan s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YcQ t/\ scan t/\ forall b len a,extra b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M Layout Catalog Addr[Fit Query]Run.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&Bs&_&Block&_) &_).
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block In)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(ent&fin&v&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
assert(L:YcQ ent)by(change(YcQ(Yj ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent bs 72=Word(Yo item))by(change(Yl(Yj ent)bs 72=Word(Yo item));rewrite En;exact(proj2 Slot)).
destruct(ordinary_catalog_set ent fin true YaL(Yo item)addr(n2w 1)v L(withdrawal_scan_catalog_frame s ent _ _ _ _ _ _ _ _ _ _ _ _ En Catalog)In SlotE Me T K V Fit Query Body)as(Updated&New&Keep).
split;[change(YcQ(Yj t));rewrite Exit;exact Updated|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit New)|].
intros b len a R W;change(memory(Yj t)a=memory(Yj s)a).
rewrite Exit,<-En;exact(Keep b len a R W).
Qed.
Lemma ordinary_transaction_mark(s t:state 64 F)addr:mapped s ->YcQ s ->scan s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(Yep 8 "addr",s)=(None,t) ->YcQ t/\ scan t/\ forall b len a,extra b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M Layout Catalog Addr[Fit Query]Run.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&_&Ts&_&Tx&_) &_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybv s tx _ fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 8 "addr" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&v&T&K&V&En&Body&Exit).
assert(L:YcQ ent)by(change(YcQ(Yj ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent tx 8=Word(Yo item))by(change(Yl(Yj ent)tx 8=Word(Yo item));rewrite En;exact(proj2 Slot)).
destruct(ordinary_catalog_set ent fin false row(Yo item)addr(n2w 1)v L(withdrawal_scan_catalog_frame s ent _ _ _ _ _ _ _ _ _ _ _ _ En Catalog)In SlotE Me T K V Fit Query Body)as(Updated&New&Keep).
split;[change(YcQ(Yj t));rewrite Exit;exact Updated|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit New)|].
intros b len a R W;change(memory(Yj t)a=memory(Yj s)a).
rewrite Exit,<-En;exact(Keep b len a R W).
Qed.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Local Abbreviation owns_words s t:= (forall b len a,extra b len ->YD b len a ->memory t a=memory s a).
Theorem ordinary_optional_account(s t:state 64 F)addr rv:mapped s ->YcQ s ->scan s ->query_owned extra addr ->Ya s(strlit "addr")addr -> (forall u v r,reached opt s after_block_read u ->YcQ u ->scan u ->evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->YcQ v/\scan v/\owns_words u v) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YcQ t/\scan t/\owns_words s t.
Proof.
intros M L C Q Addr Witness Run.
refine(owned_catalog_optional_observer extra(fun u=>YcQ u/\scan u/\owns_words s u)_ _ _ s t addr rv M(conj L(conj C(fun _ _ _ _ _=>eq_refl)))Q Addr _ Run).
- intros u v Frame(Lu&Cu&W);split.
+change(YcQ(Yj v));rewrite Frame;exact Lu.
+split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
intros b len a E A;change(memory(Yj v)a=memory s a);rewrite Frame;exact(W b len a E A).
- intros u v key Mu(Lu&Cu&W)Covered K Mark.
destruct(ordinary_transaction_mark u v key Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
- intros u v key r Mu(Lu&Cu&W)Covered K Mark.
destruct(ordinary_record_mark u v key r Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
- intros u v r Here(Lu&Cu&W)Body Time.
destruct(Witness u v r Here Lu Cu Body Time)as(Lv&Cv&Keep).
split;[exact Lv|split;[exact Cv|intros b len a E A;exact(eq_trans(Keep b len a E A)(W b len a E A))]].
Qed.
End OrdinaryMarks.
End Zone.
End QcwS.
Module QcwT.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QaE QiN Qa0 Qae Qaa Qau QZ Qat Qa9 Qe2 QdO QQ.
Import Parameters.
Import QK0.
Import Ast.
Import QcF7 QlH QLG QT Qe2 Qab QJ QU Qaz QaT Qac QcF8 QcwH QcwS.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Theorem ordinary_sender_jset {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:mapped s ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yl s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ forall b len a,extra b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit&Cover)Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(Y2i(Yh guestFn_jset)s s t hp log tab key value ret M H Limit ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write).
assert(Hn:Yn en next)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yl en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
}
destruct(ordinary_catalog_set bs pl rows n bo arr tx log buf cell dir floor extra Cell Buf Code en fin false row tab key value rv Le Ce Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body)as(Lf&Cf&Keep).
split;[change(YcQ bs pl rows n bo arr tx log buf extra(Yj t));rewrite Frame;exact Lf|].
split;[exact(withdrawal_scan_catalog_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Frame Cf)|].
intros b len a R W Away;change(memory(Yj t)a=memory s a);rewrite Frame;change(memory fin a=memory s a).
rewrite(Keep b len a R W);apply Write;[destruct(Bounds hp H b len R)as(_&_&Hi);destruct W;lia|exact Away].
Qed.
End Zone.
End QcwT.
Module QcwU.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QaE QiN QbE Qa0 Qau QZ Qat Qa9 Qe2 QdO QQ.
Import Parameters.
Import QK0.
Import Ast.
Import QLG QT Qe2 Qab QJ Qaz QaT QcF8 QcF9 QEC Qa0 QaA.
Import extra.
Import QcFA QcwH QcwR QcwT.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Theorem ordinary_sender_write_call {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:mapped s ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->query_owned extra key ->evaluate(YGm TransactionWrite expr out,s)=(None,t) ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals t)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ (forall storage,Yl s tx 32=Word storage ->Yl t tx 32=Word storage/\ Yl t storage 56=Yl s storage 56) /\ forall b len a,extra b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybv _ _ _ _ _ Tr Member)as(xs&item&ys&Eq&Slot&_).
set(tab:=Yo item)in*.
assert(Dst:eval s(YGo TransactionWrite)=Some(ValWord tab))by(exact(YEi s "ts" tx 16 tab Ts Slot)).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YGo TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
destruct(ordinary_sender_jset en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Q Body)as(Lz&Cz&Keep).
pose proof(ordinary_sender_jset_storage en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Q Body)as(Jz&Capz&Storage).
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|exact(conj Jz(conj Capz(conj Storage Keep)))]].
Qed.
End Zone.
End QcwU.
Module QcwV.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qas QED QaE QiN QbE Qa0 Qau QZ Qat Qa9 Qe2 QdO QQ.
Import Parameters.
Import QK0.
Import Ast.
Import QLG QT Qe2 Qab QJ QU Qaz QaT QEC QaB Qa0.
Import extra.
Import QcFA Q9g QbQJ Q3u Qdr Qab3 Qaj Qaaz QRR QaB QcL Qic QcFB QcwH QcwU QcwN.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Local Abbreviation layout:= (YcQ bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition sender_commit_invariant(s:state 64 F):=layout s/\scan s/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ Yl s tx 32=Word storage/\ YeB s storage.
Theorem ordinary_sender_commit(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->query_owned extra key ->sender_commit_invariant s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->sender_commit_invariant t/\ forall b len a,extra b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run.
set(kept:=fun u:state 64 F=>forall b len a,extra b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory u a=memory s a).
set(P:=fun u:state 64 F=>exists v,mapped v/\Yx u=Yx v/\memaddrs u=memaddrs v/\be u=be v/\sender_commit_invariant v/\kept v).
assert(Get:forall u,P u ->sender_commit_invariant u/\kept u).
{ intros u(v&Mv&Data&Dom&Byte& (Lv&Cv&J&Cap&Sl&Rt) &W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu&Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
unfold sender_commit_invariant,YeB,Yl,kept in*;rewrite Mem,Gl;auto 9.
}
assert(Build:forall u,mapped u ->sender_commit_invariant u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8.
}
assert(Data:Yd3R P).
{ intros u v Mem Gl Dom Be(x&Mx&D&B&E&Invx&W);exists x;unfold Yx in*;rewrite Mem,Gl,Dom,Be;auto 8.
}
apply Get;unshelve refine(Yg2I P key Data _ _ s t val ret M(Build s M Inv ltac:(intros b len a X Y Z;reflexivity))Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl)as(Sv&Root).
apply Build;[exact(YI _ _ _ _ Write Mu)|unfold sender_commit_invariant,YeB;rewrite Root;auto 8|].
intros b len a X Y Z;exact(eq_trans(Words b len a X Y Z)(W b len a X Y Z)).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
pose proof Lu as((h&os&fs&Hp&Al&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybv _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (Access&Field) &_).
assert(Empty:Y5g u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl)Rt))).
pose proof(YSH u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_);apply(Data u v(f_equal fst E)(f_equal snd E)D B Pu).
Qed.
Lemma sender_commit_frame(u v:state 64 F):Yj v=Yj u ->sender_commit_invariant u ->sender_commit_invariant v.
Proof.
intros Frame(Lu&Cu&J&Cap&Sl&Rt);split.
- change(layout(Yj v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(Yj v))(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals(Yj v))(strlit "journal_cap")=Some(ValWord(n2w YbQ)) /\ Yl(Yj v)tx 32=Word storage/\YeB(Yj v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem ordinary_sender_commit_tail(s t:state 64 F)val ret:mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->query_owned extra key ->sender_commit_invariant s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->evaluate(Ywk,s)=(Some(panSem.Return ret),t) ->sender_commit_invariant t/\ forall b len a,extra b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run.
destruct(YaG _ _ s t ret(eq_refl:falls_through(YBA(strlit "modify_state_commit") [panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u&Call&End).
destruct(Yd3X s u(strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (Yh guestFn_modify_state_commit)key val(proj1 M)ltac:(vm_compute;reflexivity)Addr Value Call)as(en&fin&rv&Body&A&V&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
destruct(ordinary_sender_commit en fin val rv Me Low Past Tx Floor Cell Buf Code Q(sender_commit_frame s en Entry Inv)A V Body)as(I&W).
pose proof(eq_trans(Ykz _ _ _ _ End)Exit)as Last.
split;[exact(sender_commit_frame fin t Last I)|].
intros b len a X Y Z;change(memory(Yj t)a=memory(Yj s)a);rewrite Last,<-Entry;exact(W b len a X Y Z).
Qed.
End SenderCommit.
End Zone.
End QcwV.
Module QcwW.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qau Qaz Qas Qab QU Qac QaQ Qag QT Qjp QKy QcwH QcwS.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Theorem ordinary_optional_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start optional s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ forall b len a,extra b len ->YD b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(ordinary_optional_account bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key s t addr rv Ms L C Q Addr _ Run).
intros u v r Here Lu Cu Body Time.
refine(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r D(reached_trans _ _ _ _ _ _ At Here)_ NB SB NF SF EF U P Lu Cu Body ltac:(lia)).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)Yefl Here));exact Nib.
Qed.
End Zone.
End QcwW.
Module QcwX.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qah Qai QQ QG QN QJ QaT Qat Qau Qaz Qas Qab QU Qac QaQ.
Import extra.
Import panLang.
Import QKy QxE Qu2 Qfv Qby Qaw QT Qic QaB QbC Qb30 QcwH QcwW.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation account:= (Yh guestFn_get_account).
Theorem ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcQ bs pl rows n bo arr tx log buf extra t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\ forall b len a,extra b len ->YD b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=YcQ bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yj v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)].
}
rewrite YxI in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykz _ _ _ _ End))as Result.
assert(Transition:Layout mid/\Catalog mid bs pl rows n bo arr tx log buf cell directory floor/\ forall base len a,extra base len ->YD base len a ->memory mid a=memory b a).
{ destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj Lb(conj Cb(fun _ _ _ _ _=>eq_refl)))].
assert(E:reached QG.entry_call start Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge].
}
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yaa _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm&Cm).
split;[exact(Y3N b mid bs pl rows n bo arr tx log buf extra hp top Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].
intros base len a Own[_ EndA];specialize(Ext hp Hp base len Own);apply Keep;lia.
}
destruct Transition as(Lm&Cm&Words);destruct(Frame mid t Result(conj Lm Cm))as(Lt&Ct).
split;[exact Lt|split;[exact Ct|]];intros base len a Own A.
change(memory(Yj t)a=memory s a);rewrite Result.
exact(eq_trans(Words base len a Own A)(Saved base len a Own A)).
Qed.
End Zone.
End QcwX.
Module QcwY.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qh9 QhW Qc1 Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qat Qaz Qas Qab QU Qac QaQ Qag QT Qjp QKy QXD Qavn Qb3M QcwH QcwS.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Theorem ordinary_optional_storage input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr storage rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start optional s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YiH tx storage s ->YiH tx storage t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut Low Above Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=YcQ bs pl rows n bo arr tx log buf extra(F:=HostMemory.HostMemory)).
set(Scan:=fun u=>withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell directory floor(F:=HostMemory.HostMemory)).
refine(proj2(proj2(owned_catalog_optional_observer extra(fun u=>Layout u/\Scan u/\YiH tx storage u)_ _ _ s t addr rv Ms(conj L(conj C Empty))Q Addr _ Run))).
- intros u v Frame(Lu&Cu&E);split;[change(Layout(Yj v));rewrite Frame;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(YiH tx storage(Yj v));rewrite Frame;exact E.
- intros u v a Mu(Lu&Cu&E)Qu A Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v a Mu Lu Cu A Qu Mark)as(Lv&Cv&_).
exact(conj Lv(conj Cv(YelV bs pl rows n bo arr tx log buf storage extra u v a Mu Lu A Qu Mark E))).
- intros u v a r Mu(Lu&Cu&E)Qu A Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v a r Mu Lu Cu A Qu Mark)as(Lv&Cv&_).
exact(conj Lv(conj Cv(YelU bs pl rows n bo arr tx log buf storage extra u v a r Mu Lu A Qu Mark E))).
- intros u v r Here(Lu&Cu&E)Body Time.
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)Yefl Here));exact Nib.
}
pose proof(reached_trans _ _ _ _ _ _ At Here)as Full.
destruct(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r D Full Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv&Cv&_).
split;[exact Lv|split;[exact Cv|]].
pose proof Lu as((h&_&_&Hp&_&High&_) &_).
apply(YelT bs pl rows n bo arr tx log buf storage extra u v h Lu Hp Low Above E).
intros x Lo End;apply(YkW u v x r(YN _ _(proj1 M)_ _ Full));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v h nib x lower r D Full Hp High End Nu ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
Qed.
End Zone.
End QcwY.
Module QcwZ.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qah Qai QQ QG QN QJ QaT Qat Qaz Qas Qab QU Qac QaQ.
Import extra.
Import panLang.
Import QKy QxE Qu2 Qfv Qby Qaw QT Qic QaB QbC Qb30 QXD Qb3M QbX Qb3N QcwH QcwW QcwY.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation account:= (Yh guestFn_get_account).
Theorem ordinary_account_storage input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr storage rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YiH tx storage s ->YiH tx storage t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Q Addr Run Cut Low Above Empty.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=YcQ(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yj v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)].
}
rewrite YxI in Run,At.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
assert(Time:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia).
pose proof(ordinary_optional_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr storage v D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get Time Low Above Empty)as Ez.
destruct(ordinary_optional_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce Q eq_refl Get Time)as(Lz&Cz&_).
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykz _ _ _ _ End))as Result.
change(YiH tx storage(Yj t));rewrite Result;change(YiH tx storage mid).
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact Ez].
assert(E:reached QG.entry_call start Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge].
}
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yaa _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
exact(YelT bs pl rows n bo arr tx log buf storage extra b mid hp Lb Ptr Low Above Ez(fun a _ H=>Keep a H)).
Qed.
End Zone.
End QcwZ.
Module Qcwa.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qah Qai QQ QG QN QJ QY Qae QaT Qat Qau Qaz Qas Qab QU Qad Qac QaQ.
Import panLang.
Import QKy Qbk QT.
Import QaM QxE ProtectedGlobal Qak QFu.
Import QET Qh5 Qfv Qb30 Qbt.
Import extra.
Import SiteTracker QbX Qb9.
Import QbXq Qaaz QbXr QyJ Qby QXD Qb3N QcF5 QcF6 QcwH QcwX QcwZ.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Theorem ordinary_sender_mutation_regions input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out(Ysh balance)s -> (forall en nib,reached Yaq out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(Ysh balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->exists mid fin,reached(Ysh balance)s Ywk mid/\ evaluate(Ywk,mid)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\clock t=clock fin/\ YcQ bs pl rows n bo arr tx log buf regions mid/\ withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\ (forall b len a,regions b len ->YD b len a ->memory mid a=memory s a) /\ Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\ forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YiH tx storage s ->YiH tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(Ysh balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Self Run)as(vs&pc&ls&rt&value&z&fin&Args&Look&Enter&Get&Next&Rest&Exit&Time).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia))as(Lz&Cz&Kz).
assert(Amount:YgOW b balance).
{ intros Bal x X;apply(YgOZ start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X.
}
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(YhkU _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yac h(n2w 56))in*.
assert(Ht:Yn mid top)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbk.reached_byte_order _ _ _ _ At);symmetry;exact(Qbk.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(Y3N b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+intros base len a Inside W.
destruct W as[Left Right].
destruct(Bounds h Hp base len Inside)as(_&_&Hi).
rewrite(Old a ltac:(lia));exact(Kz base len a Inside(conj Left Right)).
+split.
*unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
*split;[exists h;exact Copied|].
intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia) (EF en nib(reached_trans _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(YelT bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End Zone.
End Qcwa.
Module Qcwb.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qau Qaz Qas Qab QU Qac QaQ.
Import panLang.
Import Qaw QT QaI QVw.
Import QaM ProtectedGlobal Qak QFu.
Import QET Qh5 Q65 Q8p.
Import extra.
Import SiteTracker QbX Qb9.
Import QbXq Qby QXD QcF6 QcFB QbYG QaE Qu4 QcFC QcwH QcwV Qcwa.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Theorem ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price(Ysh balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall en nib,reached Yaq out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->YiH tx storage s ->evaluate(Ysh balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor regions storage t/\ w2n bs+80<=w2n log/\w2n log+YP<=w2n bo/\ forall b len a,regions b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros D start U P Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(reached_trans _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(ordinary_sender_mutation_regions input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut)as(mid&fin&Visit&Commit&Exit&Time&Lm&Cm&Words&A& (copied&V) &Root).
destruct(Y0v start price lower bo M(Yaa _ _ _ D)U P Rp ltac:(pose proof(Yas _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia)Bo)as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(YwG input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(reached_trans _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp(reached_trans _ _ _ _ _ _ Site Visit)))as Mm.
destruct(ordinary_sender_commit_tail bs pl rows n bo arr tx log buf cell dir floor regions key storage mid fin copied rv Mm ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))A V Commit)as(Ifin&W).
split;[exact(sender_commit_frame bs pl rows n bo arr tx log buf cell dir floor regions storage fin t Exit Ifin)|].
split;[lia|split;[lia|]].
intros base len a R InWord Away;change(memory(Yj t)a=memory s a);rewrite Exit;exact(eq_trans(W base len a R InWord Away)(Words base len a R InWord)).
Qed.
Theorem ordinary_returning_sender_edit input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price(Ysh balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->YiH tx storage s ->evaluate(Ysh balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->sender_commit_invariant bs pl rows n bo arr tx log buf cell dir floor regions storage t/\ forall b len a,regions b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros regions D start U P Out Price Site Bo Journal SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Bo Journal ltac:(intros en nib At Nib Low base len[[_ Hi]|[-> ->]];lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut)as(Inv&_&_&W).
exact(conj Inv W).
Qed.
End Zone.
End Qcwb.
Module Qcwc.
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
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qau Qaz Qas QZ Qab QU Qac QaQ.
Import panLang.
Import Qaw QT QaI QVw.
Import QaM ProtectedGlobal Qak QFu.
Import QkC QET Qh5 Q9g Q65 Qbl Q8p QaU.
Import extra.
Import Qbf QaXr QdG SiteTracker QyX Qfc Qh0 QbX Qb9.
Import Qb3K Qb34 QKG Qby QbYG QaE Qdr QcFC Qb3O QLV QrH QeS Qc0 QXD Qb3J QbXq QcFD QcwH QcwQ Qcwb QcwN.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation cut:= (before_mark Yfk YqS).
Local Definition edit_name(balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Local Definition edit_args(balance:bool):list(exp 64):=if balance then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Local Definition edit_params(balance:bool):=if balance then[(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])]else[(strlit "addr",One)].
Local Definition allowed f:=bool_decide(f=edit_name false) ||bool_decide(f=edit_name true) ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control YRz allowed cut=true/\ (keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true.
Proof.
vm_compute;split;reflexivity.
Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=[edit_args balance] /\ FLOOKUP Yi(edit_name balance)=Some(edit_params balance,(Ysh balance,One)).
Proof.
destruct balance;vm_compute;split;reflexivity.
Qed.
Theorem ordinary_edits_regions(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price YqS s ->caller_path Yfk YeH e YqS s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall b len,regions b len ->w2n bs<=w2n b) -> (forall u v,memory v=memory u ->watch u ->watch v) -> (forall balance u v r,reached Ygv price(Ysh balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(Ysh balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YP<=w2n bo -> (forall b len a,regions b len ->YD b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory v a=memory u a) ->watch u ->watch v) -> (forall u v r,reached Ygv price Ytc u ->evaluate(Ytc,u)=(Some(panSem.Return r),v) -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wdata Wedit Wprice Init StartW.
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp Site))as Ms.
destruct(YBE _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAg _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(Y0v start price lower bo M(Yaa _ _ _ D)U P Rp ltac:(pose proof(Yas _ _ _ _ Site);pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yj v=Yj u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|exact(Wdata u v(f_equal(@memory _ _)Fr)Wu)].
split;[change(YcQ bs pl rows n bo arr tx log buf regions(Yj v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(YiH tx storage(Yj v));rewrite Fr;exact Eu.
}
assert(Calls:YlE cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Y8 _ _ _ _ At)as R;pose proof(YeF cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y63 Yfk YqS s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yj u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yj z)eq_refl).
pose proof(Ydb _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(Ygi _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(YjI _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaP _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Inner Bo(proj1(Names _ _ Inner))ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))as((Lz&Cz&_&_&Sl&Root) &_&JournalEnd&Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)].
}
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N||apply bool_decide_spec in B; [exact(Edit false N)|exact(Edit true B)].
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Ytc,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out(reached_trans _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split;[|exact(Wprice en z val Inner Exec High Wu)].
exact(conj Lz(conj Cz(YelT bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(Yb3 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split;[|exact(Wdata en z(f_equal fst Data)Wu)].
split;[exact Lz|split;[exact Cz|]];unfold YiH,YeB,Yl;rewrite(f_equal fst Data:memory z=memory en);exact Empty.
}
apply(Frame(Yj last)e(eq_sym Last)).
refine(Y2S _ s pair(proj1 Ms)YRz allowed Calls _ _(proj1 edits_checked)s last _(lr0 _ _)Before Logic.I(Frame s(Yj s)eq_refl(conj Init StartW))).
intros p Sp;apply Ydrv;exact(YcrB cut s pair p Sp).
Qed.
Theorem ordinary_edits_preserve_region input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price YqS s ->caller_path Yfk YeH e YqS s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall b len,regions b len ->w2n bs<=w2n b) ->inv s ->inv e/\ forall b len a,regions b len ->YD b len a ->w2n bo<=w2n a ->memory e a=memory s a.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above High Init.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->YD b len a ->w2n bo<=w2n a ->memory v a=memory s a).
apply(ordinary_edits_regions watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above High).
- intros u v Eq W b len a Own A Lo;rewrite Eq;exact(W b len a Own A Lo).
- intros balance u v r R Jv Name I Run Time End Words W b len a Own A Lo.
rewrite(Words b len a Own A ltac:(lia));exact(W b len a Own A Lo).
- intros u v r R Run Words W b len a Own A Lo.
rewrite(Words a ltac:(lia));exact(W b len a Own A Lo).
- exact Init.
- intros b len a Own A Lo;reflexivity.
Qed.
Theorem ordinary_edits_observed(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price YqS s ->caller_path Yfk YeH e YqS s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage -> (forall u v,memory v=memory u ->watch u ->watch v) -> (forall balance u v r,reached Ygv price(Ysh balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(Ysh balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->watch u ->watch v) -> (forall u v r,reached Ygv price Ytc u ->evaluate(Ytc,u)=(Some(panSem.Return r),v) ->watch u ->watch v) ->inv s ->watch s ->inv e/\watch e.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Wdata Wedit Wprice Init StartW.
apply(ordinary_edits_regions watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above ltac:(intros b len[[_ Hi]|[-> ->]];lia)Wdata).
- intros balance u v r R Jv Name I Run Time _ _;exact(Wedit balance u v r R Jv Name I Run Time).
- intros u v r R Run _;exact(Wprice u v r R Run).
- exact Init.
- exact StartW.
Qed.
Theorem ordinary_edits_to_environment input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price YqS s ->caller_path Yfk YeH e YqS s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->inv s ->inv e.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Init.
exact(proj1(ordinary_edits_observed(fun _=>True)input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above ltac:(auto)ltac:(auto)ltac:(auto)Init Logic.I)).
Qed.
End Zone.
End Qcwc.
Module Qcwd.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO Qe2 Qah QQ QG QN QJ QY QaT Qat Qau Qaz Qas Qab Qac QaQ Qa9 Qio Qr5 Qbe.
Import panLang.
Import QT QVw Q65 Qu4 Qb9 QcY8 Q6A QcwH.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_get_code).
Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (YcQ bs pl rows n bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YE bs).
End Code.
Theorem admission_get_code_regions input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body s ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (w2n bs<=w2n(YE bs) ->regions(YE bs)64) ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YcQ bs pl rows n bo arr tx log buf regions t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ forall b len a,regions b len ->YD b len a -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory s a.
Proof.
intros D start Out Site Cell Buf Early End Own Layout Scan Run.
pose proof Layout as(Group&_).
destruct(Yo3 input ctxt s0 k out body s D Out Site)as(block&Name&Key).
pose proof Group as(_&_&_&_&_&_&_&_&Bs&_);rewrite Bs in Name;injection Name as<-.
pose proof(YwG input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YelP bs pl rows n bo arr tx log buf regions s t rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))Layout(Own ltac:(lia))Key ltac:(lia)ltac:(lia)Run)as(L&Keep).
destruct(Yibo input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor read_zone Cell Buf Early End D Out Site Group Scan Run)as(_&S).
exact(conj L(conj S Keep)).
Qed.
Theorem admission_get_code input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)sender in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body s ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YcQ bs pl rows n bo arr tx log buf regions t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ forall b len a,regions b len ->YD b len a -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory s a.
Proof.
intros regions D start Out Site Cell Buf Early End.
apply(admission_get_code_regions input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions D Out Site Cell Buf Early End).
intro Low;left;split;[apply active_key_region|exact Low].
Qed.
End Zone.
End Qcwd.
Module Qcwe.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO Qe2 Qah QQ QG QN QJ QY QaT Qat Qau Qaz Qas Qab Qac QaQ.
Import panLang.
Import QT QVw.
Import QaM ProtectedGlobal Qak QFu.
Import Q9I Q9J QET Qh5 Q2a Q9g Q65 Q8p.
Import extra.
Import Qb39 Qb3J Q6A Qbf QaXr QdG SiteTracker QyX Qfc Qh0 QbX Qb9.
Import Qb3K QcwH Qcwd QcwQ QcwN.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Local Definition allowed f:=bool_decide(f=strlit "get_code") ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control YRz allowed checked_account_tail=true.
Proof.
vm_compute;reflexivity.
Qed.
Theorem ordinary_admission_suffix_regions(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):let pair:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\watch u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (w2n bs<=w2n(YE bs) ->regions(YE bs)64) -> (forall u v,memory v=memory u ->watch u ->watch v) -> (forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->YcQ bs pl rows n bo arr tx log buf regions u ->watch u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) -> (forall b len a,regions b len ->YD b len a -> (w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory v a=memory u a) ->watch v) -> (forall u v r,reached checked_account_tail s Ytc u ->evaluate(Ytc,u)=(Some(panSem.Return r),v) ->YcQ bs pl rows n bo arr tx log buf regions u -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros pair D start Out Site Floor Cell Buf Early End Own DataWatch CodeWatch PriceWatch Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,Yj v=Yj u ->pair u ->pair v).
{ intros u v Fr(L&C&W);split;[change(YcQ bs pl rows n bo arr tx log buf regions(Yj v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|exact(DataWatch u v(f_equal(@memory _ _)Fr)W)].
}
assert(Calls:YlE checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(Y8 _ _ _ _ At)as R;pose proof(YeF _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yj u)en eq_refl AtU)as(L&Scan&W).
apply(Frame z(Yj z)eq_refl).
destruct Call as(vs&Args&Look&Tick);pose proof(Ydb _ _ _ _(proj1 Ms)At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yh guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code_regions input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out Inner Cell Buf Early End Own L Scan Exec)as(Lz&Cz&Words);exact(conj Lz(conj Cz(CodeWatch en z val Inner Me L W Exec Words))).
+apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Ytc,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions D Out Inner Floor L Scan Exec)as(Lz&Cz&Keep);exact(conj Lz(conj Cz(PriceWatch en z val Seen Exec L Keep W))).
- rewrite Cu in Look;pose proof(Yb3 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz);exact(conj Lz(conj Cz(DataWatch en z(f_equal fst Data)W))).
}
apply(Frame(Yj t)t eq_refl).
refine(Y2S _ s pair(proj1 Ms)YRz allowed Calls _ _ checked_tail s t _(lr0 _ _)Run Logic.I(Frame s(Yj s)eq_refl Initial)).
intros p Sp;apply Ydrv;exact(YcrB checked_account_tail s pair p Sp).
Qed.
Theorem ordinary_admission_suffix_words input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor(regions:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (w2n bs<=w2n(YE bs) ->regions(YE bs)64) ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->YcQ bs pl rows n bo arr tx log buf regions t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor/\ forall b len a,regions b len ->YD b len a ->w2n bs<=w2n a ->w2n(YE bs)+52<=w2n a ->memory t a=memory s a.
Proof.
intros D start Out Site Floor Cell Buf Early End Own Run L C.
set(watch:=fun v:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->YD b len a ->w2n bs<=w2n a ->w2n(YE bs)+52<=w2n a ->memory v a=memory s a).
apply(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions D Out Site Floor Cell Buf Early End Own).
- intros u v Eq W b len a O A Lo Hi;rewrite Eq;exact(W b len a O A Lo Hi).
- intros u v r R Mu Lu W Exec Words b len a O A Lo Hi.
rewrite(Words b len a O A(or_intror Hi));exact(W b len a O A Lo Hi).
- intros u v r R Exec Lu Words W b len a O A Lo Hi.
rewrite(Words a Lo);exact(W b len a O A Lo Hi).
- exact Run.
- exact(conj L(conj C(fun _ _ _ _ _ _ _=>eq_refl))).
Qed.
Theorem ordinary_admission_suffix_calls(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in let pair:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\watch u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall u v,memory v=memory u ->watch u ->watch v) -> (forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->YcQ bs pl rows n bo arr tx log buf regions u ->watch u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v) -> (forall u v r,reached checked_account_tail s Ytc u ->evaluate(Ytc,u)=(Some(panSem.Return r),v) ->YcQ bs pl rows n bo arr tx log buf regions u -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End DataWatch CodeWatch PriceWatch Run Init.
refine(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions D Out Site Floor Cell Buf Early End _ DataWatch _ PriceWatch Run Init).
- intro Low;left;split;[apply Qio.active_key_region|exact Low].
- intros u v r R Mu L W Exec _;exact(CodeWatch u v r R Mu L W Exec).
Qed.
Theorem ordinary_admission_suffix_observed(watch:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in let pair:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\watch u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall u v,memory v=memory u ->watch u ->watch v) -> (forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->YcQ bs pl rows n bo arr tx log buf regions u ->watch u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v) -> (forall u v,YcQ bs pl rows n bo arr tx log buf regions u -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v) ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End DataWatch CodeWatch PriceWatch Run Initial.
exact(ordinary_admission_suffix_calls watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key D Out Site Floor Cell Buf Early End DataWatch CodeWatch(fun u v r _ _ L Keep W=>PriceWatch u v L Keep W)Run Initial).
Qed.
End Zone.
End Qcwe.
Module Qcwf.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qaz Qas QZ Qab QU Qac QaQ.
Import panLang.
Import Qzn Qbk QT QVw.
Import QaM ProtectedGlobal Qak QFu.
Import Q9I Q9J QET Qh5 Q2a Q9g Q65 Q8p Q15 Qfv Qb30 QS3 Qbt Qji QaU.
Import extra.
Import Qb39 Qb3K QXD Qb3N QcFJ Qio Qr5 Qb3J Qdr Qu4 Qb9 QcFK QcwH QcwX QcwZ QcwN Qcwe.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Local Example first_check_lookup:YelI=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof.
reflexivity.
Qed.
Local Example first_check_prefix:prefix_target(YfK "acct")[strlit "sender"]check=Some YelI/\ arithmetic_prefix(YfK "acct")check=true.
Proof.
vm_compute;split;reflexivity.
Qed.
Theorem ordinary_check_storage input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key storage rv:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n buf+64<=w2n tx ->w2n c+8<=w2n bs ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->w2n tx+72<=w2n storage ->YiH tx storage s ->YcQ bs pl rows n bo arr tx log buf regions t/\ withdrawal_scan_catalog t bs pl rows n bo arr tx log buf c dir floor/\YiH tx storage t.
Proof.
intros regions D start U P Out Site Run Cut SB Order KeyFit Fl Tx Buf Low Fit Q Sender Layout Scan Above Empty.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct first_check_prefix as(Prefix&Pure).
destruct(Yhh _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykq _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(YdNa _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(YelJ input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite first_check_lookup in Sub,Seen.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbk.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbk.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(Ee:YiH tx storage en).
{ change(YiH tx storage seen);unfold YiH,YeB,Yl;rewrite(f_equal fst Data:memory seen=memory s);exact Empty.
}
pose proof(ordinary_account_storage input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia)ltac:(lia)Above Ee)as Em.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&_).
assert(Cq:withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)).
assert(DataWatch:forall u v:state 64 HostMemory.HostMemory,memory v=memory u ->YiH tx storage u ->YiH tx storage v).
{ intros u v Mem E;unfold YiH,YeB,Yl;rewrite Mem;exact E.
}
assert(CodeWatch:forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->YcQ bs pl rows n bo arr tx log buf regions u ->YiH tx storage u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->YiH tx storage v).
{ intros u v r Visit Mu Lu Eu CodeRun.
destruct(Yo3 input ctxt s0 k out _ u D Out Visit)as(block&Global&Key).
pose proof Lu as((_&_&_&_&_&_&_&_&BlockName&_) &_);rewrite BlockName in Global;injection Global as<-.
pose proof(YwG input ctxt s0 k out _ u _ _ D Out Visit BlockName Key)as Ord.
assert(Own:regions(YE bs)64)by(left;split;[apply active_key_region|lia]).
exact(Yhkc storage bs pl rows n bo arr tx log buf regions u v r Mu Lu Own Key ltac:(lia)ltac:(lia)CodeRun Above Eu).
}
assert(PriceWatch:forall u v:state 64 HostMemory.HostMemory,YcQ bs pl rows n bo arr tx log buf regions u -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->YiH tx storage u ->YiH tx storage v).
{ intros u v Lu High Eu;pose proof Lu as((h&_&_&H&_) &_).
exact(YelT bs pl rows n bo arr tx log buf storage regions u v h Lu H ltac:(lia)Above Eu(fun a L _=>High a L)).
}
destruct(ordinary_admission_suffix_observed(YiH tx storage)input ctxt s0 k out q last rv bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Site Next)ltac:(lia)Low Buf KeyFit Tx DataWatch CodeWatch PriceWatch Rest(conj Lm(conj Cq Em)))as(Lt&Ct&Et).
pose proof(eq_trans Fm Exit)as Frame.
split;[change(YcQ bs pl rows n bo arr tx log buf regions(Yj t));rewrite Frame;exact Lt|].
split;[exact(withdrawal_scan_catalog_frame last t _ _ _ _ _ _ _ _ _ _ _ _ Frame Ct)|].
change(YiH tx storage(Yj t));rewrite Frame;exact Et.
Qed.
End Zone.
End Qcwf.
Module Qcwg.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qai QG QN QJ QaT Qat Qau Qaz Qas Qaa QZ Qab QU QaQ.
Import extra.
Import panLang.
Import Qby QT Qb30 QcFE QcwH QcwX.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation account:= (Yh guestFn_get_account).
Theorem ordinary_account_header_cells input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start account s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n bs<=w2n bo ->w2n bs<=floor -> (forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t -> (forall off,List.In off[48;56] ->Yl t pl off=Yl s pl off) /\ (forall off,List.In off[56;64] ->Yl t bo off=Yl s bo off).
Proof.
intros D start At Nib NB SB PB BO Floor EF Cell Buf Key U P L C(Fit&Cover)Name Run Cut.
pose proof(YhkW s bs pl rows n bo arr tx log buf extra L)as Lh.
set(reg:=YhkV extra pl bo)in*.
assert(Q:query_owned reg addr).
{ split;[exact Fit|intros a A;destruct(Cover a A)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W)].
}
assert(EFh:forall b len,reg b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len[R|[[-> ->]|[-> ->]]];[exact(EF b len R)|lia|lia].
}
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor reg nib addr rv D At Nib ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)EFh Cell Buf Key U P Lh C Q Name Run Cut)as(_&_&Words).
destruct Lh as((hp&os&fs&Hp&_) &Bound&_).
assert(Pl:reg pl 64)by(right;left;auto).
assert(Bo:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Pl)as Pfit;pose proof(Bound hp Hp bo 72 Bo)as Bfit.
split;intros off I;unfold Yl;[apply(Words pl 64 _ Pl)|apply(Words bo 72 _ Bo)];cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Zone.
End Qcwg.
Module Qcwh.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qaz Qas QZ Qab QU Qac QaQ.
Import panLang.
Import Qzn Qbk QT QaI QVw.
Import QS2 QaM ProtectedGlobal Qak QFu.
Import QkC Q9I Q9J QET Qh5 Q2a Q9g Q65 QWQ Q8p Qb30 Qbt.
Import extra.
Import Qb39 Qb3J SiteTracker QbX Qb9.
Import Qb3K QKG Qb3L QyJ Qb3O Qb3N QXD Qdr QcFE QcFG QcFH QdZ QcFI QcwH QcwX QcwZ QcwN Qcwg.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "acct").
Theorem ordinary_second_account_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Yun p ->caller_path Yfk YeH e Yun p ->lower<=clock e ->w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YE bs)+52<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->YcQ bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->w2n tx+72<=w2n storage ->YiH tx storage p ->exists bound,reached Yun p YqS bound/\ caller_path Yfk YeH e YqS bound/\ Ya bound(strlit "sender")key/\YcQ bs pl rows n bo arr tx log buf regions bound/\ withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\YiH tx storage bound/\ (Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->YVc p bound pl bo).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Above Empty.
destruct ProofBatch0076.Qb3O.shape_checks as(First&Pure&Slots&Shape).
destruct(YxQ mark Yfk _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(YdNa _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yzk _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YSE Yfk YeH e s(strlit "acct")One(strlit "get_account") [Var Local(strlit "sender")]YqS eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yaq out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto].
}
rewrite(proj1 Ms)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YGE input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp))) (Qbk.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
destruct(ordinary_account_return input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia))as(Lz&Cz&_).
assert(Ee:YiH tx storage en).
{ change(YiH tx storage s);unfold YiH,YeB,Yl;rewrite(f_equal fst Data:memory s=memory p);exact Empty.
}
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee)as Ez.
split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact Ez|]]].
intros Ord Sp Pl Bo.
destruct(Yhka input ctxt s0 k out _ en pl D Out Here Ord)as(nib2&N2&Nb).
rewrite Nib in N2;injection N2 as<-.
pose proof(ordinary_account_header_cells input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ Out Here)Nib Nb Sp ltac:(lia)Bo ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia))as Cells.
change(YVc p z pl bo);apply(YhkZ p en z pl bo);[|exact Cells].
change(YVc p s pl bo);split;intros off I;unfold Yl;rewrite(f_equal fst Data:memory s=memory p);reflexivity.
Qed.
End Zone.
End Qcwh.
Module Qcwi.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qc1 Qan Qai QG QN QJ QaT Qat Qau Qaz Qas Qaa QZ Qab QU QaQ.
Import panLang.
Import QT QVw.
Import QaM ProtectedGlobal Qak QFu.
Import QET Qh5 Q65 Q8p.
Import extra.
Import SiteTracker QbX Qb9.
Import QbXq Qby QXD QcFC QcFE QcFG QcFH QdZ QcFM QcwH Qcwb.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Theorem ordinary_sender_edit_header_cells input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price(Ysh balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n tx+72<=w2n storage ->YiH tx storage s ->evaluate(Ysh balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YVc s t pl bo.
Proof.
intros regions D start U P Out Price Site Bo Journal NOrder Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut.
pose proof(YhkW s bs pl rows n bo arr tx log buf regions Layout)as Lh.
set(reg:=YhkV regions pl bo)in*.
assert(Qh:query_owned reg key).
{ destruct Q as(F&Cover);split;[exact F|intros a W;destruct(Cover a W)as(b&len&R&In);exists b,len;exact(conj(or_introl R)In)].
}
assert(EF:forall en nib,reached Yaq out(Yh guestFn_get_account)en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->forall b len,reg b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros en nib At Nib NB b len R;destruct(Yhka input ctxt s0 k out _ en pl D Out At NOrder)as(other&Name&Bound).
rewrite Nib in Name;injection Name as<-.
destruct R as[[[_ Hi]|[-> ->]]|[[-> ->]|[-> ->]]];lia.
}
destruct(ordinary_sender_edit_regions input ctxt s0 k out price s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key storage reg D U P Out Price Site Bo Journal EF ltac:(lia)Bs Arr Floor Tx Cell Buf Code Fit Qh Addr Lh Scan Above Empty Run Cut)as(_&LogStart&LogEnd&W).
destruct Lh as((hp&os&fs&Hp&_) &Bound&_).
assert(Preg:reg pl 64)by(right;left;auto).
assert(Breg:reg bo 72)by(right;right;auto).
pose proof(Bound hp Hp pl 64 Preg)as Pfit;pose proof(Bound hp Hp bo 72 Breg)as Bfit.
split;intros off I;unfold Yl;[apply(W pl 64 _ Preg)|apply(W bo 72 _ Breg)];cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Zone.
End Qcwi.
Module Qcwj.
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
Import QK0 QLG QdO Qe2 Qan Qai QG QN QJ QY QaT Qat Qaz Qas Qaa QZ Qab QU QaQ.
Import panLang.
Import QT QVw.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import QET Qh5 Q65 Qbl Q8p.
Import extra.
Import SiteTracker QyX QbX Qb9.
Import Qb34 QKG Qby Qb3O QXD QbXq QcFD QcFM QcFG QcFF Qgn QdZ QcFN QcwH Qcwc Qcwi.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation cut:= (before_mark Yfk YqS).
Theorem ordinary_edits_header_cells input ctxt s0 k out m price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv price ->reached Ygv price YqS s ->caller_path Yfk YeH e YqS s ->lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached QG.entry_call start(Ydv false)m ->reached(Ydv false)m Ygv price ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->inv s ->YVc s e pl bo.
Proof.
intros regions inv D start U P Out Price Site Path Cut Bo J AtM FromM Digit Ord Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Init.
set(watch:=fun v=>YVc s v pl bo).
assert(Data:forall u v,memory v=memory u ->watch u ->watch v).
{ intros u v H(A&B);split;intros off I;unfold Yl;rewrite H;[exact(A off I)|exact(B off I)].
}
assert(Edit:forall balance u v r,reached Ygv price(Ysh balance)u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->inv u ->evaluate(Ysh balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->watch u ->watch v).
{ intros balance u v r R Journal Name(L&Scan&Empty)Exec Time W.
apply(YhkZ s u v pl bo W).
exact(ordinary_sender_edit_header_cells input ctxt s0 k out price u v lower balance r bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price R Bo Journal Ord Sp Pl Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec Time).
}
assert(Blob:forall u v r,reached Ygv price Ytc u ->evaluate(Ytc,u)=(Some(panSem.Return r),v) ->watch u ->watch v).
{ intros u v r R Exec W;apply(YhkZ s u v pl bo W).
pose proof(YhkY input ctxt s0 k m u v r pl D AtM(reached_trans _ _ _ _ _ _ FromM R)Digit Exec)as Keep.
destruct Init as(((hp&_&_&H&_&_&_&_&_&_&_&_&_&_&Bnd) &_) &_).
pose proof(Bnd bo 72 ltac:(left;right;right;right;left;left;right;left;auto))as Bound.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
}
exact(proj2(ordinary_edits_observed watch input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage D U P Out Price Site Path Cut Bo J ltac:(lia)Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Data Edit Blob Init(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))).
Qed.
End Zone.
End Qcwj.
Module Qcwk.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QdO Qe2 QQ QG QN QJ QY QaT Qat Qaz Qas Qaa QZ Qab QaQ.
Import panLang.
Import QT QVw.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import Q9I Q9J QET Qh5 Q2a Q65 Q8p.
Import extra.
Import Qb39 Qb3J SiteTracker QyX QbX Qb9.
Import Qb3K QcFF Qgn Qu4 Qr5 Qio QcFG QcwH Qcwe.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Theorem ordinary_admission_suffix_cells input ctxt s0 k out m s t rv bs pl rows n bo arr tx log buf c dir floor key:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out checked_account_tail s ->reached QG.entry_call start(Ydv false)m ->reached(Ydv false)m checked_account_tail s ->Yis start pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bs<=floor ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n tx ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->YVc s t pl bo.
Proof.
intros regions D start Out Site At Path Digit Pl BoOrder Floor Low Buf Key Order Tx L C Run.
set(watch:=fun v=>YVc s v pl bo).
assert(Data:forall u v,memory v=memory u ->watch u ->watch v).
{ intros u v H(A&B);split;intros off I;unfold Yl;rewrite H;[exact(A off I)|exact(B off I)].
}
assert(Code:forall u v r,reached Yaq out(Yh guestFn_get_code)u ->mapped u ->YcQ bs pl rows n bo arr tx log buf regions u ->watch u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->watch v).
{ intros u v r Visit Mu Lu Wu Cr.
destruct(Yo3 input ctxt s0 k out _ u D Out Visit)as(owner&Bs&Sk).
pose proof Lu as((_&_&_&_&_&_&_&_&B&_) &_);rewrite B in Bs;injection Bs as<-.
pose proof(YwG input ctxt s0 k out _ u _ _ D Out Visit B Sk)as Bound.
assert(Own:regions(YE bs)64)by(left;split;[apply active_key_region|lia]).
apply(YhkZ s u v pl bo Wu).
exact(YhkX u v r bs pl rows n bo arr tx log buf regions Mu Lu Own Sk Pl ltac:(lia)Key ltac:(lia)Cr).
}
assert(Price:forall(u v:state 64 HostMemory.HostMemory)r,reached checked_account_tail s Ytc u ->evaluate(Ytc,u)=(Some(panSem.Return r),v) ->YcQ bs pl rows n bo arr tx log buf regions u -> (forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Visit Exec Lu High Wu;apply(YhkZ s u v pl bo Wu).
pose proof(YhkY input ctxt s0 k m u v r pl D At(reached_trans _ _ _ _ _ _ Path Visit)Digit Exec)as Keep.
split;intros off I;cbn[List.In]in I;destruct I as[<-|[<-|[]]];unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt arr);lia);lia.
}
destruct(ordinary_admission_suffix_calls watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf c dir floor key D Out Site Floor Low Buf ltac:(lia)Tx Data Code Price Run(conj L(conj C(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))) )as(_&_&W).
exact W.
Qed.
End Zone.
End Qcwk.
Module Qcwl.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ QY QaT Qat Qaz Qas QZ Qab QU Qac QaQ.
Import panLang.
Import Qzn Qbk QT QVw.
Import QaM Qnx ProtectedGlobal Qak QFu.
Import Q9I Q9J QET Qh5 Q2a Q9g Q65 Q8p Q15 Qfv Qb30 Qbt Qji QaU.
Import extra.
Import Qb39 Qb3K Qr5 Qb3J Qb9 QcFE QcFG QcFH QdZ Qgn QcFL QcwH QcwX QcwN Qcwg Qcwk.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Local Example first_check_lookup:YelI=DecCall(strlit "acct")One(strlit "get_account")[Var Local(strlit "sender")]checked_account_tail.
Proof.
reflexivity.
Qed.
Local Example first_check_prefix:prefix_target(YfK "acct")[strlit "sender"]check=Some YelI/\ arithmetic_prefix(YfK "acct")check=true.
Proof.
vm_compute;split;reflexivity.
Qed.
Theorem ordinary_check_header_cells input ctxt s0 k out m s t lower bs pl rows n bo arr tx log buf c dir floor key rv:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->reached QG.entry_call start(Ydv false)m ->reached(Ydv false)m check s ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n(YE bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n buf+64<=w2n tx ->w2n c+8<=w2n bs ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->YcQ bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->YVc s t pl bo.
Proof.
intros regions D start U P Out Site Run Cut AtM FromM Digit NOrder Sponge Pl Bo KeyFit Order Fl Tx Buf Low Fit Q Sender Layout Scan.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct first_check_prefix as(Prefix&Pure).
destruct(Yhh _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)as(seen&done_&Path&Seen&Slots&Sub).
destruct(Ykq _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(YdNa _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yhka input ctxt s0 k out _ seen pl D Out(reached_trans _ _ _ _ _ _ Site Seen)NOrder)as(nib&Nib&Nlo).
rewrite first_check_lookup in Sub,Seen.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Seen Sub)as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaP _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))ltac:(rewrite(Qbk.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbk.reached_byte_order _ _ _ _ At))Layout Scan)as(Ls&Cs).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(ordinary_account_header_cells input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib Nlo Sponge ltac:(lia)Bo ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as Head.
destruct(ordinary_account_return input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value D(reached_trans _ _ _ _ _ _ At Enter)Nib ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)Low Buf ltac:(lia)U P Ls Ce Q Name Get ltac:(cbn in Time;lia))as(Lm&Cm&_).
assert(Cq:withdrawal_scan_catalog q bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm)).
pose proof(ordinary_admission_suffix_cells input ctxt s0 k out m q last rv bs pl rows n bo arr tx log buf c dir floor key D Out(reached_trans _ _ _ _ _ _ Site Next)AtM(reached_trans _ _ _ _ _ _ FromM Next)Digit Pl Bo ltac:(lia)Low Buf KeyFit Order Tx Lm Cq Rest)as Tail.
pose proof(eq_trans Fm Exit)as Frame.
change(YVc s(Yj t)pl bo);rewrite Frame.
apply(YhkZ s q last pl bo);[|exact Tail].
change(YVc s mid pl bo).
apply(YhkZ s en mid pl bo);[|exact Head].
change(YVc s seen pl bo);split;intros off I;unfold Yl;rewrite(f_equal fst Data:memory seen=memory s);reflexivity.
Qed.
End Zone.
End Qcwl.
Module Qcwm.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qat Qaz Qas Qab QU QaQ.
Import panLang.
Import Qaw QT QaI QVw.
Import QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QkC Q9I Q9J QET Qh5 Q2a Q65 Q8p.
Import extra.
Import Qb39 Qb3J SiteTracker QbX Qb9.
Import Qb3K Qb34 QKG Qb3L QcFD QcFI QcFK QXD QbYG QcFG QcFL QcFN QdZ Qgn QcFO QcwH Qcwc Qcwf Qcwh Qcwj Qcwl.
  Section Zone.
Context {read_zone:ReadZone}.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation mark:=(YfK "sender").
Local Abbreviation check:= (Yh guestFn_check_transaction).
Theorem ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage:let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in let inv:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf regions u/\ withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor/\YiH tx storage u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out Ygv p ->caller_path Yfk YeH e Ygv p ->lower<=clock e ->FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->w2n tx+72<=w2n storage ->inv p ->inv e/\ (forall m,reached QG.entry_call start(Ydv false)m ->reached(Ydv false)m Ygv p ->Yis start pl ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n bo ->w2n bo+88<=w2n arr ->YVc p e pl bo).
Proof.
intros regions inv D start U P Out Site Path Cut Bo J SB Bs Arr Floor Tx Low Buf Code Fit Q Sender Above(Lp&Cp&Ep).
destruct(YSE Yfk YeH e p(strlit "price")(Comb[One;One;One;One]) (strlit "check_transaction")Yaer Yun eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yal p _ _ _ _ _ _ _ _ C ProofBatch0076.Qb3L.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Qb3L.YemB p vs check ls rt C Args Look)).
assert(Here:reached Yaq out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)).
}
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(ordinary_check_storage input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key storage value D U P Out Here Run ltac:(lia)SB ltac:(lia)Code Floor Tx Buf Low Fit Q Se Lp Ce Above Ep)as(Lz&Cz&Ez).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
assert(Re:reached Ygv p Yun bound)by(eapply reached_child;[apply reached_root|exact Edge]).
assert(Cb:withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor)by(exact(withdrawal_scan_catalog_frame z bound _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Sb:Ya bound(strlit "sender")key)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender).
destruct(ordinary_second_account_observed input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Out(reached_trans _ _ _ _ _ _ Site Re)Tail Cut SB ltac:(lia)ltac:(lia)Floor Tx Low Buf Fit Q Sb Lz Cb Above Ez)as(q&Seen&Way&Send&Lq&Cq&Eq&QWords).
pose proof(reached_trans _ _ _ _ _ _ Re Seen)as Second.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Y0v start p lower bo M(Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out Site)ltac:(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)as(scratch&actual&_&_&Names).
destruct(Names _ _(reached_root Ygv p))as(Jp&_);rewrite J in Jp;injection Jp as<-.
split.
- exact(ordinary_edits_to_environment input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Out Site Second Way Cut Bo(proj1(Names _ _ Second))SB Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Send Above(conj Lq(conj Cq Eq))).
- intros m Rm From Digit Nb Sp Pl Kfit Gap.
assert(AtEn:reached Ygv p check en)by(eapply reached_child;[apply reached_root|eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick))]).
pose proof(ordinary_check_header_cells input ctxt s0 k out m en z lower bs pl rows n bo arr tx log buf c dir floor key value D U P Out Here Run ltac:(lia)Rm(reached_trans _ _ _ _ _ _ From AtEn)Digit Nb Sp Pl Bs Kfit Gap Floor Tx Buf Low Fit Q Se Lp Ce)as Checked.
apply(YhkZ p q e pl bo).
+apply(YhkZ p bound q pl bo);[exact Checked|exact(QWords Nb Sp Pl Bs)].
+exact(ordinary_edits_header_cells input ctxt s0 k out m p q e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Out Site Second Way Cut Bo(proj1(Names _ _ Second))Rm From Digit Nb Sp Pl Bs Arr Floor Tx Low Buf ltac:(lia)Fit Q Send Above(conj Lq(conj Cq Eq))).
Qed.
End Zone.
End Qcwm.
Module Qcwn.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QK0 QLG QdO Qe2 Qan Qah Qai QQ QG QN QJ Qaf QY QaT Qat Qas Qcx QZ Qab QU Qc7 QaQ.
Import panLang.
Import Qaw QT QaI QVw.
Import QS2 QaM Qnx ProtectedGlobal Qak QFu.
Import QUt QkC QET Qh5 QqO Q65 QWQ.
Import extra.
Import SiteTracker QbX Qb9.
Import QKG QgG Qbd QaW QXX QcF4 QcFO Q9O QXD Qag QeA Qa6 QS2 QET QcFG QbXw QdZ Qgn Qr5 QbYG QWQ QG QJ QN QT QU QQ QY Qaw Qah Qaf Qai QaI Qak QbY Qc4 Qcb QZ Qab Qnx Qh5 Qcx Qas Qe2 QaM.
Import Parameters.
Import Qcb Qe2 Qc4 Qcx Qas Qak QG QN QT QJ Qaf QQ QY Qai Qnx QcFQ QET QcFZ Qla QxT QcFa QcwH QcwP Qcwm.
  Section Zone.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example admission_sender_local:spine_slot Yfk(strlit "sender")Ygv=true.
Proof.
vm_compute;reflexivity.
Qed.
Theorem ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae pre ->evaluate(Qc4.fresh_tx_call,pre)=(None,m) ->caller_path Yfk YeH e(Ydv false)m ->lower<=clock e ->mapped first ->YbR first bo arr pl rows n bs ws ->Yeit start first bs pl rows n bo arr ->YoE start first bo arr ->w2n YG<=w2n pl -> (exists c,cells c) ->(forall c,cells c ->w2n c+8<=w2n bs) ->YlW bo arr pl rows n bs cells pre ->Yl m bo 24=Yl first bo 24 -> (forall tx log buf,Ya6 m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YIZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf)) ->forall plan,Yin pre plan ->forall c,cells c ->exists tx log buf dir floor key storage,let regions:=Yn0(Yqs bs pl rows n bo arr tx log buf)key in FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) /\ aligned 3 buf/\w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor/\ w2n bs+80<=w2n key/\query_owned regions key/\ w2n tx+72<=w2n storage/\ YcQ bs pl rows n bo arr tx log buf regions e/\ YpG e bs pl rows n bo arr tx log buf c dir floor(plan tx) /\YiH tx storage e/\ Ya e(strlit "sender")key/\ (Yis start pl ->Ybe start pl ->YVc pre e pl bo).
Proof.
intros D start U P Root Fresh Path Cut Mf Catalog Receipt Seed Sp Cells Low Initial Ptr Gap plan SeedPre c InC.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y3l start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YV6 start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)as(Im&FreshTables).
pose proof(reached_trans _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(Tpre:lower<=clock pre)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(YhaK start pre m lower bs pl rows n bo arr tx log buf c dir floor plan SeedPre M B FreshSite U P Tpre Fresh(PreCats c InC)Group Scan)as Near.
pose(zone0:=plan tx:ReadZone).
clear Scan;assert(Scan:QcwH.withdrawal_scan_catalog m bs pl rows n bo arr tx log buf c dir floor)by exact Near.
assert(First:first_before(YfK "price")Yfk(Ydv false)=Some Ygv)by(vm_compute;reflexivity).
destruct(YxQ(YfK "price")Yfk _ _ _ _ _ Path First)as(p&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(reached_trans _ _ _ _ _ _ At A)as Rp.
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct ProofBatch0117.QcF4.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc7 YiI _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Step A)as FromPre.
pose proof(YN _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yaf _ _(proj1 block_output_name_checked)_ _ _ _ PreCode(eq_refl:keeps_key(strlit "bo")Yoq Yae=true)FromPre));exact Bo.
}
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode(eq_refl:keeps_key(strlit "journal")YdE Yae=true)FromPre));exact Journal.
}
destruct(ordinary_price_environment_observed input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key storage D U P Ro Site Tail Cut BoP Jp ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Code Fit Q Sender Order(conj L(conj Cs(conj Sl Rt))))as((Le&Ce&Ee) &Words).
exists tx,log,buf,dir,floor,key,storage;cbv zeta.
do 12(split;[assumption|]).
split;[unfold Ya;rewrite(Yzk _ _ _ _ _ _ Tail admission_sender_local);exact Sender|].
intros Digit Nb.
apply(YhkZ pre m e pl bo(Yhkd pre m bs pl rows n bo arr cells c Initial Im InC)).
apply(YhkZ m p e pl bo).
- exact(YgOj input ctxt s0 k first m p lower bs pl rows n bo arr cells D U P At ltac:(lia)Head Digit Sp Mf Seed Im FreshTables Cells Margin Ptr Gap).
- destruct(Y0v start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&entryLog&Before&EndLog&Names).
destruct(Names _ _(reached_root _ _))as(_&_&Named).
destruct(Yo3 input ctxt s0 k out _ p D Ro Site)as(owner&Owner&Key).
pose proof L as((_&_&_&_&_&_&_&_&BsP&_) &_).
rewrite BsP in Owner;injection Owner as<-;rewrite Key in Named;injection Named as<-.
exact(Words m At A Digit Nb Sp Pl ltac:(lia)Arr).
Qed.
End Zone.
End Qcwn.
Module Qcwo.
Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH Qag QGS QJ QVV QJm Qx9 QSb.
Import Qck QcJ QY7 Qb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH Qgk QAi QJ Qab QQt QcG QkY QfF QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap.
Import alignment.
Import Qib QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qx9 QSR Q5T QY1 Q5l Qxd Qcvg Qcvk Qclf Qclz Q22.
Import QRo.
    Definition YjNI:list mlstring:=List.cons(strlit "bal_accounts")(List.cons(Yag false)List.nil).
Definition no_builder_init(f:mlstring):bool:=(YeXS f&&negb(bool_decide(f=strlit "bal_init")))%bool.
Definition YjNJ(key:mlstring):bool:= (List.forallb(Qag.entry_ok key no_builder_init)(functions guestAst) &&List.forallb(fun c:prog 64=>keeps_key key no_builder_init c) (List.cons YaA(List.cons preparation(List.cons start_call(List.cons Yrm List.nil)))))%bool.
Example catalog_name_checks:List.forallb YjNJ YjNI=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjNK(root q:prog 64)(s t:S)key:List.In key YjNI ->List.In root(List.cons YaA(List.cons preparation(List.cons start_call(List.cons Yrm List.nil)))) ->code s=Yi ->reached root s q t ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Key Root C At.
pose proof(proj1(List.forallb_forall _ _)catalog_name_checks key Key)as K;apply andb_true_iff in K as[Closed Roots].
exact(proj2(Yaf _ _ Closed root s q t C(proj1(List.forallb_forall _ _)Roots root Root)At)).
Qed.
Lemma YjNL(root:prog 64)(s t:S)key r:List.In key YjNI ->List.In root(List.cons YaA(List.cons preparation(List.cons start_call(List.cons Yrm List.nil)))) ->code s=Yi ->evaluate(root,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Key Root C Run.
pose proof(proj1(List.forallb_forall _ _)catalog_name_checks key Key)as K;apply andb_true_iff in K as[Closed Roots].
exact(Yao _ _ Closed(root,s)C(proj1(List.forallb_forall _ _)Roots root Root)r t Run).
Qed.
End Qcwo.
Module Qcwp.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QT Qai QJ QeF QN QG.
Import words.
Import Qby QaH Qai.
Import QN QT QJ QaM Qag Qdc ProtectedGlobal Qav.
Import Qa6 QG Qak QQ QaX Qae Qad Qac Qah QaT Qaw Qan QhI QaI QbY Qab Qat QfS QbV Qa9 Qau Qcx QbX Qq9 QBM Qc7 QfF Qgk Qap.
Import Qee.
Import option.
Import QbM QaQ Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import Qcr QcK Q5r.
Import QiB Qa2 Qa7 Qbe Qha.
Import Qf0 QgI QgM QzZ Qww.
Import QUk QgV.
Import ffi.
Import Qc4 QaRT QaRV Qwt Qlc Qf7 QxW.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL Qas QQf Qav QbR QeF Qau Qat Qby Qcr QcD Qai QN QT QJ Qag QG QQ QaX Qae Qac Qah QaT Qaw Qan Qab Qcx QbX Qq9 QBM Qc7.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QaX.
Import Qc4 Qcx Qc7 Qq9 Qkt QaI QNI Qb1F QQ QaH Qgk Qac QJ Qab QfF QN Qae Qby Qcr.
Import Base.
Import Qaw Qas Qan QaM Qgk QbR QfF Qat Qad Qby QiB QcYc QcYd QT Qah QQ QaH Qac Qai QJ Qab QN QG Qae Qcr.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO Qb5 QlO QeH QbV Qld.
Import Qceo Qcep Qne Qq1 QoF QqG Qoz QM1 Qcfd Qcfc Qcfb QcfT Qcfg Qn4 Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qas QeF Qn8 Q1a Qlj QgQ Qh4 QcJ QcG QfF Q0O QnZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 QeB Qcd6 Qcfl.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG Qcr QlT Qla QhK QhO QcZT QcD QmO QcYH.
Import Qx4 Qwz QiB.
Import QmD.
Import Qc7.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qak Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal.
Import QaM Qan Qah Qaw Qlc QCF Quj Qag QAR QaI Qf7 Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qav QG2 QHj QG QaH QT Qap QN QQ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qai Qee QR7.
Import Qad Qae Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc Qf7 QhD QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbse.
Import QE1 QRk QbRq QfY Qbp QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc QXY.
Import Qwa.
Import Qai Qow QOD Qha QhA Qkb QzZ Qah Qaw QfF QUk QgM QbX Qq9 Qr7 Qhl Qa9 Qau Qef.
Import QcZW Qan Qbsv.
Import Qbsg Qbh0 Q9a Qb5 QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh Qbh1 QbF Qup QcQM Q5F QcQk QcQN QaT Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ Qgk QaH QJ Qa3 QaP Qab Qak.
Import Qap FrameIterationWork.
Import QeG Qag Qcs Qjc QcG Qby Qae Qad Q2V QRp QcK Qac.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QaI QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QMj Qc4 QfS Qcx QLA Qc7 QFD QeH QeB QdO QEC QHD Qkt QMa QaM QhI QbY QbV Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR Qf7 QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe Qv0 QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qan Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat Qa6 QEH Qau.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD Qav.
Import Qef.
Import Qaw.
Import Q7l Qae QbRy Qac Qah Qag.
Import QPP QQh Qow Quj QbX Qak QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QQ QCJ Qcs QzL QbLt Qbu Qup Qap Qad Qvj.
Import Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QAv Qai QN QG QkV.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qak QaI QT.
Import Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qiq Qkh Qab Qac QfW Qfp Ql5 Qae Qan QfY Qa2 QoP Qbp QaP Qjv Qcr QbR Qa6 Qah Qaw QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr QaM Qae QmN QcIP Qak QS7 QkV Qh5.
Import Q5d Q6K QUh.
Import QcXW Qaw.
Import Qas Qan FrameIterationWork Qa3 QaP QQ QaH Qai QhK Qn6 QqK QcG QN QG.
Import QpX Qn4 Qoz QcQK QcRB QgQ Qbu Qa2 Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 QfI QcU5 QpB Qcs QJ.
Import BBCopy QaI.
Import Qab QoF Qn8 Qad Qah QgZ Qbp Qac QT Qq6 QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6.
Import panSem.
Import Qyp QfI QcG QWZ QaH QRe.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB QbY QT Qag Qaw QJc QqO QuY Qan Qah QaI Qa6 QcII QQ Qac Qai QJ Qab QXX QN QG QcIL QcIP Qak Q6K Q1J QKn Qc3y QkV Qh5 QeF Q5d QUh QDm.
Import panSem.
Import Qcpk Qcpl.
Import panSem.
Import panSem.
Import QeN QYj QBZ QKV QV6 Qef Qkt Qc7 QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO Qb5 QiF Qnj Qha QgV Qkb QiP.
Import Qah Qaw.
Import QKL.
Import QXL QX6 Qv0.
Import QYm.
Import QM4 QYB QYO QbY Qak Qac QaI QdO Qab QaQ QT Qag Qan QQ Qc4 QJ QN QED Qat Qau Qcx QiN Qas QG QbR Qcr Qae Qai QaT Qav Qa6 QbV Qad Qun QDm Qt5 QNq QWZ Qla QeB QeH QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qld QxT QeF QcD Qa9 Qqh QQb Qchn QmO QaH QfA QKn Qcpr QXq QPz QcqK Qsj.
Import panSem.
Import Q7r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q5P.
Import Q9C Qhv QSB QTd Qc4 QbY.
Local Opaque evaluate.
Import QTi Q5d QkV Qh5 Qak.
Import QmO Qla QlT QxT QcD Qcr QeF QWm Qyj QctA QctB QctN QctM QctG Qcwn QRe QcIF Qcgi QchH QchL QcXh QeH QeB QlO Qld Qat Qa9 Qau Qcx.
Import Qhr.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example transaction_heap_mark:forallb(YaD QP4.Yw7 Qdc.writer_family)(functions guestAst)=true/\ forallb(YaD QP4.Yw7 Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YjNM {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yae s ->forall hp,Yn s hp ->aligned 3 hp.
Proof.
intros M B At hp H.
destruct(YCP QP4.Yw7(proj1 transaction_heap_mark) (proj2 transaction_heap_mark)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)start s Yae M B ltac:(vm_compute;reflexivity)At)as(q&Hq&_&_&Al).
pose proof(eq_trans(eq_sym H)Hq)as E;injection E as<-;exact Al.
Qed.
  Lemma region_kept {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area hp top(lo:N):mapped s ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YpG s bs pl rows n bo arr tx log buf cell directory floor area ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->lo<=floor ->lo<=w2n arr+128 -> (forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) -> (forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ydp t directory area.
Proof.
intros M Group(h&ps&rs&zs&Dir&Snap&Ix&Floor&Bound&Regions&Reads)H T Grow Dom Byte LoF LoA Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as ->.
assert(Pieces:forall b len,YeW s hp directory ps rs zs b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len Piece a[Lo Hi].
pose proof(Ywb s hp directory ps rs zs floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece).
pose proof(Yon s hp directory ps rs zs Dir b len Piece);apply Keep;lia. }
pose proof(YqC s t hp top directory ps ps rs zs Dir M Dom Byte T Grow(or_introl eq_refl) (Names _(or_introl eq_refl))Pieces)as DirT.
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix hp os fs H Block Tx Full)as(index&Global&_&Low&Ready&_&_).
exists top,ps,rs,zs;split;[exact DirT|].
apply(YhZr s t hp top directory ps ps rs zs area index Dir Reads Pieces Global(Names _(or_intror(or_introl eq_refl)))Ready).
destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Content Grow Width eq_refl Dom Byte).
intros b len a Seg[Lo End];pose proof(Ydw s hp index b len(conj Base(conj Width(conj Wide Content)))Seg)as(Sl&Sh).
apply Keep;lia.
Qed.
  Definition later_words(s t:state 64 HostMemory.HostMemory):= (exists hp top,Yn s hp/\Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\ memaddrs t=memaddrs s/\be t=be s/\ forall k,List.In k[strlit "ws";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Local Example environment_keeps_ws:keeps_key(strlit "ws")YdE QKG.YeH=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Y5B input ctxt s0 k lower high sc e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ymw start lower ->Yfe start lower ->YD0 start sc e high ->lower<=high ->exists tx dir,FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\FLOOKUP(globals sc)(strlit "bal_accounts")=Some(ValWord dir) /\ forall t,later_words sc t ->Ydp t dir(Yc0(YhD t)tx).
Proof.
intros D start U P Systems Txs((pr&md&_&_&_&_&_&_&Warming&KeepW) &pre&m&first&bs&pl&rows&n&bo&arr&ws&cells&Path0)Raise.
assert(Path:Y9o start pre m e first lower bs pl rows n bo arr ws cells).
{ destruct Path0 as(A1&A2&A3&A4&A5);exact(conj A1(conj A2(conj A3(conj(N.le_trans _ _ _ Raise A4)A5)))). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof Path as(Root&Fresh&Route&Cut&Mf&Prior&Receipt&Encoded&Sponge&Ex&Cells& (Out&Cats) &Ptr&Gap).
pose proof Ex as(cell&InC).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Route))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tp.
assert(At:reached QG.entry_call start Qc4.fresh_tx_call pre)by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(Time:lower<=clock pre)by lia.
destruct(YjMh input ctxt s0 k pre lower D U P Systems Txs Root Time)as(b&bo1&arr1&pl1&rows1&n1&bs1&cell1&_&_&_&_&Places&SpBs&_& (((Cat&Cache&Link&Reads&_) &_) &_)).
pose proof(proj1(proj1(Cats cell InC)))as G.
pose proof(proj1(proj1 Cat))as G1.
rewrite G1 in G;injection G as ->.
assert(arr1=arr).
{ pose proof(proj1(proj2 Cat))as(i1&h1&k1&l1&w1&t1&_&_&_&_&_&_&_&_& (B1&_&_&F1) &_).
pose proof(proj1(proj2(Cats cell InC)))as(i2&h2&k2&l2&w2&t2&_&_&_&_&_&_&_&_& (B2&_&_&F2) &_).
rewrite B1 in B2;injection B2 as ->.
destruct(F1 56 arr1(or_introl eq_refl))as(_&_&C1);destruct(F2 56 arr(or_introl eq_refl))as(_&_&C2).
rewrite C1 in C2;now injection C2. }
subst arr1.
assert(ArrLo:w2n YG<=w2n arr+128).
{ pose proof(proj1(proj2 Cat))as(i1&h1&k1&l1&w1&t1&_&_&_&_&_&_&_&BoArr&_).
pose proof Places as(b2&_&_&_&_&_&_&_&KeyLo&BoLo);lia. }
destruct(YS9 _ _ start pre lower ProofBatch0128.QcXh.transaction_output_observer M Base U P Root Time)as(other&init&Bo&Init&Ptr0&To).
pose proof(Yhqs start pre m e first lower bs pl rows n bo arr ws cells M Base U P Path Link)as LiveIndex.
destruct(Yiod input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells D U P Path LiveIndex)as(p&Head&Tail&Tpr&Live).
set(pin:=(fun w it=>Yay pre w it):CachePin).
assert(Pinned:forall world item,Ya1 start world -> (exists hp,Yn pre hp/\YbY pre hp world item) ->Yay pre world item).
{ intros world item(Lw&_) (hp&Hp&Wc);exists hp.
split;[exact Hp|split;[exact(YjNM start pre M Base Root hp Hp)|split;[|split;[|exact Wc]]]].
- pose proof(proj1(proj2 Cat))as(i1&h1&k1&l1&w1&t1&Hh&_&_&_&_&_&_&_& (_&_& (q&Hq&Rq) &_) &_).
pose proof(eq_trans(eq_sym Hp)Hq)as E;injection E as<-;exact(proj2 Rq).
- refine(N.le_trans _ _ _ _ Lw);vm_compute;discriminate. }
pose proof(@fresh_cache_price_at pin input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p D U P Path(fun tx log buf J Name Active=>@prior_cache_allocate pin start pre m lower bs pl rows n bo arr tx log buf M Base U P At Time Fresh(@catalog_entry_prior pin input ctxt s0 k init _ pre bs bo arr pl rows n cell log D Init To(Cats cell InC)J Pinned Cache)Active)Head Tail Tpr Live)as Price.
destruct(@admission_to_environment_cache pin input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p D U P Path Head Tail Live(Yipe input ctxt s0 k lower D U P Yipk)Price)as(tx&log&buf&Ts&J& (_&world&item& (LivePre&LowW) &CacheE&_&_&_) &_).
destruct(ordinary_transaction_environment_named_reach input ctxt s0 k first pre m e lower bs pl rows n bo arr ws cells D U P Root Fresh Route Cut Mf Prior Receipt Encoded Sponge Ex Cells(conj Out Cats)Ptr Gap(Yc0(YhD pre))Reads cell InC)as(tx1&log1&buf1&dir&floor&key&storage&_&_&_&_&_&FloorB&_&_&_& (Active&_&_) &Region&_).
pose proof Active as(he&os&fs&He&_&_&_&TxH&_&Ts1&_).
rewrite Ts in Ts1;injection Ts1 as<-.
destruct Warming as((eh&top0&Eh&Tsc&Span0) &WarmPath&DomW&ByteW&KeysW).
pose proof(eq_trans(eq_sym He)Eh)as Eq0;injection Eq0 as<-.
assert(DirE:FLOOKUP(globals e)(strlit "bal_accounts")=Some(ValWord dir)).
{ destruct Region as(h&ps&rs&zs&Dr&_);exact(proj1(proj2 Dr)). }
pose proof(cut_path_reaches _ _ _ _ _ Route)as ToE.
assert(Me:mapped e).
{ refine(path_mapped _ _ _ _(YI _ _ _ _ Fresh(path_mapped _ _ _ _ M At))ToE). }
exists tx,dir;split;[exact(eq_trans(KeysW(strlit "ts") (or_introl eq_refl))Ts)|split;[exact(eq_trans(KeysW(strlit "bal_accounts")ltac:(right;cbn;tauto))DirE)|]].
intros t((hp&top&Hsc&Ht&Al&Span&Words) &Dom&Byte&Names).
pose proof(eq_trans(eq_sym Hsc)Tsc)as Eq1;injection Eq1 as ->.
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n he ->memory t a=memory e a).
{ intros a La Ha;rewrite Words by lia;exact(KeepW he a He La Ha). }
assert(World:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals e)(strlit "ws")).
{ rewrite Names by(cbn;tauto).
exact(proj2(Yaf(strlit "ws")_(proj1 ws_pointer_after_init)QKG.YeH _ _ _(proj1 Me)environment_keeps_ws WarmPath)). }
assert(LiveT:Yay t world item).
{ exists top;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split;[destruct LivePre as(_&_&_&_&Lo&_);exact Lo|]]]].
refine(Yjd e t tx top world item CacheE ltac:(lia)World(eq_trans Dom DomW) (eq_trans Byte ByteW)_).
intros q len a Rg In;pose proof CacheE as(_&_&_&WT&Ready).
assert(Sp:w2n world<=w2n q/\w2n q+len<=w2n tx).
{ destruct Rg as[(-> & ->)|Seg].
- pose proof(Ydw e tx item(Yo item)88 Ready(or_introl(conj eq_refl eq_refl)));lia.
- pose proof(Ydw e tx item q len Ready Seg);lia. }
unfold YD in In;apply Keep;lia. }
refine(Yj6e t dir _ _ _(region_kept e t bs pl rows n bo arr tx log1 buf1 cell dir floor _ he top(w2n YG)Me Active Region He Ht ltac:(lia) (eq_trans Dom DomW) (eq_trans Byte ByteW)_ _ Keep _)).
- intros q len(Lq&Ar);exact(conj Lq(Yj6u pre t world item q len LivePre LiveT Ar)).
- lia.
- exact ArrLo.
- intros g I;rewrite Names by(cbn in I|- *;tauto);apply KeysW;right;cbn in I|- *;tauto.
Qed.
End Qcwp.
Module Qcwq.
  Import Qceg Qced QcdM Qcjx Qbz Qcjt Qh5 Qcji Qcjy QJ Qaj QfF Qcjz Qbr4 QchB QfL QTI Q5T QSR QOt QkM Qck0 QcdH QaH Qcp Qx9 Qas Qck1 Qcks Qckm Qaz QEs QLH Qcjw QGS Qt5 QTr QSj QVV QJm Qdv QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qab QY QQ QfF Qgk Qa5 QaH Qavj QkY QkS QaR Qk3 QaD Qb3 Qas QhN Qae QZ Qac Qby QfA Qad Qai Qah QT QN QU QaT Qat Qm6 QcG.
Open Scope N_scope.
Import HostMemory.
Import QbKo QSE QAm Qcje Qag Qo3 Qav.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")YmX Ycq=true.
Proof. vm_compute;reflexivity. Qed.
Import QT.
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
Import QaD Qas QZ QU Qdv Qb3 Qmv Qah QQ Qof QbB QvP QTr QTN QRK Qac Qai QJ Q0g QIr QhN QkY Qdw Qa5 QN QG Qaz Qae Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZQ QkM Qag QaR.
Import alignment.
Import HostMemory.
Import QyK QU9.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG QY Qab QU QbB QvP Qb3r QkM QaD QaR Qdw Qb3 Qas Qt5 Qk3 QfA QaQ Qby Qae QJ Qaz QZ Qh5 QaH QhN Qbz Qah Qa5 QQ Qac Qad QkS Qau Qb5.
Open Scope N_scope.
Import Qcho QAm Qcb0 QcbJ Qxd QSj.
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
Import QaD Qas QZ QU Qdv Qb3 Qmv Qah QQ Qof QbB QvP QTr QTN QRK Qac Qai QJ Q0g QIr QhN QkY Qdw Qa5 QN QG Qaz Qae Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZQ QkM Qag QaR.
Import alignment.
Import HostMemory.
Import QyK QU9.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qxd Qb5 QZ Qag QU Qb3 Qk3 QUd QaX QaM QQ Qg6 QqE QbB QyH QJ Qab Qdw QaR QN Qae Qby Qbb Qad Qvl QER QZ6 Qb3m.
Open Scope N_scope.
Import QaD QacM Qbv QzZ Qm6 Qby Qad Qae.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa5 QnL Qaj QbB QY QaM QQ QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QBz Qgk QY Qah Qai QaH QgE QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qof QyH QaX QZ QMq Qa4 Qac Qavj.
Local Opaque evaluate Yi.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Local Opaque Yi guestAst evaluate.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QgE QbX QaM Qaj Qa5 Qd7 QaI.
Local Opaque Yi guestAst evaluate.
Import QaD QaH Qai.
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
Import QG QQ Qaj.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import QZ.
Import alignment.
Import Qof QfF Qgk Qm6.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5r QiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qaj.
Import asm.
Import QU QiB.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QiB QaH.
Import QbX.
Import Qg6.
Import Qm6.
Import QBz Qbv Q59.
Import Q5r Qby QaD Qaz QN QT QJ Qag QbB QU QG Qaj QQ QY Qbw QaX Qa5 Qae Qad Qac Qah QaT QZ QaI Qb8 Qab Qat QMq Qd7 Qof Q7e QfF Qgk Qa4 Qas QgE QqE QyH Qvl Qb2 Q9x.
Import ffi.
Import QbB.
Import QY Qbw QaX Qae Qad Qah QaT QZ.
Import Qb8 Qab Qaz Qat.
Import QKL QNI.
Import Qag QQ Qac Qas.
Import Qav QaH QiB QgE QbX QaM Qaj Qa5 Qd7 QN QT QJ QU QG Qb1H QcD7 QaI.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG Qaj.
Import asm.
Import QU QgE.
Import Parameters.
Import QaX Qa5.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX Qd7 QfF.
Import extra.
Import option.
Import list.
Import Qg6.
Import Qai QZ Qof Qgk Qm6.
Import QBz Qbv Q59.
Import Qd7 Q5r QY.
Open Scope N_scope.
Local Opaque guestAst Yi.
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
Import QkY QaD Qdw Qt5 QbB Qr5 QG QJ QQ QY Qah QaI Qai QU Qad Qab QZ Qh5 Qas Qac Qa5 Qaz QN QT QhN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd7 Qg6 QaX QRK QkY QJ.
Open Scope N_scope.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Qb8 QT Qai QJ QY QN QG QkP.
Import words.
Import QkP Qby QaD QaH Qaz Qai.
Import QN QT QJ QaM Qag Qdc QbB QU ProtectedGlobal Qbz Qav.
Import QG Qaj QQ QY Qbw QaX Qa5 Qae Qad Qac Qah QaT QZ QhI QaI QbY Qb8 Qab Qat QfS Qa9 Qau QbX QMq Qd7 Qof Q7e QfF Qgk Qm6 QxH Qbk Qa4 Qap.
Import Qee.
Import option.
Import QbM QaQ Qdw Qb3 Q9v QZ6 Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB QgE Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QnL QgM QzZ QBz Qbv Qbb Qww Q59 QacM.
Import QyH QUk Qvl Qb2 Q9x QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL QaD Qas QZ QQf QMq Qbw Qav Qbk Qau Qat Qo3 Qaz Qby Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qab QbX Qd7.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import Qaz Qd7 QaI QNI Qb1F QaD QZ Qm6 Qbk QQ QaH Qgk Qof Qac QJ Qab Qaj Qdw QfF QY QN Qae Qby.
Import Base.
Import Qas QZ Qm6 Qbk QaM Qgk Qof QfF Qat Qaz Qbb Qad QU Qby QiB QcYc QcYd QaD QT Qah QQ QaH Qac Qai QJ Qab Qdw QY QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import Qdw QZg Qcoi QNI QdO Qb5 QlO QkP.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH QaD Q8h Qas Qdv Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Qcp Q0O QnZ Qb3 Qcfk Qcd4 Qcd1 Qcd2 Qcd3 QnJ Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import Qaz Qbz.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qa5 Qbb Qbk Qb2 QIZ Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2 QgE.
Import Qaj.
Import QgM.
Import ProtectedGlobal Qa4.
Import QaM Qah Qlc QCF Quj Qag QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qav QG2 QHj QG Qb8 QaH QT QU Qap QN QQ QZ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee Qbv QR7.
Import Qad Qae QaR Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD Qd7 Qbw QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw QgE Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo Quw.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qbb QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import QbB Qai Qow QOD Qha QhA Qkb QzZ QnL Qah QfF Qof Qvl QUk QgM QbX Qr7 Qhl Qa9 Qau Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbjE Qb5 QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Qb2 Q9b Q7X Qaz Qcp QhV QaT Qk2 Qdx QpI QSu QyS QnT Qas Qb5y Q9X Qbv Q9y Qb5z Qb60 QaM QtL QDq.
Import Qdw ProtectedGlobal.
Import Qa4 RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ QZ Qgk QaH QJ Qa3 QaP Qab QU QaD.
Import Qap FrameIterationWork Qaj.
Import QY QeG Q8o Qag Qcs Qjc QcG QkS QaR Qby Qae Qad Q2V QRp QcK Qac Qbk.
Import QRp.
Import QUo Qlc.
Import Qdw.
Import RunInvCont.
Import Qdc QLM QhA QaI QnL QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QER QLq QqE QMj QfS Qaz QLA QFD QdO QEC QMa QaM Qa5 QhI QbY Qb8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QgE Qg6 QyH Qvl QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr QD2 Qb2 QbB QME Qbz QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QaD Qb3 QaR QEH Qau.
Import QiN QTA QaT QjJ QRY QnT QSu QcK Qdx Qby.
Import Qa4 QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD Qav.
Import Qef.
Import Q7l Qbk Qae QbRy Qac Qd7 Qbw Qah Qag QU.
Import QPP QQh Qow Quj QbX QCu Qaj.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QQ Qbb QCJ Qcs QzL Qbv QbLt QcZX Qbu Qup Qap Qad Qvj.
Import QZ Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG QkV.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs QaI Qaz QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qkh QZ Qab Qac QfW Qfp Ql5 Qae QfY Qa2 QoP Qbp QaP Qjv Qah QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qb8 QZ Qgr Qsm QaM QnE Qgs QoX Qae QmN QcIP Qbb QS7 QkV Qa5 Qh5.
Import Q5d Q6K QUh QcoA QcoB QrQ QcoD QcoE.
Import QaD Qas Qb2 QU Qdv FrameIterationWork Qa3 QaP QQ QaH Qai Qaj Qqt QhK Qn6 QqK Qi4 QcG QaR QN QG Qaz Qcp.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 Qb3 QfI QcU5 QpB Qcs QJ QrG Qoo Qlp Qol.
Import BBCopy QaI.
Import QY Qab QoF QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6.
Import panSem.
Import Qyp Qyo QfI QcG QkP Q7Y QWZ QaH Qb8.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB Qb8 QbY QT Qag QU QJc QqO QuY Qah QaI QcII QQ Qac Qai QJ QnE Qab QXX QY QN QG Qaz Qbz QcIL QcIP QkP Q6K Q1J QKn Qc3y QkV QZ Qh5 Qa5 Q5d QUh QDm.
Import panSem.
Import Qcpk Qcpl.
Import panSem.
Import panSem.
Import QeN QYj QBZ QKV QV6 Qef QYk Qy0 Qaj QXB QUI QaM Qdc QbB ProtectedGlobal Qbw QaX Qa5 QhI Qb8 QfS Qbe QlT QCf QlO Qb5 QiF Qbb Qnj Qha QgV Qkb QiP.
Import Qaz.
Import Qbz Qah.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QbY Qac QaI QdO Qab QhN QaQ QT Qag QU QQ QJ QN QED Qat Qau QiN QZ Qas QG QY Qae Qai QaT Qav Qad Qo3 QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH Qyo QfA QKn Qcpr QXq QPz QcqK Qsj.
Import panSem.
Import Qq2 Q7r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q5P.
Import Q9C Qhv QSB Qvy QnE QbY.
Local Opaque evaluate.
Import QTi Q5d QkV QyK Qvy Qh5.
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
Import Qah QcIQ QQ Qai QJ Qa5 QN QG QaT QkV Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qby QaD QaH Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QbB QU ProtectedGlobal Qbz Qav.
Import Parameters.
Import QG Qaj QQ QY Qbw QaX Qa5 Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT.
Import lemmas.
Import QZ QhI QaI QbY Qb8 Qab Qat QfS Qa9 Qau.
Import alignment.
Import QbX QMq Qd7 Qof Q7e QfF Qgk Qm6 QxH Qbk Qa4 Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qdw Qb3 Q9v QZ6 Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB QgE Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QnL QgM QzZ QBz Qbv Qbb Qww Q59 QacM.
Import QyH QUk Qvl Qb2 Q9x QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import QaD Qas QZ QQf QMq Qbw Qav Qbk Qau Qat Qo3 Qaz Qby Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qab QbX Qd7.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import Qaz.
Import QbX Qd7 Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qab QaI QNI Qb1F.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 YpR YhO=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)Yf3=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb5 QlT Qdw QER QZ6 Qxd QcbJ Qcp.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QAD Q4D QcvR Qcoh QTI QcIQ QkV QIr.
Open Scope N_scope.
Import QT8 QnJ Qb2 Q59.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q9N.
  Import Qcwp.
  Theorem YjNN input ctxt s0 k cut sc els w lw o ls rt child(t:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YjMj start sc cut ->Y4r sc ->Yav sc ->YIu sc ->reached QG.entry_call start YcT sc ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybk els One ->let e:=set_locals els(dec_clock sc)in let en:=set_locals lw(dec_clock w)in follows_route Y2B YhO e(Ysd(strlit "process_message"))w ->Ya w(strlit "msg")msg ->reached(Ysd(strlit "process_message"))w Ycq en ->Ya en(strlit "msg")msg ->reached QG.entry_call start root_open o ->Yx o=Yx en ->Ya o(strlit "msg")msg ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->let p:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)in reached Ycq en YaA p ->cut+1+1<=clock p -> (forall m,Ya sc(strlit "m")m ->YbF sc m) ->exists bo arr pl rows n bs ws key tx log buf dir floor fence first packet stop,ordinary_open_state start(cut+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child/\ (YbF p msg/\Ybi p child msg) /\ (exists b,reached QG.entry_call start YaM b/\cut+1<=clock b/\Ya b(strlit "pl")pl) /\ FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\FLOOKUP(globals p)(strlit "bal_accounts")=Some(ValWord dir) /\later_words sc p.
Proof.
intros D start U P Facts Reserve SiteLinks FeeSite Rsc Enter e en Route Mw WP Men Ro MO Mo Ent Run p EP Time Ordered0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start Ybk e)by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(reached_trans _ _ _ _ _ _ At(YdD _ _ _ _ _ Route))as Rw.
pose proof(reached_trans _ _ _ _ _ _ Rw WP)as Ren.
pose proof(Yas _ _ _ _ EP)as Tpe.
pose proof(Yas _ _ _ _ WP)as Tw.
pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Route))as Te.
assert(Tsc:cut+1<=clock sc)by(change(clock e)with(clock sc-1)in Te;lia).
destruct Facts as(en0&b&bo&arr&pl&rows&n&bs&ws&Ren0&Path0&Rb&Pl&CatB&Places&SpBs&KeyBo&St&Indexed&CacheSc&Packet&Fee&_&_).
assert(Tb:cut+1<=clock b).
{ destruct(YJp start en0 M Ren0)as(init0&_&_&_&_&_&Seen&ToEn&_).
destruct(YLH start init0 M Seen)as(b3&Atb&ToLoop).
pose proof(YeT start b b3(proj1 M)Rb Atb)as<-.
pose proof(Yas _ _ _ _ Path0).
pose proof(Yas _ _ _ _ ToEn).
pose proof(Yas _ _ _ _(YdD _ _ _ _ _ ToLoop));lia. }
destruct(Ymg input ctxt s0 k b(cut+1)D U P Tb Rb)as(pl0&_&_&_&_&Nib&SpPl&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E)).
subst pl0.
pose proof(YxD input ctxt s0 k b(cut+1)pl D U P Rb Tb Pl)as Digit.
assert(PlBs:w2n pl+64<=w2n bs)by exact(proj1(proj2(proj2(proj1 CatB)))).
assert(BoArr0:w2n bo<=w2n arr)by(pose proof CatB as(_& (idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&BA&_) &_);lia).
assert(KeyLo:w2n(YE bs)<=w2n bo)by lia.
destruct Fee as(Inv&Env&_).
destruct Env as((tx&log&buf&dir&floor&fence&e0&ToE&ToSite&Fence&J&B&Buf&Floor&Group&Scan&Seed&Install&msg0&first&Named&Warm&Regular&SenderRegion&Empty&ptr&Target&Dest&Safe) &Position).
set(base:=YOr(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(YE bs)arr).
destruct(Install msg0 first Warm)as(Tables&Cold&Storage0).
pose proof(Yhqh sc bs tx msg0 fence first _ _ bo arr KeyLo BoArr0 Tables)as Small.
assert(Low:ptr=n2w 0 \/sourceBase<=w2n ptr)by(destruct Safe as[Z|[L H]];auto).
assert(Fields0:Yhqf sc bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first)by(exact(conj Named(conj Target(conj Low(conj J(conj B(conj Buf(conj Floor(conj Small Scan))))))))).
pose proof(Yj2I input ctxt s0 k(cut+1)bo arr pl rows n bs ws sc els msg0 ptr tx log buf dir floor fence first D U P Rsc Enter ltac:(cbv zeta;change(cut+1<=clock e);lia)Inv Fields0)as Layout.
destruct Reserve as(bs0&tx0&msg1&f0&ft0&key&Bs0&Ts0&Msg0&Sender&SendCell&Reg).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
unfold Ya in Msg0,Named;rewrite Named in Msg0;injection Msg0 as<-.
set(owns0:=Yiqz base key).
assert(Full:YaV sc bs tx msg0 fence first owns0)by exact(Yiqy sc bs tx msg0 fence first f0 ft0 base key Tables Reg).
pose proof(YeqZ e bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first(YeYm _ _ _ _ _ _ _ sc e(path_mapped _ _ _ _ M Rsc)eq_refl Inv)Layout)as Journal.
destruct Packet as(env&pl1&rs1&n1&bo1&arr1&tx1&log1&buf1&Via&T0&J0&Earlier).
rewrite Ts in T0;injection T0 as<-.
pose proof(proj1(proj1 Journal))as Jsite.
change(FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log))in Jsite.
rewrite Jsite in J0;injection J0 as<-.
pose proof(YibF start sc env(cut+1+1)bs pl rows n bo arr tx log buf msg0 fence first owns0 pl1 rs1 n1 bo1 arr1 buf1 M Via SpBs Full(fun b0 len R=>or_introl(or_introl R))Warm Earlier)as Owned.
pose proof(proj2 Journal)as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(FeeStart:YeV tx log e).
{ destruct(FeeSite bs tx log Bs Ts Jsite ltac:(lia)ltac:(lia))as(Ln&OwnJ).
exact(conj(Ycc sc e eq_refl Ln)(YDj sc e tx log eq_refl OwnJ)). }
  pose proof Layout as(NamedE&Region&Cell&_&Geom&SkSite&LogSite&_&Cat).
change(follows_route(YpR++[seq_first;conditional_no])YhO e(Ysd(strlit "process_message"))w)in Route.
destruct(YHH _ _ _ _ _ _ Route)as(r&mid&Steps1&Steps2).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(proj1 Ms)as Ce.
destruct(YTc e mid r msg0 ptr Ce NamedE Region Cell Steps1)as(Er&Mmid&CellMid&_);subst r.
pose proof(YedU _ _ _ Steps2)as Ew;subst w.
assert(msg0=msg)by(unfold Ya in Mw,Mmid;rewrite Mw in Mmid;injection Mmid as E;exact(eq_sym E)).
subst msg0.
pose proof(YjMk mid mid msg ptr Mmid CellMid Steps2)as NZ.
destruct Safe as[Bad|(PtrLow&PtrEnd)];[contradiction|].
destruct Region as(packet&fp&sp&Arena&Ordered&Room).
destruct(YN5 e mid Yd9 packet fp sp Ce Arena Ordered Steps1)as(Ptrs&Order&Span&Keep).
set(stop:=Yac packet(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key0,List.In key0[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals mid)key0=FLOOKUP(globals e)key0).
{ intros key0 In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YCm key0(Reflected key0 In)e mid Yd9 packet fp sp Ce Arena Ordered Steps1). }
pose proof(YdD _ _ _ _ _ Steps1)as VisitMid.
assert(Heap:table_heap_frame e mid packet stop).
{ constructor;try assumption;[exact(proj1 Arena)|exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|exact(YbH _ _ _ _ VisitMid)|exact(reached_byte_order _ _ _ _ VisitMid)]. }
pose proof(fun key0 H=>YCm key0(Yihw key0 H)e mid Yd9 packet fp sp Ce Arena Ordered Steps1)as GKeep.
pose proof(YenC e mid packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns0 Ms Full Cat Heap Span Keys)as Init.
destruct(packet_cache_seed start e mid bs pl rows n bo arr tx log buf msg fence first packet stop owns0(creation_cache_frame sc e bs pl rows n bo arr tx log buf msg fence first eq_refl Owned) (YihX start sc e bs arr eq_refl CacheSc)Full(fun b0 len Own=>or_introl(or_introl Own))Heap Span(GKeep(strlit "ws")ltac:(unfold Yr3;cbn;tauto)))as(Placed&ColdCache).
assert(EnFrame:Yj en=Yj mid)by reflexivity.
pose proof(allocation_heap_frame e mid en packet stop Heap EnFrame)as HeapEn.
pose proof(YgR mid en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ EnFrame Init)as InitEn.
pose proof(creation_cache_frame mid en bs pl rows n bo arr tx log buf msg fence first EnFrame ColdCache)as ColdEn.
pose proof(process_exit_frame start mid en bs arr tx msg fence first packet EnFrame Placed)as PlacedEn.
assert(KeysEn:forall key0,List.In key0[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key0=FLOOKUP(globals e)key0)by exact Keys.
  assert(MsgLow:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Bound;lia).
assert(Tt:cut<=clock t)by(change(cut+1+1<=clock t)in Time;lia).
destruct(Y3K input ctxt s0 k o ls rt t child cut D U P Ro Ent Run Tt)as(Captured&Lay).
destruct(YRZ input ctxt s0 k o ls rt t child cut D U P Ro Ent Run Tt msg Mo MsgLow)as(Link&HeapT).
pose proof(path_mapped _ _ _ _ M Ro)as Mobs.
pose proof(reached_trans _ _ _ _ _ _ Ren EP)as Rp.
pose proof(path_mapped _ _ _ _ M Ren)as Mn;pose proof(path_mapped _ _ _ _ M Rp)as Ma.
assert(OpenKeys:forall key0,List.In key0 Y8c ->FLOOKUP(globals p)key0=FLOOKUP(globals en)key0).
{ intros key0 I;pose proof opening_catalog_names_kept_jstor as Checks;rewrite forallb_forall in Checks;specialize(Checks key0 I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[_ Open].
change(FLOOKUP(globals t)key0=FLOOKUP(globals en)key0);rewrite(YbU key0 _(YbM key0 10)Yf3 Open(set_locals ls(dec_clock o))t _(proj1 Mobs)Run).
change(FLOOKUP(globals o)key0=FLOOKUP(globals en)key0);now rewrite(f_equal snd MO:globals o=globals en). }
assert(Words:forall a,w2n a<scratchStart ->memory p a=memory en a).
{ intros a La;change(memory t a=memory en a);rewrite HeapT by exact La;exact(f_equal(fun m=>m a)(f_equal fst MO:memory o=memory en)). }
pose proof(table_heap_after _ _ _ _ HeapEn)as HpStop.
assert(HF:table_heap_frame en p stop stop).
{ constructor;try assumption;try lia.
- unfold Yn;rewrite OpenKeys;[exact HpStop|cbn;tauto].
- apply OpenKeys;cbn;tauto.
- apply OpenKeys;cbn;tauto.
- exact(YbH _ _ _ _ EP).
- exact(reached_byte_order _ _ _ _ EP).
- intros a La;apply Words;change(w2n Yy)with scratchStart in Bound;lia. }
set(owns:=Yai owns0 packet stop)in*.
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:Y7 p bs tx msg fence first owns/\ YnC p bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)).
{ refine(YhJ en p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ stop stop Mn InitEn PacketOwned Room HF _ _);apply OpenKeys;cbn;tauto. }
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mn)open_process_keeps_cache_pointer EP))as WsAfter.
destruct(packet_cache_open start en p stop stop bs pl rows n bo arr tx log buf msg fence first packet HF WsAfter ColdEn PlacedEn)as(ColdP&Current).
assert(Handles:YdH p child msg).
{ pose proof(Yfnl en bs tx msg fence first owns(proj1 InitEn))as Hs.
destruct(Hs 152(or_introl eq_refl))as(tab&Addr&FitTab).
pose proof(f_equal fst MO:memory o=memory en)as Mem.
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory o)msg i)+32<=scratchStart).
{ intros i I;destruct(Hs i I)as(q&Slot&Fit);unfold load_table;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl o msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
exact(Yd7E input ctxt s0 k o ls rt t child cut D U P Ro Ent Run Tt msg tab MsgLow Mo Slot Tabs). }
assert(Linked:Ybi p child msg).
{ pose proof(Yfnl en bs tx msg fence first owns(proj1 InitEn))as Hs.
destruct(Hs 152(or_introl eq_refl))as(tab&Addr&FitTab).
pose proof(f_equal fst MO:memory o=memory en)as Mem.
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory o)msg i)+32<=scratchStart).
{ intros i I;destruct(Hs i I)as(q&Slot&Fit);unfold load_table;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl o msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
destruct(YdDd input ctxt s0 k o ls rt t child cut D U P Ro Ent Run Tt msg tab MsgLow Mo Slot Tabs)as((tb&_&H168&H152) &L176&_&_).
split;[|exact L176].
change(theWord(Yl t child 168)=theWord(Yl t msg 152));now rewrite H168,H152. }
assert(Origin:wrapper_packet_origin start(cut+1)YaA p msg packet).
{ exists sc,els,sc;exact(conj Rsc(conj Enter(conj eq_refl(conj Tsc(conj NamedE(conj(proj1 Arena) (reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Route)(reached_trans _ _ _ _ _ _ WP EP)))))))). }
assert(NamesP:forall q z,reached YaA p q z ->YbC z log).
{ intros q z R.
exact(Yl8 Ybk e _ z log Ce ltac:(split;vm_compute;reflexivity) (reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Route)(reached_trans _ _ _ _ _ _ WP(reached_trans _ _ _ _ _ _ EP R)))(proj1 Journal)). }
assert(FieldsP:transfer_fields p msg tx fence child owns).
{ refine(Yihp e en p bs pl rows n bo arr tx log buf msg fence first packet stop stop child key ptr owns(creation_cache_frame sc e bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)Cold Storage0 SendCell(proj1 Reg) (or_introl(or_intror(conj eq_refl eq_refl))) (proj1 Dest NZ)PtrLow PtrEnd _ HeapEn(proj1 InitEn)HF Link).
intros b0 len Seg;exact(or_introl(or_introl(or_introl Seg))). }
assert(Names2:forall k0,List.In k0[strlit "bal_accounts";Yag false] ->FLOOKUP(globals p)k0=FLOOKUP(globals en)k0).
{ intros name[<-|[<-|[]]];apply OpenKeys;cbn;tauto. }
assert(SiteFrame:table_heap_frame sc en packet stop)by(destruct HeapEn;constructor;assumption).
destruct(Yfo6 sc en p bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop stop owns Seed Warm SiteFrame HF(fun name I=>KeysEn name(or_intror(or_intror I)))Names2(proj1 After) (or_intror(conj eq_refl eq_refl)))as(Scan0&_).
assert(KeyLog:w2n(YE bs)+64<=w2n log).
{ destruct Inv as(_&All).
destruct(All ws eq_refl)as(_&idxJ&_).
destruct idxJ as(idx&heap0&sk&j&owner&tab&_&SK&J1&Cap&_&After0&_).
change(FLOOKUP(globals sc)sk_key=Some(ValWord(YE bs)))in SkSite.
rewrite SkSite in SK;injection SK as<-;rewrite Jsite in J1;injection J1 as<-;exact After0. }
assert(BSKey:w2n bs+80<=w2n(YE bs))by(pose proof Places as(b2&_&_&_&_&_&_&_&Kb&_);exact Kb).
assert(Recipient:Ytl sc msg bs)by(exists ptr;exact(conj PtrLow(conj PtrEnd(conj Target(proj1 Dest NZ))))).
pose proof(YeoK sc en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(YeoK en p msg bs stop stop InEn HF ltac:(lia))as InP.
pose proof(Yfo7 sc msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(Yfo8 sc en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(Yfo8 en p msg stop stop EntryHead HF)as HeadP.
assert(StorageP:YqH p tx fence).
{ refine(Yitr e en p bs tx fence packet stop stop Cold Storage0 _ HeapEn HF).
pose proof Full as(h0&_&_&_&Ph&_&_&_&_&Fm&Mf&End0&_).
pose proof(eq_trans(eq_sym Ph)(table_heap_before _ _ _ _ SiteFrame))as E0;injection E0 as ->;lia. }
assert(FeeP:YeV tx log p).
{ destruct Owned as(world&item&_&_&_&_&G).
assert(Count:FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals sc)(strlit "journal_n"))by exact(GKeep _(or_introl eq_refl)).
pose proof(Yitx sc en bs tx log msg fence first packet stop _ G SiteFrame ltac:(lia)Count(conj(Ycc e sc eq_refl(proj1 FeeStart))(YDj e sc tx log eq_refl(proj2 FeeStart))))as FeeEn.
refine(Yitx en p bs tx log msg fence first stop stop owns(proj1 InitEn)HF ltac:(lia)_ FeeEn).
apply OpenKeys;unfold Y8c;cbn;tauto. }
assert(RowsP:Ydl p tx)by exact(Yity e en p bs tx msg fence first packet stop stop owns0 Full Cold HeapEn HF).
exists bo,arr,pl,rows,n,bs,ws,key,tx,log,buf,dir,floor,fence,first,packet,stop.
split;[|split;[|split;[exists b;exact(conj Rb(conj Tb Pl))|split;[exact Ts|split]]]].
3:{ destruct(proj2(proj1 Scan0))as(h2&ps2&rs2&zs2&os2&fs2&ix2&_&Dir2&_);exact(proj1(proj2 Dir2)). }
3:{ split;[|split;[|split]].
- exists packet,stop;split;[exact(table_heap_before _ _ _ _ SiteFrame)|split;[exact(table_heap_after _ _ _ _ HF)|split;[exact(table_heap_aligned _ _ _ _ HF)|split;[exact Bound|]]]].
intros a _ La;rewrite(table_older_words _ _ _ _ HF a ltac:(lia));exact(table_older_words _ _ _ _ SiteFrame a La).
- exact(eq_trans(table_memory_domain _ _ _ _ HF)(table_memory_domain _ _ _ _ SiteFrame)).
- exact(eq_trans(table_byte_order _ _ _ _ HF)(table_byte_order _ _ _ _ SiteFrame)).
- intros g[<-|[<-|[<-|[]]]];(eapply eq_trans;[first[exact WsAfter|apply Names2;cbn;tauto]|]).
+exact(GKeep(strlit "ws")ltac:(unfold Yr3;cbn;tauto)).
+exact(KeysEn(strlit "bal_accounts")ltac:(cbn;tauto)).
+exact(KeysEn(Yag false)ltac:(cbn;tauto)). }
2:{ split.
- refine(Ysb en p msg ltac:(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in MsgLow;lia)_(Ysb sc en msg ltac:(change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in MsgLow;lia)_(Ordered0 msg Named))).
+intros a I;apply(table_older_words _ _ _ _ HF);unfold YD in I;lia.
+intros a I;apply(table_older_words _ _ _ _ SiteFrame);unfold YD in I;lia.
- exact Linked. }
split.
{ pose proof(system_builder_storage_key_bound _ _ _ _ _ _ Geom).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geom).
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geom).
change(w2n Yy)with scratchStart in Bound.
exact(conj Digit(conj Nib(conj SpPl(conj PlBs(conj KeyBo(conj H(conj H0(conj H1(conj(proj2 Journal)(conj BSKey(conj KeyLog(conj Room(conj Span(proj2 Bound)))))))))))))). }
split;[exact Origin|split;[exact NamesP|split]].
{ refine(conj Lay(conj Link(conj Handles(conj _ _))));unfold p,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact Mo|reflexivity]. }
split;[exact(conj After(conj ColdP Current))|split;[exact FieldsP|split;[exact Scan0|]]].
exact(conj(conj InP HeadP)(conj RowsP(conj StorageP FeeP))).
Qed.
End Qcwq.
Module Qcwr.
  Import QYy QZy QhA Qek.
Import Q6w.
Import Q4C QaD Qas.
Import QUS Q0q Qgk QcK QXH Qcu Qag QGS QJ QVV Qw2 QJm Qx9 QSb Qdv.
Import Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qb3 QaG Qah QQ QaH Qgk QAi Qac Qai QJ Qab Qaj QQt QcG QkY QfF QY QN QG Qby Quf QcU7 Qcm8 QhQ QcU6 QsG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qau Qap.
Import alignment.
Import Qib QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qg4 QbP.
Import Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import QcwC.
Import Qcvg QcwD Qib.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeW.
Import Qb2.
Import Q4B QcwF QcwG Qi4 Qim QcQ0 Qjx QfI QcU1 QLN Qb4 QnJ QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb0 Qb7 QcH Qa2 QkD Qlp QeA Qan.
Import Qe9 QmH QZF QeB Qat QYX.
  Lemma YjNO {F}(s:state 64 F)bs msg(owns:word 64->N->Prop): (forall ev,YF s ev ->Yl s ev 112=Word msg) -> (exists ptr,sourceBase<=w2n ptr/\w2n ptr+20<=w2n bs/\Yl s msg 32=Word ptr) ->w2n msg+40<=scratchStart ->owns(n2w 88:word 64)(w2n bs+80-88) ->Yjv s msg owns/\ (Yoy(Ydf s) ->Yp2 s bs msg(Ydf s)) /\ Yny owns s.
Proof.
intros Ptr(key&Low&High&Name)Fit Area.
assert(Query:Ycg 20 owns key).
{ assert(Size:w2n key+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
split;[exact Size|intros a(j&J& ->)].
exists(n2w 88:word 64),(w2n bs+80-88);split;[exact Area|].
unfold YD;rewrite(YoW key 20 j Size J).
change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split;[intros dst Eq;rewrite Name in Eq;injection Eq as<-;exact Query|].
split.
- intros(e&r&E&R&Tag)ev rec tail(X&Y&Ch).
rewrite E in X;injection X as<-;rewrite R in Y;injection Y as<-.
pose proof(YmQ _ e r _ Ch _(spill_root(Ydf s)e r Tag))as Eq.
injection Eq as ->.
apply YiHR;split.
+left;exists msg,key;refine(conj(Ptr e E)(conj Name(conj(or_introl eq_refl)(or_introl _)))).
left;lia.
+intros[|i pre]p q rest Bad;discriminate Bad.
- intros ev Act;exists msg,key;exact(conj Fit(conj(Ptr ev Act)(conj Name Query))).
Qed.
  Theorem YjNP input ctxt s0 k lower(x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->Yit start(lower+1) ->reached QG.entry_call start driver head ->lower+1<=clock head ->reached QG.entry_call start Ycj x ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->YF head child ->Ycs head.
Proof.
intros D start U P Setters Auth Transfers At Time Rx Run Head Cut Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Ym0 start lower(lower+1)ltac:(lia)Auth)as Auth1.
pose proof(evaluate_clock _ _ _ _ Run)as Tick.
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
pose proof(f_equal(@globals _ _)Head:globals head=globals y)as Gh.
pose proof(Yao _ _(proj1 active_writer_table)(start_call,x)(proj1 Mx)eq_refl _ _ Run)as Kev.
pose proof(Yao _ _(proj2 active_writer_table)(start_call,x)(proj1 Mx)eq_refl _ _ Run)as Kcur.
cbn[snd]in Kev,Kcur.
assert(ActiveX:YF x child)by(unfold YF in*;rewrite<-Kev,<-Gh;exact Active).
destruct(Y0a input ctxt s0 k lower x child D U P Rx ltac:(lia)ActiveX)as(rec&Fr&Cur&Lo&Gap).
assert(CurH:FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gh,Kcur;exact Cur).
pose proof(YiQj input ctxt s0 k lower D U P(Yivy input ctxt s0 k lower D U P Setters Auth) (YiC _ _ Setters) (proj1 Auth1)Transfers head At Time child rec Active CurH)as(Stack&_).
pose proof(Ye8 input ctxt s0 k _ _ head(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
exists child,rec;exact(conj Fr(conj Lo(conj Gap(conj Active(conj CurH(conj Empty Stack)))))).
Qed.
Theorem YjNQ input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->Yit start(lower+1) ->reached QG.entry_call start driver head ->reached QG.entry_call start YaA p ->ordinary_open_state start(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->YbF p msg ->Ybi p child msg ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->lower+1<=clock y ->lower+1<=clock head ->YAP head dir(w2n tx) ->YMW head dir ->Yj6k start head/\YbF head msg/\ YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf head).
Proof.
intros D start U P Seeds Setters Auth Transfers At Rp Open Order Links Prep PX Store Same Snap Txs StartRun Head Cut Time ReadLimit CacheLayout.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Ym0 start lower(lower+1)ltac:(lia)Auth)as Auth1.
destruct(YjNB input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x y head child D U P Seeds Rp Open Prep PX Store Same Snap Txs StartRun Head Cut)as(Live&Fee&St&Words).
destruct(YjNC input ctxt s0 k lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x y head child D U P Seeds(YiC _ _ Setters)Auth1 Transfers Rp Open Links Prep PX Store Same Snap Txs StartRun Head Cut)as(Active&Height&Link112&HeadLinks).
destruct Open as(Orders&_&Names&_&_&_&_& (Recipient&_) &_).
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
set(base:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
destruct Live as(Reg0&Cold&Cache).
assert(Warm:YbF head msg).
{ change(w2n msg+176<=w2n(theWord(Yl head msg 152)) /\w2n(theWord(Yl head msg 152))+88<=w2n(theWord(Yl head msg 160))).
rewrite !Words by(unfold message_offsets;cbn;auto);exact Order. }
destruct(YiO8 head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ base Reg0 ReadLimit Warm FloorBound)as(hp0&parts&records&zones&index&Hptr&Max&Frozen&G&ReadSpan).
set(read:=fun b len=>YeW head hp0 dir parts records zones b len \/YV index b len)in*.
set(owns:=fun b len=>base b len \/read b len)in*.
assert(Reg:YbK head bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet))by exact(conj G(proj2 Reg0)).
assert(CoverR:YfH dir(w2n arr+128) (w2n tx)owns head).
{ exists hp0,parts,records,zones,index;split;[exact Hptr|split;[exact Frozen|]].
intros b len Q;exact(conj(or_intror Q)(ReadSpan b len Q)). }
assert(Reads:exists sel:word 64->N->Prop,YfH dir(w2n arr+128) (w2n tx)sel head/\Yga sel head/\ (forall p len,sel p len ->owns p len) /\(forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx)).
{ exists(YibQ head(w2n tx)owns).
split;[exact(YibS head dir(w2n arr+128)(w2n tx)owns CoverR CacheLayout)|].
split;[exact(YibR head(w2n tx)owns)|].
split;[intros q len Q;exact(proj1 Q)|].
intros q len Q;pose proof G as(h2&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B).
destruct(B q len(proj1 Q))as(Lp&Sz&_);exact(conj Lp(conj Sz(proj1(proj2 Q)))). }
pose proof(YjNP input ctxt s0 k lower x y head child D U P Setters Auth Transfers At Time(reached_trans _ _ _ _ _ _ Rp PX)StartRun Head Cut Active)as Placed.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;left;left;left;left;exact I0).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I0|I0];[exact(Sub _ _ I0)|left;right;exact I0]).
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88))by(apply Sub;apply Ylb).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Rp PX))as Mx.
assert(NamesHead:YbC head log).
{ destruct(Names _ _ PX)as(Jx&Cx);destruct journal_globals_fixed as[(_&CJ)(_&CC)].
split;rewrite(f_equal(@globals _ _)Head:globals head=globals y).
- rewrite(Yao _ _ CJ(start_call,x)(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ StartRun);exact Jx.
- rewrite(Yao _ _ CC(start_call,x)(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ StartRun);exact Cx. }
assert(Only:forall ev,YF head ev ->ev=child).
{ intros ev Act;unfold YF in Act,Active;rewrite Active in Act;injection Act as E0;exact(eq_sym E0). }
assert(Src:sourceBase<=w2n bs)by(change(w2n YG)with 2701132496 in SpPl;unfold sourceBase;lia).
destruct(YjNO head bs msg owns ltac:(intros ev Act;rewrite(Only ev Act);exact Link112)ltac:(destruct Recipient as(ptr&Lo&Hi&_&B);exists ptr;split;[exact Lo|split;[exact Hi|rewrite Words by(unfold message_offsets;cbn;auto);exact B]])ltac:(lia)Area)as(Query&Initial&Target).
destruct(YjNE head bs pl rows n bo arr tx log buf msg fence first owns(proj1 Reg)Sub Src BsKey ltac:(lia)NamesHead St(proj2 Fee)Cold)as(world&kb&X&Bundle).
assert(Protected:YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf head)).
{ refine(YiSg input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first D At U P Setters Auth Transfers Time _).
intros Root Fields;exact(YiSQ head bs pl rows n bo arr tx log buf msg fence first world kb X ltac:(lia)ltac:(lia)Root Fields Bundle). }
split;[|exact(conj Warm Protected)].
pose proof(path_mapped _ _ _ _ M At)as Mh.
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,msg,fence,first,packet,stop,owns;cbv zeta.
split;[exact Digit|split;[exact SpPl|split;[lia|split;[lia|split;[lia|split;[exact Sub|split;[exact KeyArr|split;[exact Geo|]]]]]]]].
split.
{ intros q Visit;exact(Yl8 driver head _ q log(proj1 Mh)ltac:(split;vm_compute;reflexivity)Visit NamesHead). }
split;[exact(proj1 Reg)|split;[exact Query|split;[exact Initial|]]].
split;[intros ev Act;rewrite(Only ev Act);exact HeadLinks|].
split;[intros ev Act;rewrite(Only ev Act);unfold Ybw;rewrite Height;reflexivity|].
split;[exact Mh|split;[apply Cover;right;split;reflexivity|split;[exact Room|split;[exact Target|split;[exact Protected|]]]]].
split;[exact Nib|split;[exact(Yj6j start head(proj1 M)At)|split;[exact Cover|split]]].
- exact(conj(conj Reg(proj1 Fee))Placed).
- exact Reads.
Qed.
End Qcwr.
Module Qcws.
  Import lemmas.
Import QGS QY1 QOt QSR QaE Q22 QcmH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch QsQ QcK Qaa Qap QaG QaV QQ QaH Qdg Qgk QAi Qac Qaq QJ QaU QbK QkY QfF QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcDG Qcb3 Qcb9 QJm QAm Qx9.
Import HostMemory.
  Section Reads.
Context {reads:ReadPieces}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis Bound:w2n log+YP<=w2n tx.
Definition depth_journal(s:S):=depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s/\ YeV tx log s/\(untouched_reads log owns)s tx fence.
Lemma depth_journal_frame(s t:S):YH ev ->owns fence(w2n first-w2n fence) ->mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->depth_journal s ->depth_journal t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep(D0&Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp&old&fresh&warm&Ptr&Al&Max&_&_&Fm&Msg&End&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl) (message_words_field s t bs tx msg fence first owns hp 48 Gr Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia) (fun a Fit Ne=>Keep a Ne ltac:(lia)))ltac:(YIg) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite Yq in*by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.
Theorem depth_journal_calls(en z:S)r:mapped en ->YF en ev ->YH ev ->Yer ev ->depth_journal en ->owns fence(w2n first-w2n fence) ->evaluate(Ya4,en)=(r,z) ->Yah r ->lower<=clock z -> (forall site f args x body ls rt o y,YFB f=true ->YJ site f args ->reached Ya4 en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->depth_journal call ->depth_journal y) ->depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:Yez Ya4 en depth_journal Ya4).
{ refine(Yhhg en ev msg depth_journal M A R C(proj1(proj2(proj2(proj2(proj1 Seed))))) (fun s t=>depth_journal_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(Ybz Ya4 en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_journal_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow||contradiction.
Qed.
End Depth.
End Reads.
End Qcws.
Module Qcwt.
  Import QaE QXH Qcji QY1 QnT Q22 QcmH Qcws QRU QbL2 Qb3z QbAw Qb3 QkM Qbe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa QaG Qab QY Qad QZa QaV Qbf Qaj Qdb Qdx QbK QZJ Qch Qap QaK QaO Qam QZ QU Qcu Qag QJ Qaq Qac QQ QbI QG QN QT QdV Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import QtS QaR QkY QfA Qig QFM Q4m Qb3x QcK QdF Qb12 Qmv Qae QyU Qb3y Qbf QbRb QT QHK Qw3 QbI QaG QQ Qac QJ Qaj Qdx QN Ql3 Qak.
Import extra.
Local Opaque evaluate Yi.
Local Lemma fee_globals {F} f:@YqE f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Ql3.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YqE in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Import QGS Qcb9 Qcb3 QRj QAm QaU.
Import HostMemory.
  Section Reads.
Context {reads:ReadPieces}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).
Theorem phased_dispatch_journal(en z:S)r:mapped en ->YF en ev ->YH ev ->Yer ev ->P en ->owns fence(w2n first-w2n fence) ->evaluate(YaN,en)=(r,z) ->Yah r ->lower<=clock z -> (forall gate,reached YaN en YBa gate ->P gate ->Yfoc gate ev msg) -> (forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->Yzw f=true ->f<>strlit "memcpy" ->YJ site f args ->reached YaN en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->off<>24 ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key -> (forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->Yl t ev 112=Yl s ev 112 ->Live R t).
{ intros R Reg s t Ms(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St)hp top i Hi AA AK A B C Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R(proj1 Gr)Reg Ptr Top(proj1 Span)_ _ Dom Byte _ LogBefore Count(message_words_field s t bs tx msg fence first R hp i(proj1 Gr)Ptr Hi ltac:(unfold message_offsets;cbn;lia)Keep) (Keys _(or_introl eq_refl))Fee St);try(apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h&_&_&_&Ptr0&_&_&_&_&Lo&Fit&End&_).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite Yq in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(Yene s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+refine(YwO s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,R fence(w2n first-w2n fence) ->reached YaN en root initial -> (forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) -> (forall q,extra q=true ->Yez root initial(Live R)q) ->site_invariant_check(fun q=>extra q||Yeoa q)(fun q f=>outside_copy f&&mark q f)root=true ->Yez root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(YeoG root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply orb_true_iff in Test as[Pure|Store].
+exact(Same s t Ms(YdJ no_reads Yh3 q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(SiteEv:YF s ev)by(unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
*destruct q;try discriminate Msg;pose proof(YNe _ _ _ _ _ Run Good)as ->.
destruct(YbRn _ _ Msg)as(i&Inside& ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YbRm en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(Qb3x.Y4z _ _ _ _ Run)as[v V].
destruct(YNs YZW YpK dispatch_writer_exclusion YaN FEMPTY dispatch_message_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybr _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yn;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbT s t _ _ _ _(Ybj s _ msg(n2w i)Named)V Run))a).
-- unfold Yl;apply(proj2(proj2(YbT s t _ _ _ _(Ybj s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&_&_&_&Ph&_&_&_&_&_&Room&Top&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as<-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yq in E by lia;lia.
*destruct q;try discriminate Frame;pose proof(YNe _ _ _ _ _ Run Good)as ->.
destruct(YbRt _ _ Frame)as(i&Inside& ->).
pose proof(proj2(Ybr _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yn;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(YtE s t _ _(ev+n2w i)%w scratchStart Ms(YdQ s _ ev i SiteEv)ltac:(rewrite Yq by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(Qb3x.Y4z _ _ _ _ Run)as[v V].
destruct(YNs Y7u YpK dispatch_frame_nested YaN FEMPTY dispatch_frame_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w& ->).
unfold Yl;apply(proj2(proj2(YbT s t _ _ _ _(YdQ s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yq in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs&Args&Lookup&Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(Yb3 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcD x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(YejW x y args body ls rt ret(proj1 Mx)Enter Run)as(h&nb&Hp&_&_&Mem&D&B&_&G&Top&Fit&End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as<-.
refine(Move x y Mx Prior h(Yac h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(YmB h nb)ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate))_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbS2 f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yn y hp)by(unfold Yn;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
*intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(Yh0 body(set_locals ls(dec_clock x))a(proj1 Mx) (YbS1 x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
*exact(Yh0 body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx) (YUW x _ _ _ _ _ ev _(proj1 Mx)Cur(Y1L ev Rec)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+pose proof(Ybz YaN en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:Yez YaN en P YBa).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&FloorH&_).
destruct(YeoE s t h o Ms Ptr Max Run Good)as(mid&last&Visit&Named&Tail&End&Top&Fit&G&Dom&Byte&Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yac h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(YmB _ _)ltac:(lia) (G journal_key ltac:(discriminate))_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yl;apply Words;right;rewrite Yq by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(YI _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yac h(n2w 24))in*.
set(R:=Yai owns h top).
assert(Expanded:Y7 mid bs tx msg fence first R).
{ refine(Y4d s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1(proj1 Prior))))Ptr Top(YmB _ _)ltac:(lia) (G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_&Cat) &Sep) &Rest) &Extra);destruct Extra as(ExF&ExU);exact(conj(conj(conj(conj Expanded Cat)Sep)Rest)(conj ExF(reads_wider mid log owns R tx fence ltac:(intros;now left)ExU))). }
assert(Copied:Yfoa mid ev msg).
{ exact(Yfod s mid ev msg bs tx fence first h owns(proj1(proj1(proj1(proj1 Prior))))Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached YlD mid site x ->YPE site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid YlD(fun _=>false)YPE(or_introl Region)To Phase ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)as((((Rt&Cat) &Sep) &Rest) &Extra).
exact(conj(conj(conj(conj(Yen last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)(conj(proj1 Extra)(reads_narrow en last log owns R tx fence fence(proj2(proj2 Initial)) (proj2 Extra)))). }
assert(Plan:Yez YaN en P YaN).
{ refine(Check owns en YaN copy_leaf Y5c Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow||contradiction.
Qed.
End Dispatch.
End Reads.
End Qcwt.
Module Qcwu.
  Import Qcji QY1 QaE Q22 QcmH Qcws.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Qa5r QaAM QaEt Qmx QJ QQ Qdx QkY QfA QtS Qae Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QGS Qcb9 Qcb3 Qln Qig Qaq Qap QZ Qby.
Import HostMemory.
  Section Reads.
Context {reads:ReadPieces}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma dispatch_bitmap_journal(en x z:S)site args body ls rt r:mapped en ->YgY en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->reached YaN en site x ->YJ site(strlit "compute_jumpdests")args ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(YbrH _ _ _ Here(or_introl eq_refl)))as((fp&sp&Fp&Sp&Range&Upper) & (h&fp0&sp0& (_&Fp0&Sp0) &_&_&Floor&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(Yn9 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(YbVY x z args body ls rt v Mx Enter Eval)as(len& -> &N&Fit).
destruct(Y44 call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
pose proof(proj1 Gr)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Top:Yn z hp)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns(proj1 Gr)Region Ptr Top(N.le_refl _)_ _ D B _ LogBefore _(message_words_field call z bs tx msg fence first owns hp 48(proj1 Gr)Ptr ltac:(lia)ltac:(unfold message_offsets;cbn;lia)W)ltac:(YIg)Fee St);try(rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(YIH call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+refine(YwO call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*unfold Yl;apply Keep;right;lia.
Qed.
End Dispatch.
End Reads.
End Qcwu.
Module Qcwv.
  Import alignment.
Import QZy Qcjn Qcji QSR QbKx QcH Qio Q22 QcmH Qcws QXH QYy.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QiN QdO Qbm QcG QGI Qac Qab Qb4Z QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM Qx9 QAm QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qcd Qio QaH QfF QkY QcK QkM Qak QdF QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU.
Import QGS QJm Qcb9 Qa9 Qap QUS QDI QcbA Qb4Y Qa0 Qbm.
Import extra.
Import Qdt QaT Qat QbKx QhA QDI QcH Qa0 Qbm QbKy QcbB.
  Section Reads.
Context {reads:ReadPieces}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma mark_journal(s t:S)side row dst key value ret: (forall b len,base b len ->owns b len) ->List.In row(YCi side) -> (match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YM9 side bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yitw s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q(Seed&Fee&St)Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret(proj1(proj1(proj1 Seed)))Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.
Theorem code_mark_journal x z body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped start ->reached QG.entry_call start(YlP transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses x z body ls rt r Sub Rec M At KeyAt En Eval Flow(proj1 Seed))as Post.
destruct Seed as(Seed&Saved);destruct KeyAt as(bs0&Bs0&Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (table_arguments transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
set(key:=YE bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(YfoO start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(YCt x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(mark_journal call z(Some false) (Build_record_table 40 52 56 8)dst key(n2w 1)v Sub ltac:(unfold YCi,tx_rows;cbn[List.In];tauto)ltac:(cbn;tauto)Slot Mx Dst Key Val Eval _(conj Seed Saved)Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YD;rewrite(YoW key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem address_mark_journal x z field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped x -> (field=QhA.Yt1 \/field=block_reads) -> (exists key,Ya x(strlit "addr")key/\Ycg 20 owns key) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow(Seed&Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key&Named&Query).
destruct(YcD x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&First&End&Bs&Ts&_).
destruct(YCt x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(mark_journal call z(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v Sub ltac:(now left)ltac:(now left)Slot M D K V Eval _(conj Seed Saved)Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
refine(mark_journal call z(Some true)YaL dst key(n2w 1)v Sub ltac:(apply in_or_app;right;now left)I Slot M D K V Eval _(conj Seed Saved)Post).
split;[reflexivity|now right].
Qed.
End Storage.
End Reads.
End Qcwv.
Module Qcww.
  Import Qcji QY1 Qcws Qcjo Q22 QcmH Qcwv QbL2 QFM Qcu QaG Qw3 QRx QRj QXH Qig QLH Qaca QbL1 QYy Qaq.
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
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS QaD QaT Qa9 QQ QN QT QJ QaQ QaE QiN QdO QcG Qac Qab QJX QJs Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC Qx9 QAm Qag QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QG QT QN QQ QJ Qr5 Qaq QaH QfF QkY QcK QaD Qb3 Qas Qac QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT.
Import QGS QJm Qcb9 Qa9 Qap QUS Qaq.
Import extra.
Import QaT Qat QhA Qag QcbB.
  Section Reads.
Context {reads:ReadPieces}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem warm_phase_journal(en u z:S)q args p ls rt o lower:mapped en ->YH ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u -> (forall b len,base b len ->owns b len) ->Yzw(strlit "warm_address")=true ->YJ q(strlit "warm_address")args ->reached YaN en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yah o ->lower<=clock z ->YF call ev ->P call ->YF en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_&Outer)|(key&top&mid&Eq&Mark&Path&At&Name&Al&Size&Copied)].
{ exfalso;exact(Yfox q _ args W Outer Here eq_refl). }
unfold YPE in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(Yfov q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(Yfou q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(YfoY mid u z q key ev p ls rt o lower P(fun _=>False) (proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same) (fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:YAt s msg dst).
{ assert(EvMid:YF mid ev).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Yfob mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None(Build_record_table 152 20 24 4)dst key(n2w 1)ret Sub ltac:(now left)I(proj1 Target)Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t dst key ret Sub Rec Ms T K Val Exec(proj1 Old)Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(Ytv key top addresses Al Size)].
Qed.
End Storage.
End Reads.
End Qcww.
Module Qcwx.
  Import Qcji QY1 QnT QaE Q22 QcmH Qcws.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QaV QJ QQ Qdx QkY QfA QtS Qaa Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw3 Qaj Qab Qaq Qa4 ProtectedGlobal Qb4R QCa QdF Qb12 Qak.
Import Qc7 Qbo QhA QDI.
Import Q2H Qb4S QGS QcDR Qcb9 Qcb3 QG Qap Qaa QcK QY.
Import HostMemory.
  Section Reads.
Context {reads:ReadPieces}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Definition account_journal_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\ (forall q g xs u p loc sh o t,YepX q g ->g<>strlit "acct_empty" ->reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem account_journal_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->Yzw f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold Yzw in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(YepW x z f args body ls rt r P lower YuS account_leaf 5 M _ _ _ Non(YepY f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y4P in A;subst a;exact(Witness u o t At Run Out Time Prior).
+destruct(YeoJ a A)as[tab ->].
destruct(YT3 tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(YlP tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(Ybz body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
destruct(YcD u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y5f(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y5e sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YZZ sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbU name _(YbM name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))LogBefore _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))ltac:(YIg)Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbU _ _(YbM _ 5)_ empty_count sub t _(proj1 Mu)Run). }
split.
+exact(YIH sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbU _ _(YbM _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YwO sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YVC input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End Reads.
End Qcwx.
Module Qcwy.
  Import QcbK Qcji Qcjj Qcjk Qcjp Qcjq Qcjo Qcjr Qcjs Q22 QcmH Qcws Qcwt Qcwu Qcwv Qcww Qcwx QYy QZy QhA QcbE QcbF QaD Qas QUS Q0q Qgk QcK QXH Qaq QGS QfO Qht QJ QVV QJm Qx9 Qcb8.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qb3 QaG Qht QaH Qdg Qgk QAi QJ Qab Qaj QQt QcG QfO QkY QfF QN QG Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap.
  Section Reads.
Context {reads:ReadPieces}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal(after:S)frame:=forall depth,reached YaA after Ya4 depth ->Yx depth=Yx after -> ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) ->forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->reached Ya4 depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call frame ->J frame call ->J frame y.
End Tail.
End Reads.
End Qcwy.
Module Qcwz.
  Import Qcjh QY1 Qcji Qcjt QaE Q22 QcmH Qcws Qcwy Qcju Qcjw QXd QQs QbJ6 Q4I QyN Qcq Qmv Qbo Qc9 Qab QkY QS7 Qm6 QbL0 QcbK QEs QYy QLH QZy QhA QcbE QcbF Qas QUS Q0q Qgk QcK QXH Qak QGS QJ Ql4 QVV QJm Qx9 Qcb8.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qm6 QU QaG QQ QaH Qdg Qgk QAi Qac Qbr Ql4 QJ Qab Qaj QQt QcG QkY QfF QY QN QG Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap.
  Section Reads.
Context {reads:ReadPieces}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition journal_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcL call ->Yx call=Yx after -> (exists depth,reached YaA after Ya4 depth/\Yx depth=Yx after/\reached Ya4 depth YcL call) ->YF call frame ->YAt after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YCT head YnM written 20 24 second ->Yzs head second upper 20 24 ->Data frame head ->YU7 call head written ->reached YcL call Yg9 head ->evaluate(Yg9,head)=(r,last) ->YaX r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last.
Theorem delegation_from_journal_loop(after:S)frame:mapped start ->reached QG.entry_call start YaA after ->YH frame ->Ytl after msg bs ->YQp after msg stop ->YdH after frame msg ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n log+YP<=w2n tx ->journal_authorization_loop after frame ->delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab&Target&Floor&MsgB&TabB) (w&Ev&Slot&Handle)Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active(Live&Fee&Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(YfoV depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcL,One)))by(vm_compute;reflexivity).
pose proof(Ybz Ya4 depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Yfhy=Some(ValWord msg)).
{ apply(Yfl call frame 112 msg Active(Ycr call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:Ytl call msg bs).
{ destruct Recipient as(ptr&L&H&A&B);exists ptr;unfold Yl in*;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=YdZ raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yah]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(Yitn call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mc(proj1 Live)Region Rd Rc Eval)as(written&second&upper&head&last&te&ben&auths&count&r&H&Base&Order&St&New&Sg&Fg&CountKeep&Site&Run&Good&Clock&End&Tv&Bv&A&Nn&Wr&Sf&Msg&Tenv&Benv&Auths&Count&I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names&Dom&Byte& (hp&h&P&Q&Le) &Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as<-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns(proj1(proj1(proj1 Live)))Region H Q Le _ _ Dom Byte _ LogBefore CountKeep(message_words_low call head bs tx msg fence first owns written(proj1(proj1(proj1 Live)))H(fun a Fit _=>Keep a(or_introl Fit)))ltac:(YIg)Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region(YI _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
Qed.
End Tail.
End Reads.
End Qcwz.
Module Qcx0.
  Import QOt QSR QY1 Qcjy QaE QnT Qaz Q22 QcmH Qck8 Q9N QcDy Qca QbK Qf5 Qdb Qck5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QaV QJ QQ Qdx QkY QfA QtS QfO Qht Qad Qae Qaa Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb4B Qbf Qaj Qab QUz Qaq QaU Qa4 ProtectedGlobal Qb4R QCa QdF Qb12 Qak.
Import Qc7 Qbo QhA QDI.
Import Q2H QGS QcDR Qcb9 Qcb3 QG Qap Qaa QcK QY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qck7 QKD QVk.
  Section Reads.
Context {reads:ReadPieces}.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example read_checked:forallb(phrase_tree_check YuS account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.
Definition loop_rollback(msg:word 64)(owns:word 64->N->Prop)(bs tx log fence:word 64)(u:S):=w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log/\w2n log+YP<=w2n tx/\ YeV tx log u/\(untouched_reads log owns)u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma loop_rollback_region msg(owns more:word 64->N->Prop)bs tx log fence x y: (forall b len,owns b len ->more b len) -> (loop_rollback msg more bs tx log fence x ->loop_rollback msg more bs tx log fence y) ->loop_rollback msg owns bs tx log fence x ->loop_rollback msg owns bs tx log fence y.
Proof.
intros Inc Step(A&B&L&Fee&St).
destruct(Step(conj A(conj B(conj L(conj Fee(reads_wider x log owns more tx fence Inc St))))))as(A1&B1&L1&Fee1&St1).
exact(conj A1(conj B1(conj L1(conj Fee1(reads_narrow x y log owns more tx fence fence St St1))))).
Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Ydl u tx).
Local Abbreviation Track:=(loop_rollback msg owns bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall q g xs u p loc sh o t,YepX q g ->g<>strlit "acct_empty" ->reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Local Definition reader_plan(b:prog 64):=Yfm(fun q=>YuS q||YmL q) (phrase_tree_check YuS account_leaf 8)b.
Lemma getter_plan:reader_plan(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_read_body input ctxt s0 k(call z:S)body r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped call ->reader_plan body=true ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial(Witness&Calls).
set(Live:=fun s=>P s/\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm((Init0&Rows0) &Trk);split.
2:{ intros First;destruct(Trk First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Init0))))Region E Dm Bm Fee St). }
split;[|exact(YDt s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }
assert(Atom:forall q u o v,YuS q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaX o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y4P in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post&TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+destruct(YeoJ a A)as[tab ->].
destruct(YT3 tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(YlP tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post&Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YJ q g xs ->QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in evaluate(child,sub)=(o,t) ->Yah o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post&Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(Ybz body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior&Track0).
destruct Prior as(((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0).
destruct(YcD u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y5f(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y5e sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YZZ sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbU name _(YbM name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _(message_words_low sub t bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a ltac:(lia)))ltac:(YIg)Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbU _ _(YbM _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA t msg).
{ exact(YIH sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&End&_).
unfold Yn in H0;rewrite Ptr in H0;injection H0 as<-.
exact(YHz sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Ywj sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yv7 sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YVC input ctxt s0 k sub t a v D Reach High Run).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbU _ _(YbM _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YwO sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YVC input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:Yez body call Live body).
{ refine(Y3E body call Live(fun q=>YuS q||YmL q) (phrase_tree_check YuS account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaP _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&B&_).
exact(Same s t Ms(YdJ no_reads Yh3 a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(Ybz body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaP _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Yep6 body call Live lower YuS account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia) (Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow||contradiction.
Qed.
Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->List.In f loop_readers ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qca.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.
End Reads.
End Qcx0.
Module Qcx1.
  Import Qck9 Q5l Qa4 QnT QSR Qaz Q22 QcmH Qcx0 Qck8 Qck4 Qat Qah QQ QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QQ QG Qaf QJ Qaq Qac QaV Qan Q9z QyN Qca.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgn Qck7 QGS Qcb1 QAm QJm QbR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QbNR QbJe QXv QaR QKD QVk QkY Qa9.
  Section Reads.
Context {reads:ReadPieces}.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)Ylz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recovery_rollback input ctxt s0 k(x t:S)site args b ls rt o bs pl tx log msg fence first written second(owns:word 64->N->Prop) :evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site x ->YJ site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(o,t) ->Yah o ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->Yis start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Y7 entry bs tx msg fence first owns ->Yjf entry written second -> (forall w,FLOOKUP(globals entry)(strlit "ws")=Some(ValWord w) ->Ya1 start w) ->loop_rollback msg owns bs tx log fence entry ->loop_rollback msg owns bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb Work0(BSKey&KeyLog&LogTx&Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Ybz _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Yiu6 input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low&High&World).
pose proof(YN _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Ylz)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YR6 _ _ _ _ Re)(Yaa _ _ _ D)).
pose proof(Yv7 entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yo(auth_row written a0))with written in L;lia. }
destruct(Yfjr entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y3f o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfv6 entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)ltac:(lia)BSKey KeyLog KeyOwn Pre RT H Ht Sp1(Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(YbU _ _(YbM _ 8)_ recovery_count entry t _(proj1 Me)Run)ltac:(YIg)ltac:(intros wx ax Nwx Lox _ Hix;destruct(Work0 wx Nwx)as(Fr0&_& (dg&Dg&Du) &_);apply Low;[lia|intros d0 Hd;pose proof(eq_trans(eq_sym Dg)Hd)as Eqd;injection Eqd as<-;lia|exact Hix])Fee St).
Qed.
End Reads.
End Qcx1.
Module Qcx2.
  Import QckG Qcjn QOt QSR QbZ Qcji QcbA Q22 QcmH Qcws Qck8 Q9N Qck4 Qck5 QckE.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat Qa0 Qau QfS QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QaR QiN QdO Qbm QcG QGI Qac Qab Qb4Z QJX QJs Qek Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM QbZ Qx9 QAm QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qbz Qio QaH QfF QkY QcK QkM QdF QaR QfO Qht QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau Qat QaT QU.
Import QGS QJm Qcb9 Qa9 QUS QDI QcbA Qb4Y Qa0 Qbm Qck7 QVk QkY Q7D Qap QcH Qek QcbB QfA QbZ QfO Qht.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qbz Qio QaH QfF QkY QcK QkM QdF QaR QfO Qht QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Import QbKx Qdt QhA QDI QckF.
  Section Reads.
Context {reads:ReadPieces}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Theorem journal_loop_mark_site(x z:S)field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->mapped start ->reached QG.entry_call start(YlP field)x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->(live call/\Ydl call tx) ->YeV tx log call ->(untouched_reads log owns)call tx fence -> (match field with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Ycg 20 Kx key end) ->(live z/\Ydl z tx) /\YeV tx log z/\(untouched_reads log owns)z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(YCt x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
assert(Apply:forall side row Kx,List.In row(YCi side) -> (match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl call(YM9 side bs tx msg)(record_offset row)=Word dst ->Y7 call bs tx msg fence first Kx -> (match side with Some block=> (block=true ->row=YaL) /\Ycg(record_key_size row)Kx actual|None=>True end) ->Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->YeV tx log z/\(untouched_reads log owns)z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(reads_return call z log owns _ tx fence _ St(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v(Yi6 call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval _ _ _ _ _ Fee(reads_wider call log owns _ tx fence(fun _ _ O=>or_introl O)St))).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only&Size&Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b&len&O&C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg&Dom&Slot&Dst&Key&Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some true)YaL Kx ltac:(apply in_or_app;right;now left)I Slot R(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YE bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(YfoO start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns ltac:(unfold YCi,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YD;rewrite(YoW key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yl call ev 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yl call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
refine(Apply None(Build_record_table 152 20 24 4)Kx ltac:(now left)I _ R I Dst Key Val).
change(Yl call msg 152=Word tab);unfold Yl.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.
End Reads.
End Qcx2.
Module Qcx3.
  Import Qck9 Q5l QY1 QckI Qaz Qcjy Q22 QcmH Qcx0 QU Qb5 Qck5 Q9N Qck4 Qat QQ Qad QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag QQ QG QJ Qac Qae Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qo3 Qav Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QaR QVk QkY Q7D Qau QZM Qa9.
Import QckN QJl QbjT Qek QcH Qo3 Qag Qav Qmv Q2c QG Qab.
Import lemmas.
  Section Reads.
Context {reads:ReadPieces}.
Local Abbreviation root:=(Yh guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")YmX root=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reserved_code_hash(start head s t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yn s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in let larger:=fun b len=>owns b len \/(b=hp/\len=32)in live owns s ->exists en fin,reached root s YiK en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")clen/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ evaluate(YiK,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ live larger en/\Ycg 32 larger hp/\(Ydl s tx ->Ydl en tx) /\(loop_rollback msg owns bs tx log fence s ->loop_rollback msg owns bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_& (Sc&_) & (hq&a0&b0&Hq&Al&Cap&_) &_) &_).
pose proof(Yne _ hq hp Hq H)as ->.
destruct(YiuA s t hp clen _ _ _ ret Ms H Cap Clen(Y6j start s M Base Root)Run)as(en&fin&Visit&Hh&Hc&Loc&Top&Span&AllNames&Dm&Bm&Keep&Eu&Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(YmB hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))ltac:(intros a Up;apply Keep;[change(w2n YG)with 2701132496;change(w2n Yy)with 2952790016 in Up;lia|right;lia])Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid&Rows).
assert(Group:Y7 en bs tx msg fence first larger).
{ refine(YgqF s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YE bs) (w2n pl)ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ ltac:(YIg)ltac:(intros wx ax Nwx Lox _ Hix;apply Keep;[|now left];pose proof Old as(_&_& (_&Px) &_);destruct Px as(w1&it&ow&by0&_&_&_&_& (Fr1&_) &_& (h1&_&_&_&_&Nm1&_) &_);pose proof(eq_trans(eq_sym Nm1)Nwx)as Eqw;injection Eqw as<-;lia)Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
split;[exact Fit|].
intros x(j&Jj& ->);exists hp,32;split;[right;auto|unfold YD].
rewrite(YoW hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End Reads.
End Qcx3.
Module Qcx4.
  Import Qck9 Q5l QY1 Qaz Qcjy Q22 QcmH Qcx0 QU Qb5 Qck5 Q9N Qck4 Qat QQ QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ QY Qac Qae Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QVk QkY Q7D QZ Qa9.
Import QckN QJl Qek Qmv QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import QckO QckP QkM Qby Q22 QcmH Qcx3.
  Section Reads.
Context {reads:ReadPieces}.
Theorem reserved_set_code(start head s t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yn s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YE bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in let larger:=fun b len=>owns b len \/(b=hp/\len=32)in Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->let Q:=fun x=>live larger x/\Ydl x tx in(forall en x y v dst desc,reached root s YiK en ->reached YiK en(Yh guestFn_jset)x ->Ycg 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->Yl x tx 48=Word dst ->Q x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback msg owns bs tx log fence x ->loop_rollback msg owns bs tx log fence y)) -> (forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback msg owns bs tx log fence x ->loop_rollback msg owns bs tx log fence y)) ->live owns s ->Ydl s tx ->(live owns t/\Ydl t tx) /\(loop_rollback msg owns bs tx log fence s ->loop_rollback msg owns bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Old)as(en&fin&Visit&Hh&Hc&Loc&Eu&Back&Jen&Words&Rows&TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback msg owns bs tx log fence).
set(Q:=fun y=>Q0 y/\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->Yj y=Yj x ->Q x ->Q y).
{ intros x y My E((Jx&Rx) &TrackX).
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own) (f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
split;[|change(Ydl(Yj y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in*;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in*;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y/\(Track x ->Track y)) ->Q y)by(intros x y(_&Tx) (Ly&Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(YiuE en Q tx ptr clen hp Men Same _ _(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E)) (fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(reached_trans _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
- intros x((((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_) &_);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx&Rx) &J0).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm) (proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm) (fun a _=>table_older_words _ _ _ _ Fm a)High Fr(or_introl Pre)BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Jx)as(Jy&Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own) (table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm)) (table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm) (table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm) (fun a Bound _=>table_older_words _ _ _ _ Fm a Bound)L(Nm _(or_intror(or_intror(or_introl eq_refl)))) (message_words_low x y bs tx msg fence first larger h0(proj1(proj1(proj1(proj2 Jx)))) (table_heap_before _ _ _ _ Fm) (fun a Fit _=>table_older_words _ _ _ _ Fm a Fit))World Fee St). }
destruct(Same fin t(YI _ _ _ _ Run Ms)Back End)as((Lt&Rt) &Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(Yen t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.
End Reads.
End Qcx4.
Module Qcx5.
  Import QaT Qck9 Q5l QY1 Qio Qcjy QckM Qa0 Qcx0.
Import QbK1 SiteTracker QaV Qb3.
Import QckQ QckU QbF9 QyN QcDo QpI QdF QaU Qdv QaD Qas QJ Q22 QcmH Qcx4 QU Qck5 Q9N Qck4 Qw2 Qat QQ QcK Qap QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq QY Qac QaV Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QVk QkY Q7D QZ Qa9.
Import QckN QJl Qek Qmv QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import QckO QckP Qby Q22 QcmH Qcx3.
  Section Reads.
Context {reads:ReadPieces}.
Theorem authorization_code_site(start head call hs u t:S) (lower:N) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab key q xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL call ->reached YcL call Yjr hs ->Ya hs(strlit "authority")key ->Ycg 20 owns key ->lreach Yjr hs q u ->YJ q(strlit "set_code")xs ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let s:=set_locals ls(dec_clock u)in evaluate(b,s)=(o,t) ->Yah o ->lower<=clock t ->YH child ->(forall a len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp a len ->owns a len) ->YbW bs tx log bo arr floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->Yl head msg 152=Word tab -> (forall x,reached YcL call(Yh guestFn_jset)x ->YbC x log) ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in(forall(R:word 64->N->Prop)p x y v,(forall a len,owns a len ->R a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcL call p x ->Ya x(strlit "addr")key ->Ycg 20 R key ->evaluate(p,x)=(Some(panSem.Return v),y) ->lower<=clock y ->live R x ->Ydl x tx ->(live R y/\Ydl y tx) /\(loop_rollback msg owns bs tx log fence x ->loop_rollback msg owns bs tx log fence y)) ->live owns s ->Ydl s tx ->(live owns t/\Ydl t tx) /\(loop_rollback msg owns bs tx log fence s ->loop_rollback msg owns bs tx log fence t).
Proof.
intros M Base Root Hs Auth Query Path Here Enter s Run Fin Time Fr Sub Geo BsW Ord Sp Pl Mt Tw Link Journal live Step Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Mc.
pose proof(reached_trans _ _ _ _ _ _ Hs(Y8 _ _ _ _ Path))as Ru.
pose proof(path_mapped _ _ _ _ Mc Ru)as Mu.
destruct(YfVo call u q xs b ls rt(proj1 Mc)Ru Here Enter)as(-> &ptr&clen&Hcode&Hlen&_).
pose proof(YhiV hs u q _ xs _ ls rt key(proj1 Mu)(or_introl eq_refl)Path Here Enter Auth)as Addr.
destruct(YcD u t(strlit "set_code")xs _ ls rt o(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[ret ->].
pose proof(Ybz _ _ _ _ _ _ _ _ _ Ru Here Enter)as At.
pose proof Old as((_&_& (hp&a0&b0&H&_) &_) &_).
pose proof Geo as(BL&LB&BA&AT&AF).
refine(reserved_set_code start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ptr ret M Base(reached_trans _ _ _ _ _ _ Root At)H Hlen Run Fr ltac:(apply Sub;left;apply Ylb)ltac:(apply Sub;left;left;apply active_key_region)ltac:(lia)AF BsW Ord Sp Pl ltac:(lia)ltac:(lia)Mt Tw Hcode ltac:(apply Sub;left;right;auto)_ _ Old Rd).
- intros en x y v dst desc Visit Rj Q T K V Slot OldX EvalX.
split.
2:{ intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
set(row:=Build_record_table 48 32 32 8).
refine(reads_return x y log owns _ tx fence _ St(mutable_jset_rollback x y bs tx log msg fence first(fun a len=>owns a len \/(a=hp/\len=32))row dst hp desc v(path_mapped _ _ _ _(Mu:mapped s) (reached_trans _ _ _ _ _ _ Visit Rj))ltac:(left;apply Sub;left;right;split;reflexivity)_ _ _(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))BL L _ _ Slot _ Q T K V(proj1(proj1(proj1(proj2(proj1 OldX)))))EvalX Fee(reads_wider x log owns _ tx fence(fun _ _ O=>or_introl O)St))).
- left;apply Sub;left;left;left;left;auto.
- left;apply Sub;left;left;right;auto.
- left;apply Sub;left;left;left;right;right;right;left;right;auto.
- unfold tx_rows;cbn[List.In];unfold row;tauto.
- cbn;lia.
- now right;left. }
refine(loop_code_publish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp _ child addresses head written second tab Ex YiK en x y dst hp desc v(path_mapped _ _ _ _(Mu:mapped s)Visit)Rj _ Fr Geo Pl Mt Tw Ord Link(Journal x(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Rj)))Q T K V Slot EvalX OldX).
intros a len O;left;exact(Sub a len O).
- intros p x y v Kind Hit Inh(X&RX)EvalX.
pose proof(YaP _ _ _ _ Hit)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
refine(Step(fun a len=>owns a len \/(a=hp/\len=32))p x y v(fun _ _ O=>or_introl O)Kind(reached_trans _ _ _ _ _ _ At Hit)(Inh key Addr)_ EvalX ltac:(lia)X RX).
split;[exact(proj1 Query)|intros c C;destruct(proj2 Query c C)as(a&len&O&Fit);exists a,len;exact(conj(or_introl O)Fit)].
Qed.
End Reads.
End Qcx5.
Module Qcx6.
  Import Qck9 QckM Qcjy QJs QJX Q22 QcmH Qcx0 Q9N QckW QckX QPC Q2G Q7P QFq Q3u QckT Qdv QbM2 QckS QcDi QiN Qck4 Qck5.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QU QQ QN QT QJ QZ QaQ QiN QdO QbE QcG QGI Q2G Qac Qab Qb4Z QJX QJs QxM Qek Qb3.
Import panLang.
Import Q7P QFq Q3u Qaj Qby.
Import QPC QkM Qx9 QAm Qdv QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 QaH QfF QkY QcK QkM QfO Qht QaD Qae QfA Qb3 Qas QZ Qac QcG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT QU Qae QxM QbE.
Import QGS QJm Qcb9 Q2G Qa9 QUS QcbA Qb4Y Qck7 QVk QkY Q7D Qap Qek QcbB QfA QfO Qht.
  Section Reads.
Context {reads:ReadPieces}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbA s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Local Abbreviation L:=(commit_layout start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second tab Ex).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation Track:=(loop_rollback msg owns bs tx log fence).
Theorem loop_commit input ctxt s0 k lower(en t:S)key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start commit en ->lower<=clock t ->YbC en log ->mapped en ->Ya en(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YH ev ->YbW bs tx log bo arr floor ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->w2n written<=w2n second ->Yl head msg 152=Word tab ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->live en ->live t/\(Ydl en tx ->Ydl t tx) /\(Track en ->Track t).
Proof.
intros D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds PB MT TW Ord Link Run(Layout&Data).
assert(Owned:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
set(IH:=fun x:S=>mapped x ->commit_rows x tx fence/\L x/\(Ydl en tx ->Ydl x tx) /\(Track en ->Track x)).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->IH s ->IH z).
{ intros s z Ms Eq Dom Byte Is _.
destruct(Is Ms)as((St&hp&H&A) &Ls&Ready&TrackS).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
split;[|split;[|split]].
4:{ intros Old;destruct(TrackS Old)as(A0&B0&L0&Fee&St0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 s z(proj1(proj1(proj1(proj2 Ls))))Owned Eq Dom Byte Fee St0). }
2:{ exact(YiuH start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex s z Owned Ord Ms Eq Dom Byte Ls). }
2:{ intros R0;destruct(Ready R0)as(hq&Hq&Rq).
exists hq;split;[unfold Yn;now rewrite Gl|].
intros i Off;destruct(Rq i Off)as(r0&Sl&Ry).
exists r0;split;[unfold Yl;rewrite Mem;exact Sl|].
exact(ready_frame s z hq hq r0 Ry(N.le_refl _)Dom Byte(fun b n c _ _=>f_equal(fun m=>m c)Mem)). }
split.
- apply(YFx s z tx fence St Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YYF s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem]. }
assert(Final:IH t).
{ refine(Y3J en t IH ret Map Run _ Same _(fun _=>conj(proj1(proj2(proj2 Data)))(conj Layout(conj(fun R=>R)(fun J=>J))))).
- intros x y Eq Ix My.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-Eq;exact My).
exact(Same x y Mx(f_equal(fun w=>(memory w,globals w))Eq)(f_equal memaddrs Eq)(f_equal be Eq)Ix My).
- intros body u v value Kind Visit Eval Iu Mv.
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct(Iu Mu)as(C&Lu&ReadyU&Ju0).
destruct Kind as[->| ->].
2:{ pose proof(YSH u v value Mu(YenI u tx fence(proj1 C))Eval)as Eq.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dm&_&Bm&_);exact(Same u v Mu Eq Dm Bm Iu Mv). }
pose proof(Ym2 en u commit jset(or_introl eq_refl) (proj1 Map)Visit)as Bind.
assert(Ju:YbC u log).
{ destruct Names as(J&Cap);split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto|vm_compute;intuition|simpl;intuition]. }
destruct(YiuI start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev owns head written second tab Ex en u v key value Map Visit Key Q Base Fr Bounds PB MT TW Ord Link Ju C Eval Lu)as(Lv&KeepRows).
split.
2:{ refine(conj Lv(conj(fun R=>KeepRows(ReadyU R))_)).
intros Old;destruct(Ju0 Old)as(A&B&L0&Fee&St).
refine(conj A(conj B(conj L0 _))).
pose proof(proj1(proj1(proj1(proj2 Lu))))as Gr.
pose proof Gr as(h&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzr en u tx(proj1 Map)Visit Ts)as(dst&arg&val&_&Slot&Tab&Arg&Value).
pose proof(Yzb en u key(proj1 Map)Key Visit)as K0.
change(Ya u(strlit "key")key)in K0.
refine(mutable_jset_rollback u v bs tx log msg fence first owns Yxp dst key val value Mu ltac:(apply Base;left;right;split;reflexivity)_ _ _ Ju(proj1 Bounds)L0 _ _ Slot _ Q Tab K0 Value Gr Eval Fee St).
- apply Base;left;left;left;left;auto.
- apply Base;left;left;right;auto.
- apply Base;left;left;left;right;right;right;left;right;auto.
- now right;left.
- cbn;lia.
- now left. }
destruct Bounds as(BL&LB&BA&AT&AF).
refine(proj1(YeqM en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base _ BL ltac:(lia)ltac:(lia)ltac:(lia)(proj1 Ju)(proj2 Ju)C Eval)).
destruct Lu as(_& (Sc&_) &_).
destruct Sc as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Tables|];exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX. }
pose proof(proj2(Final(YI _ _ _ _ Run Map)))as(Lt&Rt).
split;[|exact Rt].
split;[exact Lt|].
exact(loop_commit_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses input ctxt s0 k lower en t key ret D Init U Pair Root Time Names Map Key Q Base Room Fr Bounds Run Data(proj1(proj2 Lt))).
Qed.
End Storage.
End Reads.
End Qcx6.
Module Qcx7.
  Import Qck9 QY1 Qcjy Q22 QcmH Qcx0 Qck8 Q9N QcDy QZM Qby QckZ Qck5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QJ QQ Qdx QkY QtS QfO Qht Qad Qaa QU Qac QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaj Qab ProtectedGlobal Qb12.
Import Qc7 QhA.
Import QGS Qcb9 Qcb3 Qap Qaa QcK.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qck7 QKD QVk.
  Section Reads.
Context {reads:ReadPieces}.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Ydl u tx).
Local Abbreviation Track:=(loop_rollback msg owns bs tx log fence).
Theorem loop_nonce(s t:S)ret:mapped s ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YH ev ->owns fence(w2n first-w2n fence) ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->P s -> (forall f,f=guestFn_get_account \/f=guestFn_modify_state_commit ->forall en last v,reached(Yh guestFn_increment_nonce)s(Yh f)en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->P en ->evaluate(Yh f,en)=(Some(panSem.Return v),last) ->P last/\(Track en ->Track last)) ->P t/\(Track s ->Track t).
Proof.
intros Ms Order Outside Rec Region Run Initial Step.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros ss tt Ms0 E Dm Bm(Init0&Rows0);split;[|exact(YDt ss tt tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec ss tt Ms0 E Dm Bm Init0). }
set(R:=fun u:S=>mapped u ->P u/\(Track s ->Track u)).
assert(Lift:forall u v,Yj v=Yj u ->R u ->R v).
{ intros u v E Ru Mv.
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite<-E;exact Mv).
destruct(Ru Mu)as(Pu&Ju);split.
2:{ intros First;destruct(Ju First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L u v(proj1(proj1(proj1(proj2(proj1 Pu)))))Region(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
exact(Same u v Mu(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Pu). }
refine(YiuK s t ret R R Ms(fun _=>conj Initial(fun R=>R))Lift Lift _ _ _ _ Run(YI _ _ _ _ Run Ms)).
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_introl eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
- intros pre At Rpre;pose proof(proj1(Rpre(path_mapped _ _ _ _ Ms At)))as(((_&_& (h&a0&b0&H&Al&Cap&_) &_) &_) &_).
exists h;exact(conj H(conj Al Cap)).
- intros sub y h top At Rx Fm Nm Hi My.
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Rx Mu)as((((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0) &J0).
pose proof(table_heap_before _ _ _ _ Fm)as Ptr.
pose proof(table_heap_after _ _ _ _ Fm)as Top.
pose proof(table_heap_span _ _ _ _ Fm)as Grow.
pose proof(table_heap_aligned _ _ _ _ Fm)as Align.
pose proof(table_older_words _ _ _ _ Fm)as Keep.
pose proof(table_byte_order _ _ _ _ Fm)as B.
pose proof(table_memory_domain _ _ _ _ Fm)as Dom.
assert(Keys:forall key,List.In key dispatch_names ->FLOOKUP(globals y)key=FLOOKUP(globals sub)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message sub y bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow) (table_block_pointer _ _ _ _ Fm) (table_transaction_pointer _ _ _ _ Fm)Dom B(fun a Bound _=>Keep a Bound)L0(Nm _(or_intror(or_intror(or_intror(or_introl eq_refl))))) (message_words_low sub y bs tx msg fence first owns h(proj1 Gr)Ptr(fun a Fit _=>Keep a Fit)) (Nm _(or_intror(or_intror(or_introl eq_refl))))Fee St). }
assert(Next:registered_scan_tables y bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA y msg).
{ exact(YIH sub y bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm0&Mf&End&_).
pose proof(Yne sub h0 h H0 Ptr)as Eq0;subst h0.
exact(YHz sub y tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub y h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Ywj sub y written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yv7 sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
apply Hi;exact High.
+split.
*refine(packet_cache_message_write start sub y h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- apply Nm;right;right;left;reflexivity.
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YwO sub y bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- apply Hi.
destruct Rec as(Lo&Up&_);change(w2n ev+280<=2965299200)in Up.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros en last v At Inh Ren Eval Ml.
destruct(Ren(path_mapped _ _ _ _ Ms At))as(E0&J0).
destruct(Step _(or_intror eq_refl)en last v At Inh E0 Eval)as(E1&J1).
exact(conj E1(fun R0=>J1(J0 R0))).
Qed.
End Dispatch.
End Reads.
End Qcx7.
Module Qcx8.
  Import Qckb Qck9 Qa4 QnT Qag Q22 QcmH Qcx0 Qck8 Q9N QU QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaV QcK.
Local Opaque evaluate Yi guestAst.
Import QyN QXd.
Import SourceSemantics Parameters.
Import QKD Qmv Qaa Qae Qad.
Import QpI SiteTracker QVk.
Import QGS Qcb9 Qcb3 Qap.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qck5.
Import Qck2 Qcdh QcDx QsA Qy4 Qag Qhr Qca QkM.
  Section Reads.
Context {reads:ReadPieces}.
Theorem cache_authorization_setter(start head u t:S)ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns q args body rt o initial key0(watch:word 64->Prop)child addresses:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg9 head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->written<>second ->lreach Yg9 head q u ->YJ q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(body,entry)=(o,t) ->Yah o ->Yn head initial ->w2n initial<=w2n Yy ->Ya u(strlit "authority")key0 ->w2n fence<=w2n written -> (forall c,watch c ->w2n c+8<=w2n written \/w2n Yy<=w2n c) ->YH child ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child addresses(fun b len=>b=key0/\len=24)in live entry/\Ydl entry tx ->cache_below entry written -> (live t/\Ydl t tx) /\cache_below t written/\ (loop_rollback msg owns bs tx log fence entry ->loop_rollback msg owns bs tx log fence t).
Proof.
intros M0 Base Global W S0 Dist Lex Here En entry E Fin Init InitCap Key0 FW Outside Fr live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Fields) &Rows0)Below.
pose proof(Yhie head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix)Rows0)as RowsT.
destruct(Yhic head u t ls written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns start q args body rt o initial key0 M0 Base Global W S0 Dist Lex Here En E Fin Init InitCap Key0 Lay(conj Sc Ix))as(Lt& (Sct&Ixt) &Tbt&Kept&Read).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Global(Y8 _ _ _ _ Lex)))as Mu.
assert(Me:mapped entry)by exact Mu.
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mu)En)as Id;change(body=Yh guestFn_htab_set)in Id;subst body.
destruct(YcOd _ t o(proj1 Me)E Fin)as[ret ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(YqA _ t hp ret Me H Al Cap E)as(Gk& (stop&Ht&At&Span)).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"))by(apply Gk;left;reflexivity).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals entry)(strlit "ts"))by(apply Gk;right;left;reflexivity).
destruct(evaluate_invariants _ _ _ _ E)as(Dm&_&Bm&_).
pose proof(Yv7 entry written second hp Tb H)as Floor.
pose proof(proj1 Sc)as(_&_&_&_&_&_&_&Bs&Tx&_).
destruct(packet_lookup start entry t hp stop written bs pl rows n bo arr tx log buf msg fence first packet owns H Ht At Span Dm Bm BG TG(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_htab_set,entry)(proj1 Me)eq_refl _ _ E)ltac:(lia)ltac:(lia) (fun a K=>Kept a(or_introl K))Read Below(proj1 Sc)Cold Cache)as(Bt&Ct&Pt).
split.
2:{ split;[exact Bt|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_lookup entry t bs tx log msg fence first hp stop owns(proj1 Sc)H Ht(proj1 Span)BG TG Dm Bm ltac:(intros;apply Kept;left;lia)Read L _ ltac:(YIg)Fee St).
exact(YbU journal_key _(YbM journal_key 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)entry t _(proj1 Me)E). }
split;[|exact RowsT].
split.
- split;[exact Lt|].
split;[exact(conj Sct Ixt)|split;[exact Tbt|]].
intros a A;rewrite(Kept a(Outside a A));exact(Wt a A).
- split;[exact(conj Sct Ixt)|split;[exact(conj Ct Pt)|]].
refine(YikY entry t bs tx msg fence first addresses hp stop child owns(proj1 Sc)H Ht(proj1 Span)Dm Bm TG ltac:(intros;apply Kept;left;lia)Read _ Fields).
unfold Yl;apply Kept;right.
destruct Fr as(Lo&Hi&_);change(2952790016<=w2n child)in Lo;change(w2n child+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Reads.
End Qcx8.
Module Qcx9.
  Import Qck9 QckB Qcjn Qcjy Qio QaT Q22 QcmH Qcx0 Qcx1 Qck8 Q9N Qck4 Qck5 Qb3 QU Qaq Qckf QbJf Qek QaR Qat Qah QQ QcK Qap QN Qaj QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ Qaq Qac QaV Qan QyN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgn Qck7 QGS Qcb1 QAm QJm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QckA QaR QVk QkY Q7D QZ Qa9.
Import Q9s Qckg QWs QbNM QaB QRD Qr8 QckE QaD Qas QDI Qdt QhA.
  Section Reads.
Context {reads:ReadPieces}.
Theorem cache_warm_capture input ctxt s0 k(head x z t:S) (child:word 64)b ls rt rv p loc sh o(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yng x ->QJ.entry_call x(strlit "recover_authority")[Yt4]b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Yis start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child in(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->w2n written+88<=w2n second ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head child 168=Word tab ->let u:=set_var(strlit "rec")rv(set_locals(locals x)z)in FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]p loc sh ->let call:=set_locals loc(dec_clock u)in evaluate(p,call)=(o,t) ->Yah o ->live x/\Ydl x tx ->exists key,rv=ValWord key/\ reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first(Yk7 owns key)written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child owns(fun p len=>p=key/\len=24)t/\Ydl t tx/\Ycg 20(Yk7 owns key)key/\ (loop_rollback msg owns bs tx log fence x ->loop_rollback msg owns bs tx log fence t).
Proof.
intros D start G Enter entry Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw live Sub Order Link Free TabHead u Ev En call Eval Fin(Old&Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M G)as Mx.
assert(Here:YJ Yng(strlit "recover_authority")[Yt4])by(destruct selection_ast as(_&_& ->&_);split;reflexivity).
assert(Own:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Same:forall s y,mapped s ->Yx y=Yx s ->memaddrs y=memaddrs s ->be y=be s ->live s ->live y).
{ exact(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child Own Order Fr). }
destruct(cache_authority_seed input ctxt s0 k head x z Yng child[Yt4]b ls rt rv written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns tab D G Here Enter Run Nz Fr Pre BsA ArrF BsW Ord Dig Sp Pl Bo Bt Mt Tw(conj(Same x entry Mx eq_refl eq_refl eq_refl Old)Rows0))as(key&Ptr&Erv&Recovered&RowsZ&RT&Q).
set(watch:=(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)).
set(Ex:=fun(p:word 64)(len:N)=>p=key/\len=24).
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex Own Order Fr)as Transport.
pose proof(Transport z call(YI _ _ _ _ Run Mx)eq_refl eq_refl eq_refl Recovered)as Seed.
assert(Mc:mapped call)by exact(YI _ _ _ _ Run Mx).
destruct(YdG u _ _ p loc sh _ _ _ 0%nat(strlit "addr")(Var Local(strlit "rec"))(proj1 Mc)En warm_address_lookup eq_refl eq_refl)as(arg& -> &A&K).
unfold u in A;cbn[eval lookup_kvar set_var set_locals locals]in A;rewrite FLOOKUP_UPDATE,Erv in A;injection A as<-.
destruct(Yfuy call t o(proj1 Mc)Eval Fin)as(ret& ->).
rewrite(proj1 warm_address_facts)in Eval.
pose proof(fun Hf=>YaG _ _ call t ret Hf Eval)as RS;destruct(RS eq_refl)as(mid&SetRun&EndRun).
destruct(YT3 warm_addresses call mid None(proj1 Mc)SetRun I)as(pb&ll&rr&v&fin&Callee&Body& ->).
destruct(YCt call warm_addresses pb ll rr(proj1 Mc)Callee)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
change(Ya call(strlit "addr")actual)in Actual;fold call in K;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(SlotHead:Yl call child 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1 Seed))))by(right;left;left;reflexivity);exact TabHead. }
change(Yl call child 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
set(sub:=set_locals ll(dec_clock call)).
assert(Full:Y7 sub bs tx msg fence first(Yk7 owns key)).
{ pose proof RT as(hz&_&_&_&Hz&Az&Lz&_).
destruct(YBr z bs tx msg fence first hz _ RT Hz)as(os&fs&wm&_&_&_&_&Frame).
exact(Frame sub hz Hz Az(conj(N.le_refl _)Lz)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
set(R:=Yk7 owns key).
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
set(Ext:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex).
assert(Init:Ext sub)by exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second watch child owns Ex sub R(Transport call sub Mc eq_refl eq_refl eq_refl Seed)Full).
pose proof(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet endp R child owns head written second tab Ex sub fin key(n2w 1)v R Mc Fr(fun b0 len H=>Inc b0 len(Sub b0 len H))Pl Bt Link Free Full Q Dst Key Val Body(conj Init RowsZ))as(Final&RowsF).
pose proof(YI _ _ _ _ Body Mc)as Mf.
destruct(evaluate_invariants _ _ _ _ EndRun)as(Dm&_&Bm&_).
assert(Exit:Ext t).
{ exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second watch child owns Ex(Inc _ _ Own)Order Fr fin t Mf(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)Dm Bm Final). }
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl(set_locals(locals call)fin)t _(proj1 Mf)EndRun)as Read.
exists key;refine(conj Erv(conj Exit(conj(YDt fin t tx RowsF(f_equal fst Read)(f_equal snd Read)Dm Bm)(conj Q _)))).
intros Track.
pose proof(Same x entry Mx eq_refl eq_refl eq_refl Old)as LiveE.
pose proof(proj1(proj1(proj1(proj2 LiveE))))as Group.
assert(InitJ:loop_rollback msg owns bs tx log fence entry).
{ destruct Track as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L x entry(proj1(proj1(proj1(proj2 Old))))Own eq_refl eq_refl eq_refl Fee St). }
destruct(recovery_rollback input ctxt s0 k x z Yng[Yt4]b ls rt(Some(panSem.Return rv))bs pl tx log msg fence first written second owns D G Here Enter Run I Pre ltac:(apply Sub;left;left;apply active_key_region)Dig Sp Pl Group(proj1(proj2(proj2(proj1 LiveE))))ltac:(intros wx Nwx;pose proof LiveE as(_&_& (_&Px) &_);destruct Px as(w1&it&ow&by0&_&_&_&_&Wk1&_& (h1&_&_&_&_&Nm1&_) &_);pose proof(eq_trans(eq_sym Nm1)Nwx)as Eqw;injection Eqw as<-;exact Wk1)InitJ)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
destruct(same_journal bs msg tx log fence first R L z sub RT(Inc _ _ Own)eq_refl eq_refl eq_refl Fee St)as(Fs&Ss).
assert(MsgSlot:Yl sub msg 152=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1 Init))))by(right;left;right;left;reflexivity);exact Link. }
destruct(mark_fee_links sub fin bs tx msg fence first R log None(Build_record_table 152 20 24 4)tab key(n2w 1)v Full ltac:(now left)I MsgSlot Mc Dst Key Val Body ltac:(apply Inc;apply Sub;left;left;left;left;split;reflexivity) (Inc _ _ Own)I ltac:(apply Inc;apply Sub;left;left;right;split;reflexivity)ltac:(apply Inc;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity)Fs(reads_wider sub log owns R tx fence Inc Ss))as(Ff&Sf0).
pose proof(reads_narrow sub fin log owns R tx fence fence Ss Sf0)as Sf.
exact(same_journal bs msg tx log fence first R L fin t(proj1(proj1(proj1(proj2 Final)))) (Inc _ _ Own)Read Dm Bm Ff Sf).
Qed.
End Reads.
End Qcx9.
Module QcxA.
  Import Q5l QY1 QOt QSR QaE QnT QhW Q22 QcmH Qck8 Q9N QcE2 QcE0 Qck4 Qck5 QQZ Q7D Qa4 Qah QfF Qaj.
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
Import Qaz QZ Qan.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaT Qa9 QY QQ QN QT Qaf QJ QZ QaQ QaE QiN QdO QcG Qac Qab QJX QJs Qaa.
Import panLang.
Import Q7P QFq Qaj Qby Qaa.
Import QPC Qhr Qx9 QAm Qcw Qag QbM2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qclc QcHE QkY Q9K Qah QdZ Qai QG QAD.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qae Qas QAD.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qc7 Qai QdZ Qan QhW Qh9 QY Qbo QAD.
Import panProps.
Import Qah.
Import finite_map.
Import string.
Import mlstring.
Import Qby.
Import panLang.
Import Qdx Q7P Qat Qa9.
Local Opaque evaluate Yi guestAst.
Import QcHE Q7P QbM2 QcHF.
Import QGS QJm Qcb1 QbJ0 QaEz Qgk Qdg Qap QcHe QdZ QckA QbNL Qaa QkY Q7D QZ QZM Qlq Qa9 QAD.
Import Qck7 Q7q QRj QKD QVk Qck9 Q22 QcmH Qcx0.
  Section Reads.
Context {reads:ReadPieces}.
Local Example tail_names_checked:List.forallb(fun key=>call_global_check key(preserves_key key 14)after_block_read)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_witness input ctxt s0 k lower(head after depth entry t:S) (child:word 64)r(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)tab(addresses Ex:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after child ->reached YaA after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth after_block_read entry ->evaluate(after_block_read,entry)=(r,t) ->YaX r ->lower<=clock t ->owns(n2w 88)(w2n bs+80-88) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 child msg tab a)child addresses Ex in live entry/\Ydl entry tx ->(live t/\Ydl t tx) /\ (owns(YE bs)64 ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YeV tx log entry ->(untouched_reads log owns)entry tx fence ->YeV tx log t/\(untouched_reads log owns)t tx fence).
Proof.
intros D start U Pa Origin Root(Fr&_&rec0&Cur&Ahead)At Same Rel Run Flow Cut Pre BsA ArrF BsW Ord Npl Sp Pl Bo Bt Mt Tw live(((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst) &Rows0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Rel)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me.
pose proof(proj1 Me)as Code.
destruct(Y6O entry t r Code Run Flow)as[v ->].
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(Yv7 entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(Yne entry h1 hp H1 H)as E1;subst h1.
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&NibEarly).
assert(Order:Ybe start w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact NibEarly).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry pl D Origin(reached_trans _ _ _ _ _ _ At Rel)Npl)as(nib1&Name1&GapPl).
rewrite Bound in Name1;injection Name1 as<-.
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&a&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
pose proof(Y9i input ctxt s0 k entry t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet endp nib v owns Pre D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Sc Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Ht&Atop&Sp2&_).
destruct(Yie after_block_read entry t(w2n hp)v Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run)as(next&Hn&Grow).
unfold Yn in Ht;rewrite Ht in Hn;injection Hn as<-.
pose proof(proj1 Grow)as Sp1.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Names:forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals entry)key).
{ intros key I;pose proof(proj1(List.forallb_forall _ _)tail_names_checked key I)as Check;cbv beta in Check.
exact(YbU key _(YbM key 14)after_block_read Check entry t _ Code Run). }
pose proof(Yao _ _(proj1 ws_pointer_after_init) (after_block_read,entry)Code eq_refl _ _ Run)as World.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Low SP Size;apply(YkW entry t a v Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k entry t hp nib a lower v D Hit H Cap Size Bound Low SP U Pa Run Cut). }
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a)by(intros;apply Keep;lia).
split.
2:{ intros KeyOwn BsKey KeyLog LogTx Fee St.
assert(Check:List.forallb(Qag.entry_ok journal_key Yr6)(functions guestAst)=true/\ keeps_key journal_key Yr6 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YE bs) (w2n pl)ltac:(lia)BsKey KeyLog KeyOwn Pre RT H Ht Sp1 _ _ Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(Yao _ _(proj1 Check)(after_block_read,entry)Code(proj2 Check)_ _ Run)ltac:(YIg)ltac:(intros wx ax Nwx Lox _ Hix;rewrite Name in Nwx;injection Nwx as<-;apply Keep;lia)Fee St);apply Names;cbn;tauto. }
destruct(YHk _ depth(proj1 M)To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y7s depth entry _(YN _ _(proj1 M)_ _ To)Order0 Rel)as(fp&sp&Fp&Spp&Range).
assert(High:forall a,w2n child<=w2n a ->memory t a=memory entry a).
{ intros a Hi;pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Cap.
exact(Ydyt input ctxt s0 k entry t v nib a hp sp lower D Hit ltac:(lia)H Cap Spp ltac:(lia)U Pa Cut Bound ltac:(lia)Run). }
destruct(Yhig entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht Atop(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>Y0k entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)ltac:(lia)BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(YdV t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split;[|exact(Yhii entry t bs tx msg fence first owns hp top RT Pre Rows0 H Ht Sp1 ltac:(lia)Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))].
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Ywj entry t written second hp top Tb H Ht Atop(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read entry a D Origin(reached_trans _ _ _ _ _ _ At Rel)NibA)as(na&Na&GapA).
rewrite Bound in Na;injection Na as<-;apply Keep;lia. }
destruct(Y60 child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up].
2:{ change(scratchStart<=w2n a)in Up;change(w2n hp<=scratchStart)in Cap.
destruct W as[[Early0|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early0 as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- destruct Inside;lia.
- subst a;apply High;destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
- subst a;rewrite Yq in Up by(pose proof(w2n_lt hp);lia);lia.
}
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yq in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
- split;[exact(conj Next Ixt)|].
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Keep;lia.
}
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht Atop(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YXJ entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(Yhpb t tx hp top Rows Sp1))))|].
split.
*unfold Yl in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(SameJ:forall j,j<=168 ->Yl t msg j=Yl entry msg j).
{ intros j Hj;unfold Yl;apply Band;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite(SameJ 16 ltac:(lia)),(SameJ 32 ltac:(lia));auto.
Qed.
End Reads.
End QcxA.
Module QcxB.
  Import QSR QY1 Qcjy Qaz.
Import Q5l Q22 QcmH Qck8 Q9N QcEe QcER Qck4 Qw2 Qck5 Qag Qaq.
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
Import Qaz.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QQ QN QT QJ QaQ Qb5 QiN QdO QcG QGI Qac Qab Qb4Z QJX QJs Qb3 Qaa.
Import panLang.
Import Q7P QFq Qby Qaa.
Import QPC QkM Qx9 QAm Qag QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcb2 QcHE QkY Q9K QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qr5 Qa6 Qbz Qaq Qio QaH QfF QkY QcK QkM QfK Qeu Qak QdF QaD Qae QfA Qb3 Qas Qaa Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT Qae.
Import QGS QJm Qcb9 Qa9 Qap QUS Q2H QDI Qaq Qbo Qc7 QcbF Qck7 Qck9 QcDV QKD QVk QZM Q7D QyN Q22 QcmH Qcx0.
  Section Reads.
Context {reads:ReadPieces}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second tab:word 64) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)ev addresses Ex u/\Ydl u tx).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem authorization_key_write(s t:S):mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory t a=memory s a) ->P s ->P t.
Proof.
intros Me Fr Sub KeyArr Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab Gl Dm Bm Around(((Lay& (Sc&Ix) &Tb&Wt) &Seed) &Rows0).
pose proof(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Me Fr Sub KeyArr Tx Gl Dm Bm Around Seed)as Final.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(Yne s h1 hp H1 H)as E1;subst h1.
assert(OwnKb:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(Lo:w2n bs+80<=w2n(YE bs))by(apply Yk3;lia).
assert(Hi:w2n(YE bs)+64<=w2n tx)by lia.
assert(Ht:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k _;rewrite Gl;reflexivity).
destruct(YhjQ s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp hp(YE bs)Lay Ix Me H Ht Al(conj(N.le_refl _)Cap) (fun old fresh warm _ _ _ G a C=>Yhi0 s bs tx msg fence first hp _ owns old fresh warm RT OwnKb Lo Hi H G a C)ltac:(lia)ltac:(lia)ltac:(lia)Ord Names Dm Bm(fun a _ Ho=>Around a ltac:(lia)))as(Lt&Ixt).
split;[|exact(Yhjl s t bs tx msg fence first owns(YE bs)64 hp hp RT OwnKb Hi ltac:(lia)Rows0 H Ht(N.le_refl _)Dm Bm(fun a _ Ho=>Around a ltac:(lia)))].
split;[|exact Final].
split;[exact Lt|split;[exact(proj1 Final)|split]].
- refine(Ywj s t written second hp hp Tb H Ht Al(conj(N.le_refl _)Cap)Dm Bm _ Ord);intros a Wa Ha;apply Around;right;lia.
- intros a W;rewrite<-(Wt a W);apply Around.
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ left;lia. }
pose proof(Yv7 s written second hp Tb H).
pose proof(w2n_lt hp).
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
+destruct Inside;lia.
+subst a;right;destruct Fr as(Low&High&_);change(w2n ev+280<=2965299200)in High;change(w2n hp<=scratchStart)in Cap.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
+subst a;rewrite Yq by lia;lia.
Qed.
Local Abbreviation Track:=(loop_rollback msg owns bs tx log fence).
Definition loop_set_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall tab xs u p loc sh o t,reached body call(YlP tab)u ->YJ(YlP tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Theorem loop_key_sites lower(origin:S)body call:mapped origin ->FLOOKUP(globals origin)sk_key=Some(ValWord(YE bs)) ->reached YcL origin body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->w2n tx<=w2n written ->w2n written<=w2n second ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->w2n(YE bs)+52<=w2n bo ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->loop_set_sites lower body call ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev head written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 ev msg tab a)addresses Ex body call.
Proof.
intros M0 Key0 At Map Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &dst& ->)].
2:{ exact(SetRow dst args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Key:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(proj1 M0) (eq_refl:keeps_key sk_key YdE YcL=true) (reached_trans _ _ _ _ _ _ At Visit)));exact Key0. }
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
destruct(YcD x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjU en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(authorization_key_write en z M Rec Sub Early Tx ArrF TW Ord Pl BoTx KeyBo Mt Tab G Dom B W Seed)|].
intros(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BsKey KeyLog _ _(proj1(proj1(proj1(proj2(proj1 Seed)))))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ Before ltac:(now rewrite G)ltac:(YIg) (fun wx ax _ _ Up _=>W ax ltac:(lia))Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ylb.
- intros;apply W;lia.
Qed.
End Storage.
End Reads.
End QcxB.
Module QcxC.
  Import Q5l QY1 QOt QSR QaE Q22 QcmH Qck8 Q9N QcDy Qckk Qck4 Qck5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QcG QbKo QkY Qas QfA Qgk Qby Qae Qaa QaG QaM Qab QJ QG QQ QN QT QaH QfF ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QhA QaG QS7 QRj Qak Qw3 Q7D QZJ Qap QyN Qmv.
Import QHK QbI.
Import Qck7 QGS Qcb3 Qcb9 QbRb Qbf Ql3.
Import HostMemory.
  Section Reads.
Context {reads:ReadPieces}.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma fee_globals {F} f:@YqE f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Ql3.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold YqE in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yal x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Lemma cache_loop_fee(x head t:S)f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab start addresses(Ex:word 64->N->Prop):let call:=set_locals ls(dec_clock x)in let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second(fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 frame msg tab a)frame addresses Ex in mapped x ->YF x frame ->YH frame ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->w2n written<=w2n second ->owns fence(w2n first-w2n fence) ->YqE f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,call)=(r,t) ->live call/\Ydl call tx ->(live t/\Ydl t tx) /\ (w2n log+YP<=w2n tx ->YeV tx log call ->(untouched_reads log owns)call tx fence ->YeV tx log t/\(untouched_reads log owns)t tx fence).
Proof.
intros call live M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run((Inv&Gr& (Cold&Cache) &Fields) &Rows0).
destruct Inv as(Lay&Scan&Tabs&Watch).
assert(Old:forall a,Yjq pl bo a \/Yi4 frame msg tab a ->memory call a=memory head a).
{ intros a[L|R];apply Watch;[left;now left|now right]. }
pose proof(YiuR x head t f args body ls rt r frame written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns tab M Active Fr Pl Bo Msg Tab Order Own Fee Enter Run(conj Lay(conj Scan(conj Tabs Old))))as After.
pose proof Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(fee_globals f Fee vs body ls rt Look call t r(proj1 M)Run)as Globals.
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_&Tx&Fm&Mf&End&_).
pose proof(Yeod x t _ _ _ _ _ _(proj1 M)Fee Enter Run)as G.
assert(Top:Yn t hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Word:forall a,(forall i,List.In i[64;72;184;192] ->a<>(frame+n2w i)%w) ->memory t a=memory call a).
{ intros a Away;exact(Yh0 body call a(proj1 M)(YUW x _ _ _ _ _ frame a(proj1 M)Active Away Fee Enter) (_,_) (reached_root _ _)(QbI.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Low:forall a,w2n a+8<=w2n hp ->memory t a=memory call a).
{ intros a Fit;apply Word;intros i I Eq;apply(f_equal w2n)in Eq.
pose proof Fr as(Lo&Hi&_);change(w2n frame+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros LogTx Fee0 St.
refine(fee_links_outside_message call t bs tx log msg fence first hp hp owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)_ _ D B(fun a Fit _=>Low a Fit)LogTx _(message_words_low call t bs tx msg fence first owns hp(proj1(proj1 Gr))Ptr(fun a Fit _=>Low a Fit))ltac:(YIg)Fee0 St);now rewrite Globals. }
split;[|exact(YHz call t tx hp hp Rows0 Ptr Top(N.le_refl _)D B ltac:(lia)Low)].
split.
{ destruct After as(A0&S0&T0&K0);split;[exact A0|split;[exact S0|split;[exact T0|]]].
intros a W;destruct(auth_band_cases start bs pl bo frame msg tab a W)as[Ord|(EndA&_)].
- exact(K0 a Ord).
- rewrite<-(Watch a W);apply Low.
pose proof(proj1(proj1 Gr))as(h0&_&_&_&H0&_&_&B0&B1&B2&B3&B4&_).
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-;lia. }
split;[exact(proj1(proj2 After))|].
split.
- refine(packet_cache_message_write start call t hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top A(conj(N.le_refl _)Cap)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B _ Cold Cache).
+now rewrite Globals.
+intros;now rewrite Globals.
+intros;now apply Low.
- refine(YwO call t bs tx msg fence first addresses hp hp 48 frame owns(proj1(proj1 Gr))Own Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ _ _ Fields).
+now rewrite Globals.
+intros;now apply Low.
+apply Word;exact(Y1L frame Fr).
Qed.
End Reads.
End QcxC.
Module QcxD.
  Import Qck9 QY1 Qcjy QnT Q22 QcmH Qcx0 Qck8 Q9N QcDy QZM Qck6 QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import QN QT QaU Qbo QaV QcK Qbk.
Local Opaque evaluate Yi guestAst.
Import QyN QXd.
Import SourceSemantics Parameters.
Import QKD QbJb QbJZ QfO Qht Qmv Qaa Qad Qbk.
Import QpI SiteTracker QVk.
Import QbLJ QGS Qcb9 Qcb3 Qap.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qck5 QbK1 QcDj QcDJ QeS QkM.
  Section Reads.
Context {reads:ReadPieces}.
Local Example accepted_calls:allcalls(strlit "recover_authority")Yjr=[] /\ allcalls(strlit "validate_authorization_checks")Yjr=[].
Proof. vm_compute;split;reflexivity. Qed.
Section Accepted.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition Inv(s:S):=Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex/\ (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg) /\ Yjf s written second/\forall a,watch a ->memory s a=memory head a.
Local Abbreviation live:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex u/\Ydl u tx).
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Local Abbreviation Track:=(loop_rollback msg owns bs tx log fence).
Theorem accepted_body_run(m last:S)r:mapped start ->reached QG.entry_call start Yg9 head ->lreach Yg9 head Yjr m ->evaluate(Yjr,m)=(r,last) ->YaX r ->lower<=clock last -> (forall q f xs u b ls rt o t,YLN f=true ->f<>strlit "recover_authority" ->f<>strlit "validate_authorization_checks" ->lreach Yjr m q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->live call ->live t/\(Track call ->Track t)) ->live m ->live last/\(Track m ->Track last).
Proof.
intros M Global Path E Flow Time Writer Init.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Path))as Mbody.
pose proof(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch ev addresses Ex owned ordered rec)as Same0.
set(Joint:=fun x=>live x/\(Track m ->Track x)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Joint s ->Joint t).
{ intros s t Ms Eq D B((Ls&Rs) &J0);split.
2:{ intros First;destruct(J0 First)as(A&C&L&Fee&St).
refine(conj A(conj C(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Ls))))owned Eq D B Fee St). }
exact(conj(Same0 s t Ms Eq D B Ls)(YDt s t tx Rs(f_equal fst Eq)(f_equal snd Eq)D B)). }
assert(Step:forall q f xs u b ls rt o t,YLN f=true ->lreach Yjr m q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->Joint call ->Joint t).
{ intros q f xs u b ls rt o t W L Here.
pose proof(Ygi _ _ _ _ _ _ L Here)as Seen.
intros En Entry Eval Good Cut(Old&J0).
assert(Nr:f<>strlit "recover_authority")by(intros ->;rewrite(proj1 accepted_calls)in Seen;contradiction).
assert(Nv:f<>strlit "validate_authorization_checks")by(intros ->;rewrite(proj2 accepted_calls)in Seen;contradiction).
destruct(Writer q f xs u b ls rt o t W Nr Nv L Here En Eval Good Cut Old)as(Post&J1).
exact(conj Post(fun Start=>J1(J0 Start))). }
assert(Buffer:forall q s o t,Ybpf q=true ->lreach Yjr m q s ->evaluate(q,s)=(o,t) ->YaX o ->lower<=clock t ->Joint s ->Joint t).
{ intros q s o t Mark Lex Run Good Cut((((Layout&Tables&Pair&Words) &_& (Cold&Cache) &Fields) &Rows0) &J0);pose proof(Y8 _ _ _ _ Lex)as Visit.
pose proof(Yfjn start s q(proj1 M)(reached_trans _ _ _ _ _ _ Global(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Path)Visit))Mark)as ->.
pose proof(path_mapped _ _ _ _ Mbody Visit)as Ms.
destruct(Yfji s t o bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Ms Tables owned Run Good)as(hp&mid&fin&H&Site&Dst&Pub&End&Live&Top&Size&Cells&Names).
pose proof(Y8 _ _ _ _ Site)as PubReached;pose proof(path_mapped _ _ _ _ Ms PubReached)as Mm;pose proof(Yv7 s written second hp Pair H)as Floor.
assert(D:memaddrs mid=memaddrs s)by(rewrite(proj2 Mm),(proj2 Ms);reflexivity).
assert(I:Inv mid).
{ split;[|split;[exact Live|split]].
- refine(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s mid hp _ _ Layout(proj2 Tables)Ms H Top(YmB _ _)ltac:(lia)_ D(reached_byte_order _ _ _ _ PubReached)_).
+intros k[<-|[<-|[<-|[<-|[]]]]];apply Names;discriminate.
+intros c Fit;apply Cells;now left.
- apply(Ywj s mid written second hp _ Pair H Top(YmB _ _)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached));[intros;apply Cells;left;lia|lia].
- intros a W;rewrite<- (Words a W);apply Cells;destruct(outside a W);[left|right];lia. }
assert(Pm:Joint mid).
{ split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&St).
refine(conj A0(conj B0(conj L0 _))).
exact(fee_links_outside_message s mid bs tx log msg fence first hp _ owns(proj1(proj1 Tables))owned H Top ltac:(lia) (Names(strlit "bs")ltac:(discriminate)) (Names(strlit "ts")ltac:(discriminate))D(reached_byte_order _ _ _ _ PubReached) (fun a Bound _=>Cells a(or_introl Bound))L0(Names journal_key ltac:(discriminate)) (message_words_low s mid bs tx msg fence first owns hp(proj1(proj1 Tables))H(fun a Fit _=>Cells a(or_introl Fit)))ltac:(YIg)Fee St). }
split.
2:{ pose proof(proj1(proj1 Tables))as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Lim&_).
pose proof(Yne s h0 hp H0 H)as Eq0;subst h0.
refine(YHz s mid tx hp _ Rows0 H Top ltac:(lia)D(reached_byte_order _ _ _ _ PubReached)ltac:(lia)_).
intros a Low;apply Cells;now left. }
split;[exact I|];split;[exact Live|];split.
- refine(packet_cache_message_write start s mid hp _ bs pl rows n bo arr tx log buf msg fence first packet 48 H Top(YmB _ _)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Names(strlit "ws")ltac:(discriminate))_ D(reached_byte_order _ _ _ _ PubReached)_ Cold Cache).
+intros k[->| ->];apply Names;discriminate.
+intros a Low _;apply Cells;now left.
- refine(YwO s mid bs tx msg fence first addresses hp _ 48 ev owns(proj1(proj1 Tables))owned H Top ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)D(reached_byte_order _ _ _ _ PubReached) (Names(strlit "ts")ltac:(discriminate))_ _ Fields).
+intros a Low _;apply Cells;now left.
+unfold Yl;apply Cells;right.
destruct rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Size as(Sz&Cap);change(w2n(Yac hp(n2w 24))<=scratchStart)in Cap.
rewrite Yq by lia;change(w2n hp+23<=w2n ev+112);lia. }
assert(At:lreach Yjr m YXC mid)by(exact(Yqu _ _ _ _ _ _ Lex Site)).
assert(Fin:Joint fin).
{ refine(YEx YXC mid Joint(fun _=>false)Yiu2 Mm Same _ _ _ o fin Pm Pub Good).
- intros p Bad;discriminate Bad.
- intros p f args Write Here x body loc sh z final V P En Body Out.
pose proof(Yqu _ _ _ _ _ _ At V)as Caller.
pose proof(Y8 _ _ _ _ Caller)as VC.
pose proof(Ybz _ _ _ _ _ _ _ _ _ VC Here En)as Whole.
pose proof(YaP _ _ _ _ Whole)as Later;rewrite E,Body in Later;cbn[snd]in Later.
destruct(Yiu3 f Write)as(W&Ne).
exact(Step p f args x body loc sh z final W Caller Here En Body Out ltac:(lia) (Same x(set_locals loc(dec_clock x)) (path_mapped _ _ _ _ Mbody VC)eq_refl eq_refl eq_refl P)).
- vm_compute;reflexivity. }
exact(Same fin t(YI _ _ _ _ Pub Mm) (f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Fin). }
exact(YhiP m last r Joint lower Mbody E Flow Time Same Buffer Step(conj Init(fun J=>J))).
Qed.
End Accepted.
End Reads.
End QcxD.
Module QcxE.
  Import QaE Qcjx QckB Qcjy Qcji Qcws Qcwz Qcx1 Qio QckH Qcx2 Qck1 Qck8 QckV Q9N Qcx5 QckY Qdv Qcx6 QdF Qcka QcDo Qcx7 Qck4 Qck2 Qckc Qaw Qcx8 QcDt Qck5 Qckd Qca QkM QcDJ Q9s Qckh Qcx9 QckG Qag Qa6 Qcvc QDI QcxA.
Import Qck9 Qckj Qbz QKM QaD Qas Q22 QcmH Qcx0 QcxB QAD Qgn Qckf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi Qaq QcK Qcu QQt QRa Qaw QtS QfO Qht QcG QaR QbKo QkY QaD Qb3 Qas Qgk Qby Qae QZ Qaa Qad QaG QaM Qdg QY Qab Qaj QaU QJ QG QQ QN QT Qac QaH QfF QU Qai Qbk ProtectedGlobal Qag.
Import QAD QEs QLH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaG.
Import QZJ Qb3 Qap.
Import QKD QHK.
Import QbLt Qat SiteTracker QVk QbLI.
Import Qckl Qck7 Qckm Q22 QcmH QcxC Qcju Qcvd QQZ QXd QQs QbJ6 QyN Qcq Qmv Qbo Qab.
Import QdZ Qan QaR Qai QkY QS7.
Import Q7D Q4D Qbk.
Import QEs QYy QLH QKM QZy QhA Qek.
Import Q6w QDI.
Import Q4C QaD Qas Qaz.
Import QUS Q0q Qgk Qaw Qaa QcK QXH Qw3 Qcu Qag Qaq QGS QtS QfO Qht QJ QVV QJm Qx9 QSb Qdv QAD.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qaw Qb3 Qbk QaG Qht QQ QaH Qdg Qgk QAi Qac Qai QJ QaU Qab Qaj QQt QcG QtS QfO QkY QfF QY QaR QN QG Qae Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap Qckn QbJf Qek QfO.
Import Qcko Qckq Qckr QcDn QeS SiteTracker QKD QXd QpI.
Import Q22 QcmH QcxD.
  Section Reads.
Context {reads:ReadPieces}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition joint_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcL call ->Yx call=Yx after -> (exists depth,reached YaA after Ya4 depth/\Yx depth=Yx after/\reached Ya4 depth YcL call) ->YF call frame ->YAt after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YCT head YnM written 20 24 second ->Yzs head second upper 20 24 ->Data frame head ->YU7 call head written ->reached YcL call Yg9 head ->evaluate(Yg9,head)=(r,last) ->YaX r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last/\(loop_rollback msg owns bs tx log fence head ->loop_rollback msg owns bs tx log fence last) /\forall a,Yi4 frame msg tab a ->memory last a=memory head a.
Theorem dispatch_loop_from_writers input ctxt s0 k(after:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->Yis start pl ->w2n YG<=w2n pl ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->wrapper_packet_origin start lower YaA after msg packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->Ytl after msg bs ->YQp after msg stop ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx -> (registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA after msg) ->process_cache_exit start after bs arr tx msg fence first packet ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall p x,reached YaA after p x ->YbC x log) ->Ydl after tx ->joint_authorization_loop after frame.
Proof.
intros D E U Pa Npl Dig Sp Prefix BsBo BoArr ArrFloor KeyBo KeyArr ArrTx Origin Sub M Root Layout Recipient FreeHead Own Pack PlBs BoTx Scan Current Geo Room JournalAt Rows0.
pose proof(proj1 Layout)as Rec.
intros call tab written second upper head last te ben auths count r Global Same(depth&ToDepth&EqDepth&ToCall)Active Target Slot Nonempty H Base Order St New DataHead Fg Site Ev Good Clock Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
set(watch:=fun a=>(Yjq pl bo a \/auth_band start bs a) \/Yi4 frame msg tab a).
pose proof(path_mapped _ _ _ _ M Root)as Mafter.
pose proof(path_mapped _ _ _ _ M Global)as Mcall.
assert(Dom:memaddrs call=memaddrs after)by(rewrite(proj2 Mcall),(proj2 Mafter);reflexivity).
assert(Byte:be call=be after)by(rewrite(Qbk.reached_byte_order _ _ _ _ Global),(Qbk.reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yz2 after call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mafter(f_equal fst Same)(f_equal snd Same)Dom Byte Own Scan)as(CallScan&CallIndex).
assert(BsFloor:88<=w2n bs)by(destruct Recipient as(ptr&Low&High&_);unfold sourceBase in Low;lia).
destruct(YfpH call head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written upper owns Mcall CallScan CallIndex BsFloor H Fg(proj1 New)(proj1(proj2 New))(proj2(proj1(proj2(proj2 New)))))as(Directory&_&Lookup&IndexCover).
pose proof(YfpM written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns head upper Base(Yfh4 head written second upper Base Order St New)(proj1 New)Directory Lookup IndexCover)as InitialLayout.
pose proof(proj1(proj1 Scan))as(hp&os&fs&ws0&Ptr&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Blk&Tx&Warm&Gr&ND&Bounds).
unfold Yn in Ptr,H;rewrite(f_equal snd Same:globals call=globals after),Ptr in H;injection H as<-.
destruct FreeHead as(w& (Field&Head) &BeforeTab&MsgB&TabB);pose proof(proj1 Target)as T0;rewrite T0 in Field;injection Field as<-.
pose proof(Bounds _ _ Pack)as Bound;change(w2n hp<=scratchStart)in Max.
assert(Outside:forall a,watch a ->w2n a+8<=w2n hp \/w2n Yy<=w2n a).
{ intros a At;destruct(auth_band_cases start bs pl bo frame msg tab a At)as[Old|(EndA&_)];[|left;lia].
exact(Y60 frame msg tab hp pl bo a Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Old). }
assert(Key:FLOOKUP(globals call)sk_key=Some(ValWord(YE bs))).
{ rewrite(f_equal snd Same:globals call=globals after).
rewrite E in Origin.
destruct(wrapper_path_key input ctxt s0 k lower YaA after msg packet YaA after D Origin(reached_root _ _))as(bs0&Bs0&Key0).
rewrite Bs in Bs0;injection Bs0 as<-;exact Key0. }
assert(Link:Yl head msg 152=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact T0. }
assert(Free:Yl head tab 72=Word(n2w 0)).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept by(left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
rewrite(f_equal fst Same:memory call=memory after);exact(proj2 Target). }
assert(TabHead:Yl head frame 168=Word tab).
{ destruct Fg as(_&_&_&_&Kept).
unfold Yl;rewrite Kept.
- rewrite(f_equal fst Same:memory call=memory after);exact Slot.
- right;destruct Rec as(Lo&Hi&_);change(2952790016<=w2n frame)in Lo;change(w2n frame+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(Track:=loop_rollback msg owns bs tx log fence).
set(P0:=fun x=>cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame x/\Ydl x tx).
set(Extra:=fun(key p:word 64)(len:N)=>p=key/\len=24).
set(E0:=fun key x=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yk7 owns key)hp second watch frame owns(Extra key)x/\Ydl x tx).
set(P:=fun x=>P0 x/\(Track head ->Track x)).
set(Ext:=fun key x=>E0 key x/\(Track head ->Track x)).
assert(Carry:forall key x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ext key x ->Ext key y).
{ intros key x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first(Yk7 owns key)L0 x y(proj1(proj1(proj1(proj2 Old)))) (or_introl Own)Eq Dm Bm Fee Store0). }
split;[|exact(YDt x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yk7 owns key)hp second watch frame owns(Extra key) (or_introl Own)Order Rec x y Mx Eq Dm Bm Old). }
assert(Captured:forall sc ls1 body1 rt1 rv z b ls rt o' t',lreach Yg9 head Yng sc ->QJ.entry_call sc(strlit "recover_authority")[Yt4]body1 ls1 rt1 ->evaluate(body1,set_locals ls1(dec_clock sc))=(Some(panSem.Return rv),z) ->rv<>ValWord(n2w 0) ->let u:=set_var(strlit "rec")rv(set_locals(locals sc)z)in(exists q,lreach Yng sc q u) ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "rec")]b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o',t') ->Yah o' ->let live:=cache_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame in P sc ->exists key,rv=ValWord key/\ Ext key t' /\Ycg 20(Yk7 owns key)key).
{ intros sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz u(q&Path)En Run Fin live(Old&J0).
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lex))as Rc.
pose proof(reached_trans _ _ _ _ _ _ Rc(Y8 _ _ _ _ Path))as Ru.
assert(Cur:YF u frame).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Ru));exact Active. }
pose proof(cache_warm_capture input ctxt s0 k head sc z t' frame body1 ls1 rt1 rv b ls rt o' hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as WarmStep.
rewrite<-E in WarmStep.
destruct(WarmStep(reached_trans _ _ _ _ _ _ Global Rc)Enr Er Nz Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Sub Order Link Free TabHead Cur En Run Fin Old)as(k0&V0&Live0&RowsK&Query0&J1).
exists k0;exact(conj V0(conj(conj(conj Live0 RowsK)(fun F0=>J1(J0 F0)))Query0)). }
pose proof(path_mapped _ _ _ _ Mcall Site)as Mh.
pose proof(loop_live_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame Own Order Rec)as Same0.
assert(SameP:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq Dm Bm((Old&Ry) &J0);split.
2:{ intros First;destruct(J0 First)as(A0&B0&L0&Fee&Store0).
refine(conj A0(conj B0(conj L0 _))).
exact(same_journal bs msg tx log fence first owns L0 x y(proj1(proj1(proj1(proj2 Old))))Own Eq Dm Bm Fee Store0). }
exact(conj(Same0 x y Mx Eq Dm Bm Old)(YDt x y tx Ry(f_equal fst Eq)(f_equal snd Eq)Dm Bm)). }
assert(Init:P head).
{ split;[|exact(fun j=>j)].
split;[|exact(Yitz after call head tx hp Rows0 Same Dom Byte ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)ltac:(lia)Fg)].
split;[|exact DataHead];exact(conj InitialLayout(conj(proj1 DataHead)(conj(Yfh4 head hp second upper Base Order St New)(fun _ _=>eq_refl)))). }
assert(Drop:forall key y,Ext key y ->P y).
{ intros key y((Result&Ry) &J0);split;[|exact J0].
split;[|exact Ry].
assert(Small:Y7 y bs tx msg fence first owns).
{ exact(Yen y bs tx msg fence first(Yk7 owns key)owns(fun _ _ H0=>or_introl H0)(proj1(proj1(proj1(proj2 Result))))). }
exact(reserve_forget start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns hp second watch frame owns(Extra key)y(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(Yk7 owns key)hp second watch frame owns(Extra key)y owns Result Small)). }
assert(Sites:forall selected b entry(R:word 64->N->Prop), (forall b0 len,owns b0 len ->R b0 len) ->reached YcL call b entry ->mapped entry -> (forall field x,reached b entry(YlP field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Ycg 20 R key) ->loop_read_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)b entry).
{ intros selected b entry R Inc At Mu Keys.
assert(SubR:forall b0 len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->R b0 len)by(intros b0 len B0;apply Inc,Sub;exact B0).
refine(loop_key_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second tab owns(Extra selected)lower call b entry Mcall Key At Mu Rec SubR KeyArr ArrTx ArrFloor ltac:(lia)ltac:(lia)PlBs BoTx KeyBo BeforeTab ltac:(lia)_).
split.
2:{ intros dst args x p loc sh r0 t0 Visit0 Here0 Enter0 sub Eval0 Flow0 Time0 Live0.
destruct Here0 as(_& <-).
pose proof(reached_trans _ _ _ _ _ _ At Visit0)as Inside.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
assert(Sk:FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(proj1 Mcall) (eq_refl:keeps_key sk_key YdE YcL=true)Inside));exact Key. }
assert(Child:YF x frame).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Inside));exact Active. }
assert(Hint:match dst with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 sub bs tx msg fence first Kx/\Ycg 20 Kx key end).
2:{ split.
- exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 Hint).
- intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT _))).
exact(proj2(journal_loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns head hp second tab(Extra selected)x t0 dst p loc sh r0 SubR Rec PlBs BoTx Link Free TabHead Child M(reached_trans _ _ _ _ _ _ Global Inside)Sk Enter0 Eval0 Flow0 Live0 F0 St0 Hint)). }
destruct dst;[| |constructor|];match type of Visit0 with|reached _ _(YlP ?field)_=>destruct(Keys field x Visit0 ltac:(discriminate))as(key&Name&Query);exists key,R;exact(conj Name(conj(proj1(proj1(proj1(proj2(proj1 Live0)))))Query))end. }
intros s outcome t SiteW RunW FlowW TimeW Prior.
pose proof(loop_witness input ctxt s0 k lower head after depth s t frame outcome hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab owns(Extra selected)D)as StepW.
rewrite<-E in StepW.
destruct(StepW U Pa Origin Root Layout ToDepth EqDepth(reached_trans _ _ _ _ _ _ ToCall(reached_trans _ _ _ _ _ _ At SiteW))RunW FlowW TimeW(Inc _ _ Prefix)ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Npl Sp PlBs BsBo BoTx BeforeTab ltac:(lia)Prior)as(PostW&NextW).
split;[exact PostW|].
intros(BsK&KL&LT&F0&St0).
refine(conj BsK(conj KL(conj LT(NextW _ BsK KL LT F0 St0)))).
apply SubR;left;left;apply active_key_region. }
assert(ReadStep:forall q f xs u b ls rt o y selected,let R:=Yk7 owns selected in YLN f=true ->List.In f loop_readers ->lreach Yg9 head q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->let entry:=set_locals ls(dec_clock u)in evaluate(b,entry)=(o,y) ->Yah o ->lower<=clock y -> (f=strlit "get_code" \/exists key,Ya entry(YiuO f)key/\Ycg 20 R key) ->E0 selected entry ->E0 selected y/\(loop_rollback msg R bs tx log fence entry ->loop_rollback msg R bs tx log fence y)).
{ intros q f xs u b ls rt o y selected R Write Read Visit Here Enter entry Eval Out Time Addr Raised.
assert(Inc:forall b0 len,owns b0 len ->R b0 len)by(intros;left;assumption).
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Visit))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Local Here Enter)as At.
assert(Keys:forall field x,reached b entry(YlP field)x ->field<>transaction_code ->exists key,Ya x(strlit "addr")key/\Ycg 20 R key).
{ intros field x Vis Ne.
rewrite(Qca.entry_body _ _ _ _ _ _(proj1 Mu)Enter)in Vis.
destruct(YiuP entry x f field Write Read(proj1 Mu)Vis Ne)as(Nc&Keep).
destruct Addr as[Bad|(key&Nm&Q)];[contradiction|exists key;exact(conj(Keep key Nm)Q)]. }
refine(loop_read_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra selected)input ctxt s0 k u y q f xs b ls rt o D E Mu Read Order Outside Here Enter Eval Out Time(reached_trans _ _ _ _ _ _ Global At)Rec(Inc _ _ Own)Raised _).
exact(Sites selected b entry R Inc At Mu Keys). }
assert(Validate:forall sc q u xs b ls rt o y,lreach Yg9 head Yng sc ->P sc ->lreach Yng sc q u ->YJ q(strlit "validate_authorization_checks")xs ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,y) ->Yah o ->lower<=clock y ->exists key,Ya u(strlit "rec")key/\Ext key y/\Ycg 20(Yk7 owns key)key).
{ intros sc q u xs b ls rt o y Lex Old Path Here Enter Eval Fin Time.
pose proof(Yqu _ _ _ _ _ _ Lex Path)as Lq.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lq))as Mu.
destruct(YiuW sc u q xs b ls rt owns Ext Mu Path Here Enter Carry(fun p ls0 rt0 rv z b0 loc sh v t Enr Er Nz Path0 En Run=>Captured sc ls0 p rt0 rv z b0 loc sh(Some(panSem.Return v))t Lex Enr Er Nz(ex_intro _ YTm Path0)En Run Logic.I Old))as(key&Name&Arg&Live&Q).
exists key;split;[exact Name|split;[|exact Q]].
destruct(ReadStep q(strlit "validate_authorization_checks")xs u b ls rt o y key ltac:(vm_compute;reflexivity)ltac:(right;left;reflexivity)Lq Here Enter Eval Fin Time(or_intror(ex_intro _ key(conj Arg Q))) (proj1 Live))as(Ok&J1).
exact(conj Ok(fun F0=>loop_rollback_region msg owns(Yk7 owns key)bs tx log fence _ y(fun _ _ O=>or_introl O)J1(proj2 Live F0))). }
enough(Final:P last).
{ destruct Final as((((_&_&_&Words) &DataLast) &_) &J1);exact(conj DataLast(conj J1(fun a W=>Words a(or_intror W)))). }
refine(YiuZ head last r P lower owns Ext Mh Ev Good Clock SameP _ _ _ _ Init).
- intros sc o y Lex Run Fin Time Old.
refine(YiuV head sc y o lower P(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lex))Lex Run Fin Time SameP _ _ Old).
+intros q f xs u b ls rt out z Which Lq Path Here Enter entry Eval Flow Cut Live.
destruct Which as[->| ->].
*pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lq))as Local.
pose proof(cache_recovery_step input ctxt s0 k head u z q frame xs b ls rt out hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns tab D)as StepR.
rewrite<-E in StepR.
split.
1:exact(StepR(reached_trans _ _ _ _ _ _ Global Local)Here Enter Eval Flow Rec Prefix ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)Dig Sp PlBs BsBo BoTx BeforeTab ltac:(lia) (proj1 Live)).
intros First.
pose proof(proj1(proj1 Live))as Lx.
pose proof(recovery_rollback input ctxt s0 k u z q xs b ls rt out bs pl tx log msg fence first hp second owns D)as Ret.
rewrite<-E in Ret.
exact(Ret(reached_trans _ _ _ _ _ _ Global Local)Here Enter Eval Flow Prefix ltac:(apply Sub;left;left;apply active_key_region)Dig Sp PlBs(proj1(proj1(proj1(proj2 Lx)))) (proj1(proj2(proj2(proj1 Lx))))ltac:(intros wx Nwx;pose proof Lx as(_&_& (_&Px) &_);destruct Px as(w1&it&ow&by0&_&_&_&_&Wk1&_& (h1&_&_&_&_&Nm1&_) &_);pose proof(eq_trans(eq_sym Nm1)Nwx)as Eqw;injection Eqw as<-;exact Wk1) (proj2 Live First)).
*destruct(Validate sc q u xs b ls rt out z Lex Old Path Here Enter Eval Flow Cut)as(key&_&Result&_).
exact(Drop key z Result).
+intros ls1 body1 rt1 rv z b ls rt o' t' Enr Er Nz w Path En RunW FinW _ _.
destruct(Captured sc ls1 body1 rt1 rv z b ls rt o' t' Lex Enr Er Nz Path En RunW FinW Old)as(key&_&Res&_);exact(Drop key t' Res).
- intros sc check fn ll shape ok y key Lex Old Path En Name Nz Eval Time.
destruct(Validate sc Y9B check[Yt4;Var Local(strlit "rec")]fn ll shape(Some(panSem.Return ok))y Lex Old Path(conj eq_refl eq_refl)En Eval Logic.I Time)as(key' &Name' &Result&Q).
unfold Ya in Name,Name';rewrite Name in Name';injection Name' as<-.
exact(conj Result Q).
- intros key x y Eq Dom0 Byte0 Mx;exact(Carry key x y Mx Eq Dom0 Byte0).
- intros m key o y Lex Auth Nz Seed Q Eval Flow Cut Live.
set(R:=Yk7 owns key).
assert(Inc:forall base len,owns base len ->R base len)by(intros;left;assumption).
apply(Drop key).
enough(Bdy:E0 key y/\(loop_rollback msg R bs tx log fence m ->loop_rollback msg R bs tx log fence y))by exact(conj(proj1 Bdy)(fun F0=>loop_rollback_region msg owns R bs tx log fence m y Inc(proj2 Bdy) (proj2 Seed F0))).
refine(accepted_body_run start head lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R hp second watch frame owns(Extra key) (Inc _ _ Own)Order Rec Outside m y o M(reached_trans _ _ _ _ _ _ Global Site)Lex Eval Flow Cut _(proj1 Seed)).
intros q f xs u b ls rt out z Write Nr Nv Path Here Enter entry Run Fin Time Prior.
pose proof(Yqu _ _ _ _ _ _ Lex Path)as Lq.
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lq))as Local.
pose proof(path_mapped _ _ _ _ Mcall Local)as Mu.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ call _ _(proj1 Mcall)delegation_keeps_active Local))as G.
assert(CurEv:YF u frame)by(unfold YF;rewrite G;exact Active).
destruct(YqE f)eqn:Fee.
+destruct(cache_loop_fee u head z f xs b ls rt out frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R tab start owns(Extra key)Mu CurEv Rec ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (Inc _ _ Own)Fee Enter Run Prior)as(PostF&KeepF).
split;[exact PostF|].
intros(A0&B0&L0&F0&S0).
exact(conj A0(conj B0(conj L0(KeepF L0 F0 S0)))).
+destruct(classic(f=strlit "get_code"))as[->|Ncode].
*exact(ReadStep q _ xs u b ls rt out z key Write ltac:(do 4 right;left;reflexivity)Lq Here Enter Run Fin Time(or_introl eq_refl)Prior).
*destruct(classic(f=strlit "account_exists" \/f=strlit "get_pre_state_account"))as[Getter|Mut].
-- assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YjI _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
pose proof(YiuU head u q f xs b ls rt key Getter Mu Lq Here Enter Name)as Arg.
refine(ReadStep q f xs u b ls rt out z key Write _ Lq Here Enter Run Fin Time(or_intror(ex_intro _ key(conj Arg Q)))Prior).
destruct Getter as[->| ->];unfold loop_readers;cbn[map List.In];tauto.
-- assert(Kind:f=strlit "htab_set" \/f=strlit "set_code" \/f=strlit "increment_nonce").
{ destruct(YhiZ f Write)as[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]]]];try contradiction;subst f;try discriminate Fee;tauto. }
destruct(classic(f=strlit "htab_set"))as[->|Other].
2:{ assert(RunStep:forall(R0:word 64->N->Prop)p x y0 v, (forall a len,R a len ->R0 a len) -> (p=Yh guestFn_get_account \/p=Yh guestFn_modify_state_commit) ->reached YcL call p x ->Ya x(strlit "addr")key ->Ycg 20 R0 key ->evaluate(p,x)=(Some(panSem.Return v),y0) ->lower<=clock y0 ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R0 hp second watch frame owns(Extra key)in live x ->Ydl x tx ->(live y0/\Ydl y0 tx) /\(loop_rollback msg R bs tx log fence x ->loop_rollback msg R bs tx log fence y0)).
{ intros R0 p x nextstate rv ExtendsR Cases VisX Addr Q0 EvalX ClockX live Px Rx.
assert(Inc0:forall a len,owns a len ->R0 a len)by(intros;apply ExtendsR,Inc;assumption).
pose proof(path_mapped _ _ _ _ Mcall VisX)as Mx.
set(E0x:=fun(R1:word 64->N->Prop) (q0:S)=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R1 hp second watch frame owns(Extra key)q0/\Ydl q0 tx).
destruct Cases as[->| ->].
- enough(Z:E0x R0 nextstate/\(loop_rollback msg R0 bs tx log fence x ->loop_rollback msg R0 bs tx log fence nextstate))by exact(conj(proj1 Z)(loop_rollback_region msg R R0 bs tx log fence x nextstate ExtendsR(proj2 Z))).
unfold E0x.
refine(loop_read_body start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame head hp second watch owns(Extra key)input ctxt s0 k x nextstate _ _ D E Mx getter_plan Order Outside EvalX Logic.I ClockX(reached_trans _ _ _ _ _ _ Global VisX)Rec(Inc0 _ _ Own) (conj Px Rx) (Sites key _ _ R0 Inc0 VisX Mx _)).
intros field x0 Hit _;exists key;split;[|exact Q0].
exact(YiuM _ x x0 field key(or_intror(or_introl eq_refl)) (proj1 Mx)Addr Hit).
- destruct(loop_commit start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R0 frame owns head hp second tab(Extra key)input ctxt s0 k lower x nextstate key rv D E U Pa(reached_trans _ _ _ _ _ _ Global VisX)ClockX(JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall VisX)))Mx Addr Q0(fun a len O=>Inc0 _ _(Sub a len O))Room Rec Geo PlBs BeforeTab ltac:(lia)ltac:(lia)Link EvalX Px)as(FinalX&KeepX&TrackX).
exact(conj(conj FinalX(KeepX Rx))(loop_rollback_region msg R R0 bs tx log fence x nextstate ExtendsR TrackX)). }
destruct Kind as[Bad|[->| ->]];[contradiction| |].
{ assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yaa _ _ _ D)).
exact(authorization_code_site start head call m u z lower frame hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R owns(Extra key)tab key q xs b ls rt out M Base0 Global(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ Lex))Auth Q Path Here Enter Run Fin Time Rec(fun a len O=>Inc _ _(Sub a len O))Geo ltac:(lia)Order Sp PlBs BeforeTab ltac:(lia)Link(fun x AtX=>JournalAt _ x(reached_trans _ _ _ _ _ _ ToDepth(reached_trans _ _ _ _ _ _ ToCall AtX)))RunStep(proj1 Prior)(proj2 Prior)). }
pose proof(YhiV m u q _ xs b ls rt key(proj1 Mu)(or_intror eq_refl)Path Here Enter Auth)as Addr.
pose proof(Qca.entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id;change(b=Yh guestFn_increment_nonce)in Id;subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Local Here Enter)as AtNonce.
destruct(YcD u z(strlit "increment_nonce")xs _ ls rt out(proj1 Mu)ltac:(vm_compute;reflexivity)Enter Run Fin)as[v ->].
refine(loop_nonce start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame head hp second watch owns(Extra key)entry z v Mu Order Outside Rec(Inc _ _ Own)Run Prior _).
intros fn Cases x nextstate rv AtX Bind Px EvalX.
pose proof(YaP _ _ _ _ AtX)as ClockX;rewrite Run,EvalX in ClockX;cbn[snd]in ClockX.
pose proof(reached_trans _ _ _ _ _ _ AtNonce AtX)as VisX.
refine(RunStep R _ x nextstate rv(fun _ _ H0=>H0)_ VisX(Bind key Addr)Q EvalX ltac:(lia) (proj1 Px)(proj2 Px)).
destruct Cases as[->| ->];auto. }
assert(Below:cache_below entry hp).
{ refine(authorization_cache_bound start after call head u q ls bs arr tx msg fence first packet hp Mcall Same ltac:(unfold Yn;rewrite(f_equal snd Same:globals call=globals after);exact Ptr)Fg ltac:(lia)Local Current _).
intros a Band;apply(proj2(proj2(proj2(proj1(proj1 Prior)))));left;now right. }
assert(Name:Ya u(strlit "authority")key).
{ unfold Ya;rewrite(YjI _ _ _ _ _ valid_body_authority_kept Path);exact Auth. }
assert(Base0:base_addr start=n2w sourceBase)by(rewrite E;exact(Qaw.Yaa _ _ _ D)).
assert(Dist:hp<>second)by(intros Eq;rewrite Eq in Order;lia).
pose proof New as(Ptr0&_&_&_).
pose proof New as(_&_& (_&Hi) &_).
destruct(cache_authorization_setter start head u z ls hp second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first R q xs b rt out upper key watch frame owns M Base0(reached_trans _ _ _ _ _ _ Global Site)Wr Sf Dist Lq Here Enter Run Fin Ptr0 Hi Name ltac:(lia)Outside Rec Prior Below)as(PostT&_&KeepT).
exact(conj PostT KeepT).
Qed.
Theorem split_authorization_loop after frame:w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->joint_authorization_loop after frame ->cache_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame/\ journal_authorization_loop start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros BL KL LT Loop;split.
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&_&Cells).
exact(conj End Cells).
- intros call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New(DataH&Rest)Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I.
destruct(Loop call tab written second upper head last te ben auths count r G Same To Act T Slot Nz Hw Bw O S0 New DataH Fg Site Run Flow Cut Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as(End&J&_).
exact(conj End(proj2(proj2(proj2(J(conj BL(conj KL(conj LT Rest)))))))).
Qed.
End Tail.
End Reads.
End QcxE.
Module QcxF.
  Import Qcji Q5l Qcjq Q4C Qw2 Qio Q22 QcmH Qcws Qcwx QAD Qaq.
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
Import Qaz.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QQ QN QT QJ QaQ QaE QiN QdO QcG QGI Qac Qab Qb4Z QJX QJs Qb3.
Import panLang.
Import Q7P QFq Qby.
Import QPC QkM Qx9 QAm QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qclc QcHE QkY Q9K QG QAD.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qr5 Qaq Qio QaH QfF QkY QcK QkM Qeu Qak QdF QaD Qae QfA Qb3 Qas Qac Qaz QcG QaV QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat QaT Qae.
Import QGS QJm Qcb9 Qa9 Qap QKM QUS Q2H QDI Qaq Qbo Qc7 QAD.
  Section Reads.
Context {reads:ReadPieces}.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Definition journal_read_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->P u ->P t) /\ (forall tab xs u p loc sh o t,reached body call(YlP tab)u ->YJ(YlP tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem storage_journal_sites input ctxt s0 k lower root after body call:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->journal_read_sites lower body call ->account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &tab& ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin(reached_trans _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
destruct Seed as(Seed&Fee&St).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcD x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjU en z(YE bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YE bs)0(N.le_0_l _)BSKey KeyLog _ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ LogBefore ltac:(now rewrite G)ltac:(YIg) (fun wx ax _ _ Up _=>W ax ltac:(lia))Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply Ylb.
- intros;apply W;lia.
Qed.
End Storage.
End Reads.
End QcxF.
Module QcxG.
  Import Qcji Q5l QnT Qcjq Q4C Qw2 QhW Qio Q22 QcmH Qcws Qcwx QAD QfF Qaj.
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
Import Qaz QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qat QfS Qae QaD QaT Qa9 QY QN QT Qaf QJ QZ QaQ QaE QiN QdO QcG Qab QJX QJs Qb3 Qaa.
Import panLang.
Import Q7P QFq Qaj Qby Qaa.
Import QPC QkM Qhr Qx9 QAm Qcw Qag QbM2 Qw2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qclc QcHE QkY Q9K QdZ Qai QG QAD.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QTV QkY QcG QT QG QJ Qaf Qae Qas QaD Qb3 QAD.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qc7 Qai QdZ QhW Qh9 QY Qbo QAD.
Import panProps.
Import QkM.
Import finite_map.
Import string.
Import mlstring.
Import Qby.
Import panLang.
Import Qdx Qb4Y Q7P Qat Qa9.
Local Opaque evaluate Yi guestAst.
Import QcHE Q7P QbM2 QcHF.
Import QGS QJm Qcb1 QbA6 Qb47 Qig QbJ0 QaEz Qgk Qdg Qap QcHe Qb4Y Qaa QdZ.
  Section Reads.
Context {reads:ReadPieces}.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YE bs).
Hypothesis KeyLog:w2n(YE bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after ev ->reached YaA after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth YaN en ->reached YaN en after_block_read s -> (forall b len,base b len ->owns b len) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(after_block_read,s)=(r,t) ->YaX r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut(((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)) &Fee&St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YN _ _ C _ _ Hit)as Code.
destruct(Y6O s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybe(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read s w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
pose proof(Y9i input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YkW s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(Yie after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
assert(Check:List.forallb(Qag.entry_ok journal_key Yr6)(functions guestAst)=true/\ keeps_key journal_key Yr6 after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YE bs) (w2n w)Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow) (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore(Yao _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)ltac:(YIg)ltac:(intros wx ax Nwx Lox _ Hix;rewrite Name in Nwx;injection Nwx as<-;apply Keep;lia)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(Yeol input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yen s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(Yie after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) (Yao _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YXJ s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts)) (fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YRg t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YHk _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y7s depth s _(YN _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yq by lia;reflexivity).
split.
-- exact(eq_trans(Yf4e input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yl t msg i=Yl s msg i).
{ intros;unfold Yl;apply Keep;rewrite Yq by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Reads.
End QcxG.
Module QcxH.
  Import Q4D Qcji Qcjj Qcjk Qcjp Qcjq Qcjo Qcvh Qcvi QaE Q22 QcmH Qcws Qcwt Qcwu Qcwv Qcww Qcwx QcxF QcxG.
Import QRx QYy QKM QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q Qgk Qln QcK QXH Qv7 QCX Qcu Qak Qag Qaq QGS QfO Qht QsQ QJ Qch Qig QVV QJm Qx9 QSb QAD.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch Qb3 QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ Qab Qaj QQt QcG QfO QkY QfF QY QN QG Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV Q0G Qap Qcvf QaH.
Import Q22 QcmH Qcwy.
  Section Reads.
Context {reads:ReadPieces}.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Theorem journal_helpers input ctxt s0 k(after depth:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->wrapper_packet_origin start lower YaA after msg packet ->Covered ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->opened_child_layout after frame ->YF after frame ->mapped depth ->reached preparation after Ya4 depth ->Yx depth=Yx after ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->owns fence(w2n first-w2n fence) -> (forall en,reached Ya4 depth YaN en ->YgY en(frame+n2w 112)%w) ->YjN7 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->Qcwy.delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->Yl after frame 112=Word msg ->forall site f args x body ls rt o y,YFB f=true ->YJ site f args ->reached Ya4 depth site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At0 Eq BSKey KeyLog LogBefore Region Order(_&Plain)Auth NZ.
pose proof(reached_trans _ _ _ _ _ _(Yto after)At0)as At.
pose proof(proj1 Layout)as Rec.
assert(Ev:YF depth frame)by(unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycr depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 M);apply(Ycr depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YF call frame).
{ unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yaf _ _(proj1 active_writer_table)Ya4 depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YFB in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te&Env&Zero).
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(Yd2Q depth x frame msg te site(proj1 M)Ev Dom ltac:(unfold Yl in*;rewrite Mem;exact NZ)ltac:(unfold Yl in*;rewrite Mem;exact Env)ltac:(unfold Yl in*;rewrite Mem;exact Zero)Visit)as Bad.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(Ybz Ya4 depth site x _ args YaN ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At0 Eq Entry Cur(proj1 Data0))as(Recipient&Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(Ybz Ya4 depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore input ctxt s0 k u z leaf name xs p loc sh r Decls Begin(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Sub))Rec RegionR Init(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower YaA after p sub Decls Begin Origin(reached_trans _ _ _ _ _ _ At Sub) (path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(Ybz YaN call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry(reached_trans _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last QhA.Yt1 fn setloc out result CoverR Rec MapA(or_introl eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh QhA.Yt1 Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last fn setloc out result CoverR Rec Map0(reached_trans _ _ _ _ _ _ Root Visit0) (wrapper_path_key input ctxt s0 k lower YaA after msg packet _ a Decls Origin Visit0)Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(Yfot u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.
End Tail.
End Reads.
End QcxH.
Module QcxI.
  Import Qceg Qced QcdM Qcjx Qcjt Qh5 Qcji Qcjy QJ QfF Qcjz Q5T QSR QOt QkM QaJ Qck0 QcdH QaH Qx9 Qas Qck1 Qcks Qckm Qaz QEs QLH Qcjw QGS Qt5 QSj QVV QJm Qdv QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ Qab QfF Qgk QaH QkY QaR Qk3 QaD Qb3 Qas QhN Qae QZ Qby QfA QT QN QU QaT Qat QaJ Qm6 QcG.
Open Scope N_scope.
Import HostMemory.
Import QbKo QSE QsP QAm Qcje Qag Qav.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")YmX Ycq=true.
Proof. vm_compute;reflexivity. Qed.
Import QT.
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
Import QaD Qas QZ QU Qdv Qb3 Qmv QbB QvP QJ QhN QkY QN Qaz Qae Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZQ QkM Qag QaR.
Import alignment.
Import HostMemory.
Import QyK QsP.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qab QU QbB QvP Qb3r QkM QaD QaR Qb3 Qas Qt5 Qk3 QfA QaQ Qby Qae QJ Qaz QZ Qh5 QaH QhN Qau Qb5.
Open Scope N_scope.
Import Qcho QAm Qcb0 Qxd QSj.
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
Import QaD Qas QZ QU Qdv Qb3 Qmv QbB QvP QJ QhN QkY QN Qaz Qae Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZQ QkM Qag QaR.
Import alignment.
Import HostMemory.
Import QyK QsP.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qxd Qb5 QZ Qag QU Qb3 Qk3 QaX QaM Qg6 QqE QbB QJ Qab QaR QN Qae Qby.
Open Scope N_scope.
Import QaD QzZ Qm6 Qby Qae.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL QbB QaM QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QBz Qgk QaH QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QaX QZ QMq Qa4.
Local Opaque evaluate Yi.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Local Opaque Yi guestAst evaluate.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QbX QaM.
Local Opaque Yi guestAst evaluate.
Import QaD QaH.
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
Import SourceSemantics.
Import lemmas.
Import QZ.
Import alignment.
Import QfF Qgk Qm6.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5r QiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Import asm.
Import QU QiB.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QiB QaH.
Import QbX.
Import Qg6.
Import Qm6.
Import QBz.
Import Q5r Qby QaD Qaz QN QT QJ Qag QbB QU QaX Qae Qbm QaT QZ Qab Qbi Qat Qa0 QMq QfF Qgk Qa4 Qas QqE.
Import ffi.
Import QbB.
Import QaX Qae Qbm QaT QZ.
Import Qab Qaz Qbi Qat Qa0.
Import QKL QNI.
Import Qag Qas.
Import Qav QaH QiB QbX QaM QN QT QJ QU Qb1H QcD7.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH.
Import asm.
Import QU.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX QfF.
Import extra.
Import option.
Import list.
Import Qg6.
Import QZ Qgk Qm6.
Import QBz.
Import Q5r.
Open Scope N_scope.
Local Opaque guestAst Yi.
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
Import QkY QaD Qt5 QbB Qr5 QJ QU Qab QZ Qh5 Qas Qaz QN QT QhN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qg6 QaX QkY QJ.
Open Scope N_scope.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QT QJ QN.
Import words.
Import Qby QaD QaH Qaz.
Import QN QT QJ QaM Qag Qdc QbB QU ProtectedGlobal Qav.
Import QaX Qae Qbm QaT QZ QhI QbY Qab Qbi Qat QfS Qa0 Qa9 Qau QbX QMq QfF Qgk Qm6 QxH Qa4 Qap.
Import Qee.
Import option.
Import QbM QaQ Qb3 Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QnL QgM QzZ QBz Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP Qek.
Import QNI QKL QaD Qas QZ QQf QMq Qav Qau Qat Qaz Qby QN QT QJ Qag QU QaX Qae QaT Qab Qa0 QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbX QU QaX.
Import Qaz QNI QYN Qb1F QaD QZ Qm6 QaH Qgk QJ Qab QfF QN Qae Qby.
Import Base.
Import Qas QZ Qm6 QaM Qgk QfF Qat Qaz QU Qby QiB QcYc QcYd QaD QT QaH QJ Qab QN Qae.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO Qb5 QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH QaD Q8h Qas Qdv Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Q0O QnZ Qb3 QaJ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qek Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import Qaz.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import Q4J.
Import Qj5 Qgr Qot.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import QgM.
Import ProtectedGlobal Qa4.
Import QaM Qlc QCF Quj Qag QAR Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qav QG2 QHj QaH QT QU Qap QN QZ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ Qee QR7.
Import Qae QaR Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD QaX QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import QaJ Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import QbB Qow QOD Qha QhA Qkb QzZ QnL QfF QUk QgM QbX Qr7 Qhl Qa9 Qa0 Qau Qef.
Import QcZW Qbsv.
Import Qbsg Qbh0 Q9a QbjE Qb5 QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X Qaz QhV QaT Qk2 Qdx QpI QSu QnT Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import Qa4 RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QT QN QZ Qgk QaH QJ Qa3 QaP Qab QU QaD.
Import Qap FrameIterationWork.
Import QeG Qag Qcs Qjc QcG QaR Qby Qae Q2V QRp QcK.
Import Q8q.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QnL QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QqE QMj QfS Qaz QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo Qg6 QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP Qek.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qwr Qbm QD2 QbB QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QaD Qb3 QaR QEH Qau Qbi.
Import QiN QTA QaT Qa0 QjJ QRY QnT QSu QcK Qdx Qby.
Import Qa4 QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD QaJ Qav.
Import Qef.
Import Q7l Qae QbRy Qag QU.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb QaMp QAJ QCJ Qcs QzL QbLt QcZX Qbu Qup Qap Qvj.
Import QZ Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv QN Qgs QkV.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qgs Qaz QT.
Import QU Qas QN QaH QJ.
Import FrameIterationWork.
Import Qa3 Qiq QmW Qkh QZ Qab QfW Qfp Ql5 Qae QfY Qa2 QoP QmB Qbp QaP Qjv QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QZ Qgr Qsm QaM Qgs QoX Qae QmN QcIP QS7 QkV Qh5.
Import Q5d Q6K QtW QUh QcoA QcoB QrQ QcoD QcoE.
Import QaD Qas QU Qdv FrameIterationWork Qa3 QaP QaH Qqt QhK Qn6 QqK Qi4 QcG QaR QN Qaz.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne Qh4 Qb3 QfI QcU5 QpB Qcs QJ QrG Qoo Qlp Qol.
Import BBCopy.
Import Qab QoF QqC Qn8 QgZ Qbp QT QaJ QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6.
Import panSem.
Import Qyp QfI QcG Q7Y QWZ QaH.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB QbY QT Qag QU QJc QqO QuY QcII QJ Qab QXX QN Qaz QcIL QcIP Q6K Q1J QKn Qc3y QkV QZ Qh5 Q5d QUh QDm.
Import panSem.
Import Qcpk Qcpl.
Import panSem.
Import panSem.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc QbB ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO Qb5 QiF Qnj Qha QgV Qkb QiP Qek.
Import Qaz.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QbY QdO Qab QhN QaQ QT Qag QU QJ QN QED Qat Qau Qa0 Qbm Qbi QiN QZ Qas Qae QaT Qav QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH QfA QKn Qcpr QXq QPz QcqK Qsj.
Import panSem.
Import Qq2 Q7r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q5P.
Import Q9C Qhv QSB QbY.
Local Opaque evaluate.
Import QTi Q5d QkV QyK Qh5.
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
Import QcIQ QJ QN QaT QkV Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qby QaD QaH Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QbB QU ProtectedGlobal Qav.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import Qbm QaT.
Import lemmas.
Import QZ QhI QbY Qab Qbi Qat QfS Qa0 Qa9 Qau.
Import alignment.
Import QbX QMq QfF Qgk Qm6 QxH Qa4 Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qb3 Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QnL QgM QzZ QBz Qww.
Import QUk QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP Qek.
Import QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import QaD Qas QZ QQf QMq Qav Qau Qat Qaz Qby QN QT QJ Qag QU QaX Qae QaT Qab Qa0 QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import Qaz.
Import QbX QN QT QJ Qag QU QaX Qae QaT Qab Qa0 QNI QYN Qb1F.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 YpR YhO=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)Yf3=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb5 QlT Qxd Qacp.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QAD Q4D QcvR QcIQ QkV.
Open Scope N_scope.
Import QT8 QcmH QfO Qht Q9N.
  Section Open.
Context {reads:ReadPieces}.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws key msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64).
Definition ordinary_owns:=Yai(Yiqz(YOr(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/read_piece b len)(YE bs)arr)key)packet stop.
Definition ordinary_live(s:S):= (Y7 s bs tx msg fence first ordinary_owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)) /\ Yow s bs pl rows n bo arr tx log buf msg fence first/\process_cache_exit start s bs arr tx msg fence first packet.
Definition ordinary_scan(s:S):=registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first ordinary_owns/\ YbA s msg.
Definition ordinary_open_state(p:S)child:=YjMl start bo arr pl bs msg tx log buf floor packet stop/\wrapper_packet_origin start lower YaA p msg packet/\ (forall q z,reached YaA p q z ->YbC z log) /\ (opened_child_layout p child/\Yl p child 112=Word msg/\YdH p child msg/\Ya p(strlit "msg")msg/\Ya p(strlit "child")child) /\ ordinary_live p/\transfer_fields p msg tx fence child ordinary_owns/\ordinary_scan p/\ (Ytl p msg bs/\YQp p msg stop) /\ Ydl p tx/\YqH p tx fence/\YeV tx log p.
End Open.
Section Opened.
Context {reads:ReadPieces}.
Definition reads_clear(bs tx msg:word 64)(p:S):=forall hp old fresh warm,Yn p hp ->List.Forall2(YaU p bs)(block_rows++[YaL])old ->List.Forall2(YaU p tx)tx_rows fresh ->List.Forall2(YaU p msg)message_access_rows warm ->forall r,List.In r((old++fresh)++warm) ->Ybl p hp r ->forall b len c k,read_piece b len ->YV r c k ->YU b len c k.
Theorem ordinary_open_reads start lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p:S)child:QT8.ordinary_open_state start lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->reads_clear bs tx msg p -> (forall b len,read_piece b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tx) ->ordinary_open_state start lower bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child.
Proof.
intros(Orders&Origin&Names&Child& ((Tables&Packet) &Caches) &Fields& (Scan&Sep) &Rest)Clear Bounds.
set(old:=QT8.ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop).
assert(Sub:forall b len,old b len ->owns b len).
{ intros b len[[[I|I]|I]|I];[left;left;left;left;exact I|left;left;right;exact I|left;right;exact I|right;exact I]. }
assert(Split:forall b len,owns b len ->old b len \/read_piece b len).
{ intros b len[[[[I|R]|I]|I]|I];[left;left;left;left;exact I|right;exact R|left;left;left;right;exact I|left;left;right;exact I|left;right;exact I]. }
assert(New:Y7 p bs tx msg fence first owns).
{ destruct Tables as(hp&os&fs&ws0&H&A&Hi&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa& (Items&Pairs) &ND&Lim).
exists hp,os,fs,ws0;refine(conj H(conj A(conj Hi(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tr(conj Wa(conj(conj _ Pairs)(conj ND _))))))))))))))).
- intros r I;destruct(Items r I)as(Ready&Away);split;[exact Ready|].
intros b len c k Own Seg;destruct(Split b len Own)as[Old|Rd];[exact(Away b len c k Old Seg)|exact(Clear hp os fs ws0 H Bl Tr Wa r I Ready b len c k Rd Seg)].
- intros b len Own;destruct(Split b len Own)as[Old|Rd];[exact(Lim b len Old)|destruct(Bounds b len Rd)as(L&Sz&E);lia]. }
assert(Mono:forall size q,Ycg size old q ->Ycg size owns q).
{ intros size q(Fit&W);split;[exact Fit|intros a Q;destruct(W a Q)as(b&len&O&C);exists b,len;exact(conj(Sub b len O)C)]. }
destruct Fields as(Rows&Link& (src&Sr&Qs) & (dst&Ds&Qd)).
exact(conj Orders(conj Origin(conj Names(conj Child(conj(conj(conj New Packet)Caches)(conj(conj Rows(conj Link(conj(ex_intro _ src(conj Sr(Mono _ _ Qs)))(ex_intro _ dst(conj Ds(Mono _ _ Qd)))))) (conj(conj(conj New(proj2 Scan))Sep)Rest))))))).
Qed.
End Opened.
End QcxI.
Module QcxJ.
  Import Qcju Qcjw QyN Qmv Qab QhN Qai QkY QS7 QcbK Qbk QYy QZy QhA QcbE QcbF QaD Qas Qaz QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH QGS QtS QJ Qig QVV Qw2 QJm Qx9 Qcb8.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qa4 Qaw Qb3 Qbk QaG Qah QQ QaH Qdg Qgk QAi Qac Qai Qij QJ QaU Qab Qaj QQt QcG QtS QkY QbL QfF QY QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap QhN Qai QkY QS7.
Import Q4D Qbk.
Import QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH QGS QtS QJ Qig QVV Qw2 QJm Qx9 QSb.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qa4 Qaw Qb3 Qbk QaG Qah QQ QaH Qdg Qgk QAi Qac Qai Qij QJ QaU Qab Qaj QQt QcG QtS QkY QbL QfF QY QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qap QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH QGS QtS QJ Qig QVV Qw2 QJm Qx9 QSb.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qa4 Qaw Qb3 Qbk QaG Qah QQ QaH Qdg Qgk QAi Qac Qai Qij QJ QaU Qab Qaj QQt QcG QtS QkY QbL QfF QY QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qap Qcve Qcvd Q4D QT8 Qckm Qdg.
Open Scope N_scope.
Import Qcvf QcmH QcxI Qay Qao.
  Section Reads.
Context {reads:ReadPieces}.
Theorem ordinary_preparation input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->evaluate(preparation,p)=(None,s) ->cut<=clock s ->ordinary_live start bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop s/\ transfer_fields s msg tx fence child(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop) /\YF s child.
Proof.
intros D start U P Root(Orders&Origin&Names& (Layout&Link&Handles&Msg&_) &Live&Fields&Scan0& (Recipient&Target) &Rows&Storage&Fee)Run Time.
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;left;exact I).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[left;left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YE bs)(Yds(YE bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(Ylb _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child BsKey KeyLog ltac:(lia)Joint)as(Loop&_).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(YjN9 start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p s child D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as Sites.
destruct(Yaz YA preparation p)as(work&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dp&_&Bp&_).
assert(Keep:forall q:S,Yx s=Yx q ->memaddrs q=memaddrs p ->be q=be p ->mapped q ->YF q child ->Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start q ->transfer_fields q msg tx fence child owns ->ordinary_live start bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop s/\transfer_fields s msg tx fence child owns/\YF s child).
{ intros q Eq Dq Bq Mq Aq Lq Fq.
split;[exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns q s Pack Room Mq Eq ltac:(now rewrite Dp)ltac:(now rewrite Bp)Lq)|split].
- exact(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns q s child Lq Eq ltac:(now rewrite Dp)ltac:(now rewrite Bp)Fq).
- unfold YF;rewrite(f_equal snd Eq:globals s=globals q);exact Aq. }
destruct(YDx p s work(proj1 Ma)Run W)as[(Same&_)|(depth&finish&v&j&_&Entry&Body&_&Same&_&_&To)].
- exact(Keep p Same eq_refl eq_refl Ma Active Live Fields).
- pose proof(reached_trans _ _ _ _ _ _(Yto p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbH _ _ _ _ Depth)as Dom;pose proof(Qbk.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached Ya4 depth YaN en ->YgY en(child+n2w 112)%w).
{ intros en Hit.
destruct(Ycd _ _ _ U P)as(Up&Pp).
refine(YvO start p depth en cut child _ M(Qaw.Yaa _ _ _ D)Up Pp(reached_trans _ _ _ _ _ _ Root(Yto p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YjN8 start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth finish child false v D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry Body ltac:(lia) (child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live) (fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)Region(Yz2 p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0)Order Sites)as(Gf&Ff).
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
refine(Keep finish Same ltac:(now rewrite Df)ltac:(now rewrite Bf) (YI _ _ _ _ Body Md)_ Gf(Ff eq_refl)).
unfold YF;rewrite(YbU _ _(@Yoh _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Entry:globals depth=globals p);exact Active.
Qed.
End Reads.
End QcxJ.
Module QcxK.
  Import Qcju Qcjw QyN Qmv Qab QhN QaR Qai QkY QS7 QcbK Qbk QYy QZy QhA QcbE QcbF QaD Qas Qaz QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH QGS QtS QfO Qht QJ Qch Qig QVV Qw2 QJm Qx9 Qcb8.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch Qaw Qb3 Qbk QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ QaU Qab Qaj QQt QcG QtS QfO QkY QbL QfF QY QaR QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap QhN QaR Qai QkY QS7.
Import Q4D Qbk.
Import QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH QGS QtS QfO Qht QJ Qch Qig QVV Qw2 QJm Qx9 QSb.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch Qaw Qb3 Qbk QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ QaU Qab Qaj QQt QcG QtS QfO QkY QbL QfF QY QaR QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qap QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH QGS QtS QfO Qht QJ Qch Qig QVV Qw2 QJm Qx9 QSb.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qch Qaw Qb3 Qbk QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr QJ QaU Qab Qaj QQt QcG QtS QfO QkY QbL QfF QY QaR QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Import Q0T Q2w Q0G Qap Qcve Qcvd Q4D QT8 Qckm Qdg Q22 QcmH QcxE.
Open Scope N_scope.
Import QT8 Qcvf Qcvj Qcve Qcjx Qcji Qcjy Q4D Qcvd Qay Qao QSR Q5T QOt Q22 QcmH Qcws Qcwz QcxE QcxH QcxI QcxJ.
  Section Reads.
Context {reads:ReadPieces}.
  Theorem ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->reads_kept log(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)tx p ->evaluate(preparation,p)=(None,s) ->cut<=clock s ->YeV tx log s/\(untouched_reads log(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop))s tx fence.
Proof.
intros D start U P Root(Orders&Origin&Names& (Layout&Link&Handles&Msg&_) &Live&Fields&Scan0& (Recipient&Target) &Rows&Storage0&Fee)Words Run Time.
pose proof(conj Storage0 Words)as Storage.
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)in*.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I;left;left;left;left;exact I).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I|I];[left;left;left;now left|now right]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
assert(Big:owns(YE bs)(Yds(YE bs)arr))by(left;left;right;split;reflexivity).
assert(Area:owns(n2w 88)(w2n bs+80-88))by(apply Sub;exact(Ylb _ _ _ _ _ _ _ _ _ _ _)).
pose proof(dispatch_loop_from_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child D eq_refl U P Nib Digit SpPl Area ltac:(lia)ltac:(lia)FloorBound KeyBo KeyArr ArrTx Origin Cover M Root Layout Recipient Target Region Pack PlBs ltac:(lia)Scan0(proj2(proj2 Live))Geo Room Names Rows)as Joint.
destruct(split_authorization_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child BsKey KeyLog ltac:(lia)Joint)as(Loop&JLoop).
pose proof(dispatch_from_cache_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack PlBs ltac:(lia)Loop)as Dispatch.
pose proof(YjN9 start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p s child D eq_refl U P Nib SpPl PlBs KeyBo ltac:(lia)KeyArr ArrBuf BufTx FloorBound Origin Root Layout Sub Big Pack Ma Rec Link Handles Recipient Target Limit Run Time Region(conj Scan0(conj(proj2 Live)Fields))Dispatch)as Sites.
pose proof(delegation_from_journal_loop start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child M Root Rec Recipient Target Handles Region Pack ltac:(lia)JLoop)as Delegation.
assert(Keep:forall q:S,YeV tx log q/\(untouched_reads log owns)q tx fence ->Y7 q bs tx msg fence first owns ->Yx s=Yx q ->memaddrs s=memaddrs q ->be s=be q ->YeV tx log s/\(untouched_reads log owns)s tx fence).
{ intros q(Fq&Uq)Tq Eq Dq Bq.
exact(same_journal bs msg tx log fence first owns ltac:(lia)q s Tq Region Eq Dq Bq Fq Uq). }
destruct(Yaz YA preparation p)as(work&W).
destruct(evaluate_invariants _ _ _ _ Run)as(Dp&_&Bp&_).
destruct(YDx p s work(proj1 Ma)Run W)as[(Same&_)|(depth&finish&v&j&_&Entry&Body&_&Same&_&_&To)].
- exact(Keep p(conj Fee Storage) (proj1(proj1 Live))Same Dp Bp).
- pose proof(reached_trans _ _ _ _ _ _(Yto p)To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbH _ _ _ _ Depth)as Dom;pose proof(Qbk.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached Ya4 depth YaN en ->YgY en(child+n2w 112)%w).
{ intros en Hit.
destruct(Ycd _ _ _ U P)as(Up&Pp).
refine(YvO start p depth en cut child _ M(Qaw.Yaa _ _ _ D)Up Pp(reached_trans _ _ _ _ _ _ Root(Yto p))_ Layout To Entry Hit _).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(same_journal bs msg tx log fence first owns ltac:(lia)p depth(proj1(proj1 Live))Region Entry Dom Byte Fee Storage)as(FeeD&StorageD).
assert(LiveD:Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start depth)by exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth Pack Room Ma Entry Dom Byte Live).
pose proof(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p depth child Live Entry Dom Byte Fields)as FieldsD.
assert(ScanD:registered_scan_tables depth bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA depth msg)by exact(Yz2 p depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Entry)(f_equal snd Entry)Dom Byte Region Scan0).
assert(ActiveD:YF depth child)by(unfold YF;rewrite(f_equal snd Entry:globals depth=globals p);exact Active).
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Md);apply(Ycr depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(End:depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns finish).
{ refine(depth_journal_calls start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child owns ltac:(lia)depth finish _ Md ActiveD Rec Cells(conj(conj ScanD(conj(proj2 LiveD)FieldsD))(conj FeeD StorageD))Region Body I ltac:(lia)_).
refine(journal_helpers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p depth child D eq_refl Root Origin Cover KeyArr ArrTx U P ltac:(lia)FloorBound ArrBuf BufTx Layout Active Md To Entry BsKey KeyLog ltac:(lia)Region Order Sites Delegation Link). }
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
destruct End as(DataF&JF).
exact(Keep finish JF(proj1(proj1(proj1 DataF)))Same ltac:(congruence)ltac:(congruence)).
Qed.
End Reads.
End QcxK.
Module QcxL.
Import QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas.
Import QUS Q0q Qgk QcK QXH QGS QfO Qht QJ QVV QJm Qx9 QSb Qdv.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qht QaH Qgk QAi QJ Qab QQt QcG QfO QkY QfF QN Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qau Qap.
Import alignment.
Import QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaE Qx9 QSR Q5T QY1 Q5l Qxd Qcvg Qcvk Qclf Qclz Q22.
Import Qcwo Qe9 QeB QeH Qmu QcC QcF QfO Qht Qat QlO QaJ Qbi QdO Qa9 Qkk QH0 Qbm Qa0.
    Definition frozen_piece(s:S)dir parts records zones index(b:word 64)len:=exists hp,Yn s hp/\(YeW s hp dir parts records zones b len \/YV index b len).
Theorem scan_reads_fixed bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns(p:S):YbW bs tx log bo arr floor ->registered_scan_tables p bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns ->YbA p msg ->YAP p dir(w2n tx) ->exists parts records zones index,Yr9 p dir(w2n tx)parts records zones index/\ (forall hp old fresh warm,Yn p hp ->List.Forall2(YaU p bs)(block_rows++[YaL])old ->List.Forall2(YaU p tx)tx_rows fresh ->List.Forall2(YaU p msg)message_access_rows warm ->forall r,List.In r((old++fresh)++warm) ->Ybl p hp r ->forall b len c k,frozen_piece p dir parts records zones index b len ->YV r c k ->YU b len c k) /\ forall b len,frozen_piece p dir parts records zones index b len -> (88<=w2n b/\24<=len/\w2n b+len<=w2n tx) /\w2n log+YP<=w2n b.
Proof.
intros(_&LogBo&BoArr&ArrTx&Lo) (Runtime&Packet)IndexMsg(top&more&others&zs&Alt&Pieces&Idx).
destruct Packet as(hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Pack&Warm) &IX).
assert(top=hp)by(pose proof(proj1 Alt)as A;unfold Yn in A,H;rewrite H in A;now injection A);subst top.
pose proof(YhaF p hp dir parts records zones more others zs Dir Alt)as Meet.
set(rs:=fun v=>records v/\others v)in*.
assert(Origin:forall b len,YeW p hp dir parts rs zones b len ->YeW p hp dir more others zs b len).
{ intros b len P.
apply(YxF p p hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] &L)|(ad&k& [_ A] &V&L)]];[now left|right;left;auto|right;right;exists ad,k;auto]. }
assert(FloorR:YxE dir rs zones floor).
{ destruct Floor as(L&R&Z);split;[exact L|split];[intros ad[A _];exact(R ad A)|intros ad k b len[A _];exact(Z ad k b len A)]. }
assert(ReadIx:Ybl p hp index)by exact(YaQ _ _ _ Ready).
exists parts,rs,zones,index.
split.
{ exists hp;split;[exact Meet|split;[split|split;[exact Name|exact Ready]]].
- intros b len P;exact(Pieces b len(Origin b len P)).
- intros r A R b len P;exact(Idx r A R b len P). }
split.
- intros h os fs wrs Ptr Os Fs Wrs r In R b len c k(h1&Ptr1&Piece)Seg.
unfold Yn in Ptr,Ptr1,H;rewrite H in Ptr,Ptr1;injection Ptr as<-;injection Ptr1 as<-.
assert(SameRow:forall x base specs xs ys,List.Forall2(YaU p base)specs xs ->List.Forall2(YaU p base)specs ys ->List.In x xs ->exists y,List.In y ys/\Yo y=Yo x).
{ intros x base specs xs ys F;revert ys;induction F as[|sp a sps az Row F IH];intros ys G I;[destruct I|].
inversion G as[|sp' b0 sps' bz RowB G'];subst;destruct I as[<-|I].
- exists b0;split;[now left|].
unfold YaU in Row,RowB.
destruct Row as((_&Row) &_),RowB as((_&RowB) &_);rewrite Row in RowB;now injection RowB.
- destruct(IH _ G' I)as(y&Iy&Ey);exists y;split;[now right|exact Ey]. }
assert(Cat:account_list_catalog p hp parts rs zones)by exact(proj2(proj2(proj2(proj2(proj2 Meet))))).
assert(TablePiece:YvK parts records zones r ->YeW p hp dir parts rs zones b len ->YU b len c k).
{ intros Cs P;destruct(Cs c k Seg)as(Cov&Recs&Zs).
exact(YDN p hp dir parts rs zones c k Cat Cov(fun ad A=>Recs ad(proj1 A))(fun ad j q m A=>Zs ad j q m(proj1 A))b len P). }
apply List.in_app_or in In as[In|In].
+assert(Member:List.In r(old++fresh)).
{ assert(Find:exists y,List.In y(old++fresh) /\Yo y=Yo r).
{ apply List.in_app_or in In as[In|In].
- destruct(SameRow r _ _ _ _ Os Bl In)as(y&Iy&Ey);exists y;split;[apply List.in_or_app;now left|exact Ey].
- destruct(SameRow r _ _ _ _ Fs Tr In)as(y&Iy&Ey);exists y;split;[apply List.in_or_app;now right|exact Ey]. }
destruct Find as(y&Iy&Ey).
pose proof(proj1(proj1 Group y Iy))as Ry.
rewrite(Yba p hp hp r y R Ry(eq_sym Ey));exact Iy. }
destruct Piece as[P|P];[exact(TablePiece(Sep r Member)P)|].
enough(Z:YU c k b len)by(unfold YU in*;tauto).
refine(Apart c k b len _ P);right;right;exists r;split;[exact Member|exact Seg].
+destruct Piece as[P|P].
*apply TablePiece;[|exact P].
destruct Warm as(_&warm&Wr&All).
destruct(SameRow r _ _ _ _ Wrs Wr In)as(y&Iy&Ey).
destruct(All y Iy)as(Ry&Sy).
rewrite(Yba p hp hp r y R Ry(eq_sym Ey));exact Sy.
*exact(proj2(IndexMsg hp index H Name Ready b len P)wrs r c k Wrs In R Seg).
- intros b len(h1&Ptr1&Piece).
unfold Yn in Ptr1,H;rewrite H in Ptr1;injection Ptr1 as<-.
destruct Piece as[P|P].
+pose proof(Yon p hp dir parts rs zones Meet b len P).
pose proof(Pieces b len(Origin b len P)).
pose proof(Ywb p hp dir parts rs zones floor(proj2(proj2(proj2(proj2(proj2 Meet)))))FloorR b len P).
lia.
+assert(Wide:24<=len).
{ destruct ReadIx as(_&_&Wd& (Min&_&_&_&End&pos&next&live&slots&Lay&_)).
pose proof Lay as((TR&NR&OR) &KF&KN&_);clear -P Wd Min.
unfold YV,YIi,Yr5 in P;destruct P as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Yde,Qat.table_stride in*;nia. }
pose proof(Idx index Name Ready b len P).
pose proof(Ymk p hp index b len ReadIx P).
lia.
Qed.
End QcxL.
Module QcxM.
Import QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas.
Import QUS Q0q Qgk QcK QXH QGS QfO Qht QJ QVV QJm Qx9 QSb Qdv.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qht QaH Qgk QAi QJ Qab QQt QcG QfO QkY QfF QN Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qau Qap.
Import alignment.
Import QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaE Qx9 QSR Q5T QY1 Q5l Qxd Qcvg Qcvk Qclf Qclz Q22.
Import Qcwo Qe9 QeB QeH Qmu QcC QcF QfO Qht Qat QlO QaJ Qbi QdO Qa9 Qkk QH0 Qbm Qa0.
    Import QcxL Qla QlT.
  Theorem YjNR(area:word 64->N->Prop)bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns(p:S):YbW bs tx log bo arr floor ->registered_scan_tables p bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns ->YbA p msg ->Ydp p dir(Yc0 area tx) ->exists parts records zones index,Yr9 p dir(w2n tx)parts records zones index/\ (forall hp old fresh warm,Yn p hp ->List.Forall2(YaU p bs)(block_rows++[YaL])old ->List.Forall2(YaU p tx)tx_rows fresh ->List.Forall2(YaU p msg)message_access_rows warm ->forall r,List.In r((old++fresh)++warm) ->Ybl p hp r ->forall b len c k,frozen_piece p dir parts records zones index b len ->YV r c k ->YU b len c k) /\ forall b len,frozen_piece p dir parts records zones index b len -> (88<=w2n b/\24<=len/\w2n b+len<=w2n tx) /\w2n log+YP<=w2n b/\area b len.
Proof.
intros(_&LogBo&BoArr&ArrTx&Lo) (Runtime&Packet)IndexMsg(top&more&others&zs&Alt&Pieces&Idx&_).
destruct Packet as(hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&Group&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Pack&Warm) &IX).
assert(top=hp)by(pose proof(proj1 Alt)as A;unfold Yn in A,H;rewrite H in A;now injection A);subst top.
pose proof(YhaF p hp dir parts records zones more others zs Dir Alt)as Meet.
set(rs:=fun v=>records v/\others v)in*.
assert(Origin:forall b len,YeW p hp dir parts rs zones b len ->YeW p hp dir more others zs b len).
{ intros b len P.
apply(YxF p p hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] &L)|(ad&k& [_ A] &V&L)]];[now left|right;left;auto|right;right;exists ad,k;auto]. }
assert(FloorR:YxE dir rs zones floor).
{ destruct Floor as(L&R&Z);split;[exact L|split];[intros ad[A _];exact(R ad A)|intros ad k b len[A _];exact(Z ad k b len A)]. }
assert(ReadIx:Ybl p hp index)by exact(YaQ _ _ _ Ready).
exists parts,rs,zones,index.
split.
{ exists hp;split;[exact Meet|split;[split|split;[exact Name|exact Ready]]].
- intros b len P;exact(proj1(Pieces b len(Origin b len P))).
- intros r A R b len P;exact(proj1(Idx r A R b len P)). }
split.
- intros h os fs wrs Ptr Os Fs Wrs r In R b len c k(h1&Ptr1&Piece)Seg.
unfold Yn in Ptr,Ptr1,H;rewrite H in Ptr,Ptr1;injection Ptr as<-;injection Ptr1 as<-.
assert(SameRow:forall x base specs xs ys,List.Forall2(YaU p base)specs xs ->List.Forall2(YaU p base)specs ys ->List.In x xs ->exists y,List.In y ys/\Yo y=Yo x).
{ intros x base specs xs ys F;revert ys;induction F as[|sp a sps az Row F IH];intros ys G I;[destruct I|].
inversion G as[|sp' b0 sps' bz RowB G'];subst;destruct I as[<-|I].
- exists b0;split;[now left|].
unfold YaU in Row,RowB.
destruct Row as((_&Row) &_),RowB as((_&RowB) &_);rewrite Row in RowB;now injection RowB.
- destruct(IH _ G' I)as(y&Iy&Ey);exists y;split;[now right|exact Ey]. }
assert(Cat:account_list_catalog p hp parts rs zones)by exact(proj2(proj2(proj2(proj2(proj2 Meet))))).
assert(TablePiece:YvK parts records zones r ->YeW p hp dir parts rs zones b len ->YU b len c k).
{ intros Cs P;destruct(Cs c k Seg)as(Cov&Recs&Zs).
exact(YDN p hp dir parts rs zones c k Cat Cov(fun ad A=>Recs ad(proj1 A))(fun ad j q m A=>Zs ad j q m(proj1 A))b len P). }
apply List.in_app_or in In as[In|In].
+assert(Member:List.In r(old++fresh)).
{ assert(Find:exists y,List.In y(old++fresh) /\Yo y=Yo r).
{ apply List.in_app_or in In as[In|In].
- destruct(SameRow r _ _ _ _ Os Bl In)as(y&Iy&Ey);exists y;split;[apply List.in_or_app;now left|exact Ey].
- destruct(SameRow r _ _ _ _ Fs Tr In)as(y&Iy&Ey);exists y;split;[apply List.in_or_app;now right|exact Ey]. }
destruct Find as(y&Iy&Ey).
pose proof(proj1(proj1 Group y Iy))as Ry.
rewrite(Yba p hp hp r y R Ry(eq_sym Ey));exact Iy. }
destruct Piece as[P|P];[exact(TablePiece(Sep r Member)P)|].
enough(Z:YU c k b len)by(unfold YU in*;tauto).
refine(Apart c k b len _ P);right;right;exists r;split;[exact Member|exact Seg].
+destruct Piece as[P|P].
*apply TablePiece;[|exact P].
destruct Warm as(_&warm&Wr&All).
destruct(SameRow r _ _ _ _ Wrs Wr In)as(y&Iy&Ey).
destruct(All y Iy)as(Ry&Sy).
rewrite(Yba p hp hp r y R Ry(eq_sym Ey));exact Sy.
*exact(proj2(IndexMsg hp index H Name Ready b len P)wrs r c k Wrs In R Seg).
- intros b len(h1&Ptr1&Piece).
unfold Yn in Ptr1,H;rewrite H in Ptr1;injection Ptr1 as<-.
destruct Piece as[P|P].
+pose proof(Yon p hp dir parts rs zones Meet b len P).
destruct(Pieces b len(Origin b len P))as(LimP&ArP).
pose proof(Ywb p hp dir parts rs zones floor(proj2(proj2(proj2(proj2(proj2 Meet)))))FloorR b len P).
repeat split;try lia;exact ArP.
+assert(Wide:24<=len).
{ destruct ReadIx as(_&_&Wd& (Min&_&_&_&End&pos&next&live&slots&Lay&_)).
pose proof Lay as((TR&NR&OR) &KF&KN&_);clear -P Wd Min.
unfold YV,YIi,Yr5 in P;destruct P as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold Yde,Qat.table_stride in*;nia. }
destruct(Idx index Name Ready b len P)as(LimP&ArP).
pose proof(Ymk p hp index b len ReadIx P).
repeat split;try lia;exact ArP.
Qed.
End QcxM.
Module QcxN.
  Import QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q Qgk QbL QcK QXH Qag Qaq QGS QJ QVV Qw2 QJm Qx9 QSb QAD.
Import Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qa4 QU QxH Qb3 QaG Qah QQ QaH Qgk QAi Qac Qai QMz QWK Qd8 QJ QaU Qab Qaj QQt QcG QkY QbL QfF QY QN QG Qae Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV QdI Q0G Qap.
Import alignment.
Import Qib QT8 Qcvf QU6 Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbP.
Import QaE Qx9 QOt QSR Q5T QY1 Q5l QxH Qio QbnU Qxd Qcvg Qcvk Qclf Qclz Q22 QcmH QcxK QcmI.
Import Qaf Qj9 Qf5 QXv QdF QcxI QcxJ.
  Section Reads.
Context {reads:ReadPieces}.
  Theorem dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k p child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let Reg:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in reached QG.entry_call start prologue p ->YF p child ->YH child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->forall site x args b ls rt r y,reached prologue p site x ->YJ site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(r,y) ->Yah r ->lower<=clock y ->Reg(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence(set_locals ls(dec_clock x)) ->fee_rows msg owns tx log fence y.
Proof.
intros D start Reg Root Ev Fr Sub BsKey KeyLog Below site x args b ls rt r y At Here Enter Run Flow Time Init(Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yia)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
set(en:=set_locals ls(dec_clock x))in*.
pose proof Init as((Tables&Registered) &Cold&Cache).
pose proof Cache as(wd&item&_&_&_&_&_&_& (Front&_) &_& (_&_&_&_&_&W&_) &_).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
assert(Le:w2n wd<=w2n bs).
{ destruct Cache as(w&q&_&_&_&_&_&_&_& (_&_&_&tab&_&_&_&_&Value&Span&_) & (_&_&_&_&_&Name& (_&Eq) &_&Room&_) &_).
rewrite W in Name;injection Name as<-.
unfold Yl in Eq;rewrite Value in Eq;injection Eq as ->;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
destruct(Y1W x y(strlit "run_precompile")args Yia ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(top&End&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Mem:forall a,w2n wd<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory en a).
{ intros a Above Bel;exact(Ygy4 input ctxt s0 k p en child wd hp a r y D Root Visit A Fr Front W Ptr Lim Above Bel Run Flow). }
assert(All:forall key,List.In key Yr3 ->FLOOKUP(globals y)key=FLOOKUP(globals en)key).
{ intros key I0;pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check;apply andb_true_iff in Check as[Pair B0];apply andb_true_iff in Pair as[Cl Em];exact(Yao _ _ Cl(Yia,en)C B0 _ _ Run). }
exact(fee_links_scratch en y bs tx log msg fence first hp top owns(YE bs) (w2n wd)Le BsKey KeyLog(Sub _ _(or_introl(active_key_region _ _ _ _ _ _ _ _ _))) (Sub _ _(Ylb _ _ _ _ _ _ _ _ _ _ _))Tables Ptr End(proj1 Span) (All(strlit "bs")ltac:(cbn;tauto)) (All(strlit "ts")ltac:(cbn;tauto))Dom Byte(fun a Low High _=>Mem a Low High)Below(All journal_key(or_introl eq_refl))ltac:(YIg)ltac:(intros wx ax Nwx Lox _ Hix;rewrite W in Nwx;injection Nwx as<-;apply Mem;lia)Fee St).
Qed.
Local Lemma count_kept_at_start:forallb(fun k=>call_global_check k(preserves_key k 5)(Yh guestFn_frame_exception))(strlit "journal_n"::strlit "ws"::Ysi)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_launched_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s z x y head:state 64 HostMemory.HostMemory)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->reached QG.entry_call start YaA p ->ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->reads_kept log(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)tx p ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s ->(exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->cut<=clock y ->ordinary_live start bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop head/\ fee_rows msg(ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop)tx log fence head.
Proof.
intros D start U P Seeds Rp Open KeptP Prep PX Store Same Snap Txs StartRun Head Cut.
set(owns:=ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop).
set(Live:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
pose proof(evaluate_clock _ _ _ _ StartRun)as Tx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Ts:cut<=clock s)by lia.
destruct(ordinary_preparation input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp Open Prep Ts)as(LiveS&Fields&Active).
pose proof(ordinary_preparation_journal input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s child D U P Rp Open KeptP Prep Ts)as FeeS.
destruct Open as(Orders&Origin&Names&_).
destruct Orders as(Digit&Nib&SpPl&PlBs&KeyBo&KeyArr&ArrBuf&BufTx&Geo&BsKey&KeyLog&Room&Span&Limit).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;split;reflexivity).
pose proof(proj1(proj1 LiveS))as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YjNA input ctxt s0 k cut p s z x child hp D U P Rp Prep ltac:(lia)PX Store Same Snap Active Ptr Align High)as(Gl&HF&Slot&rec&Cur&Fr&Low&Gap).
assert(Sub:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len I0;left;left;left;left;exact I0).
assert(Cover:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len)by(intros b len[I0|I0];[exact(Sub _ _ I0)|right;exact I0]).
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
assert(Below:w2n log+YP<=w2n tx)by(destruct Geo as(_& ? & ? & ? &_);lia).
set(Rows:=fee_rows msg owns tx log fence).
assert(FrameRows:forall u v:state 64 HostMemory.HostMemory,Yj v=Yj u ->Live u ->Rows u ->Rows v).
{ intros u v E Lu Fu.
exact(fee_rows_same u v bs tx log msg fence first owns Below(proj1(proj1 Lu))Region(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Fu). }
assert(GrowRows:forall u v h top,Live u ->table_heap_frame u v h top ->FLOOKUP(globals v)(strlit "journal_n")=FLOOKUP(globals u)(strlit "journal_n") ->FLOOKUP(globals v)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->Rows u ->Rows v).
{ intros u v h top Lu F J Wk Fu.
exact(fee_rows_growth u v bs tx log msg fence first owns h top(proj1(proj1 Lu))Region F Below J Wk Fu). }
assert(RX:reached QG.entry_call start Ycj x)by exact(reached_trans _ _ _ _ _ _ Rp PX).
pose proof(path_mapped _ _ _ _ M RX)as Mx.
pose proof(YI _ _ _ _ Prep(path_mapped _ _ _ _ M Rp))as Ms.
assert(LiveX:Live x).
{ destruct LiveS as(Reg&Cold&Cache).
destruct(packet_cache_open start s x hp hp bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite Gl)Cold Cache)as(CL&PL).
split;[|exact(conj CL PL)].
refine(YhJ s x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Reg Owned Room HF _ _);now rewrite Gl. }
assert(FeeX:Rows x)by(apply(GrowRows s x hp hp LiveS HF);[now rewrite Gl|now rewrite Gl|exact FeeS]).
destruct(Yj28 x y(proj1 Mx)StartRun)as(en&mid&rv&Edge&In&InitRun&Back).
assert(AtStart:reached Ycj x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_left_run _ _ _)]|exact Edge]. }
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x en In LiveX)as Initial.
pose proof(FrameRows x en In LiveX FeeX)as FeeEn.
enough(Live mid/\Rows mid)as(Lm&Fm).
{ split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns mid head(eq_trans Head Back)Lm)|].
exact(FrameRows mid head(eq_trans Head Back)Lm Fm). }
pose proof(reached_trans _ _ _ _ _ _ RX AtStart)as RootEn.
pose proof(path_mapped _ _ _ _ M RootEn)as Me.
assert(Time:cut<=clock mid).
{ pose proof(YaP _ _ _ _(reached_child _ _ _ _ _ _(reached_root start_call x)Edge))as A.
rewrite StartRun,InitRun in A;cbn[snd]in A;lia. }
pose proof(f_equal(@globals 64 _)In:globals en=globals x)as Gen.
assert(ActiveX:YF x child)by(unfold YF;now rewrite Gl).
assert(EvEn:YF en child)by(unfold YF;now rewrite Gen).
assert(Name:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gen.
pose proof(Ye8 input ctxt s0 k QG.entry_call _ en(strlit "evm_empty")D RootEn ltac:(cbn;auto))as Empty.
destruct(classic(YkC en child))as[Silent|ActiveStart].
- pose proof(proj1(proj1 Initial))as(hp1&os1&fs1&ws1&Ptr1&Align1&High1&_).
destruct(YeE4 en mid child rec rv hp1(strlit "journal_n"::strlit "ws"::Ysi)count_kept_at_start ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr1 Align1 High1 InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp1 hp1 bs pl rows n bo arr tx log buf msg fence first packet Framed(K _(or_intror(or_introl eq_refl))) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
split;[|exact(GrowRows en mid hp1 hp1 Initial Framed(K _(or_introl eq_refl)) (K _(or_intror(or_introl eq_refl)))FeeEn)].
split;[|exact(conj Cm Pm)].
refine(YhJ en mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1 hp1 Me(proj1 Initial)Owned Room Framed _ _);apply K;cbn;tauto.
- destruct(Ycd _ _ _ U P)as(Up&Pp).
set(Step:=fun u:state 64 HostMemory.HostMemory=>Live u/\Rows u).
refine(Yivq Step _ _ en mid child rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
{ intros u v E(Lu&Fu);split;[exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u v E Lu)|exact(FrameRows u v E Lu Fu)]. }
{ intros u v Mu Dom Byte Keys Words(Lu&Fu).
split;[exact(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room u v Mu Dom Byte(fun q I0=>Keys q(or_intror I0))Words Lu)|].
pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows u v h h Lu _(Keys _(or_introl eq_refl))ltac:(apply Keys;cbn;tauto)Fu).
constructor;[exact Ph|unfold Yn;rewrite Keys by(cbn;tauto);exact Ph|exact Ah|split;[lia|exact Hh]|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a B0;apply Words;lia]. }
intros u z0 r Site SameU Body Finished.
pose proof(YaP _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en u SameU Initial)as LiveU.
assert(ActiveU:YF u child).
{ unfold YF;rewrite(f_equal(@globals 64 _)SameU:globals u=globals en);exact EvEn. }
assert(SlotU:Yl u child 112=Yl s child 112).
{ exact(eq_trans(f_equal(fun q=>Yl q child 112)(eq_trans SameU In))Slot). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s x u hp child LiveS HF(eq_trans SameU In)SlotU Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u child cut(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
pose proof(reached_trans _ _ _ _ _ _ PX(reached_trans _ _ _ _ _ _ AtStart Site))as FromP.
assert(O:wrapper_packet_origin start cut prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier FromP))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u cut D eq_refl U P(reached_trans _ _ _ _ _ _ RootEn Site)O(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP R))Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
assert(Emit:forall rn,YWO(fun q=>Live q/\Rows(with_count rn q))u cut(strlit "emit_transfer_log")).
{ intro rn.
assert(Evx:FLOOKUP(globals x)(strlit "ev")=Some(ValWord child))by exact ActiveX.
refine(Yiht input ctxt s0 k cut x u r z0 child rec _ D U P Seeds ltac:(lia)RX Evx Cur(reached_trans _ _ _ _ _ _ RootEn Site) (eq_trans SameU In)Body Finished ltac:(lia)_ _).
- intros y0(((Group&_) &_) &_).
destruct Group as(hp2&os2&fs2&ws2&Ptr2&Align2&High2&_);exists hp2;auto.
- intros x0 y0 hp2 top Mx0 Framed Keys(Lx&Fx);pose proof Lx as(Registered&ColdX&CacheX).
split.
+split.
*refine(YhJ x0 y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 top Mx0 Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
*exact(packet_cache_open start x0 y0 hp2 top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
+exact(counted_growth rn x0 y0 bs tx log msg fence first owns hp2 top(proj1 Registered)Region Framed Below Fx). }
refine(Yiha Step u z0 r cut _(path_mapped _ _ _ _ Me Site) (conj LiveU(FrameRows en u SameU Initial FeeEn))Body Finished ltac:(lia) (conj _(conj _ _))).
+intros x0 y0 Mx0(Gl0&Dom&Byte&Words) (Lu&Fu).
split.
*refine(live_child_older start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x0 y0 Mx0 Dom Byte _ Words Lu).
intros;now rewrite Gl0.
*pose proof(proj1(proj1 Lu))as(h&_&_&_&Ph&Ah&Hh&_).
change(w2n h<=scratchStart)in Hh.
refine(GrowRows x0 y0 h h Lu _ ltac:(now rewrite Gl0)ltac:(now rewrite Gl0)Fu).
constructor;[exact Ph|unfold Yn;now rewrite Gl0|exact Ah|split;[lia|exact Hh]|now rewrite Gl0|now rewrite Gl0|exact Dom|exact Byte|intros a B0;apply Words;lia].
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Move site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_move_ether)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(YcD x0 y0(strlit "move_ether")args _ ls rt v C ltac:(vm_compute;reflexivity)Enter Run0 Flow)as(value& ->).
destruct(Reads site x0 args ls rt value y0 At0 Here Enter Visit Run0 Time0 Lx)as(Cr&sender&recipient&Sn&Rc&QS&QR).
assert(O0:wrapper_packet_origin start cut(Yh guestFn_move_ether) (set_locals ls(dec_clock x0))msg packet).
{ destruct O as(o&ls0&ret0&V&E&Ex0&C0&N&Hp&Earlier).
exists o,ls0,ret0;exact(conj V(conj E(conj Ex0(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))). }
exact(proj2(proj2(move_journal input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns _ y0 value sender recipient D U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)O0(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ RootEn Site)Visit)Room Cover BsKey KeyLog Sn Rc QS QR(fun q R=>Names _ q(reached_trans _ _ _ _ _ _ FromP(reached_trans _ _ _ _ _ _ Visit R)))Geo Cr(proj1 Lx)Run0 Time0 ltac:(intros wx Nwx;pose proof(proj2(proj2 Lx))as Px;destruct Px as(w1&it&ow&by0&_&_&_&_&Wk1&_& (h1&_&_&_&_&Nm1&_) &_);pose proof(eq_trans(eq_sym Nm1)Nwx)as Eqw;injection Eqw as<-;exact Wk1)Fx))).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
split;[exact(Dispatch site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0 Lx)|].
exact(dispatch_journal bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u child cut D(reached_trans _ _ _ _ _ _ RootEn Site)ActiveU Fr Sub BsKey KeyLog Below site x0 args b ls rt v y0 At0 Here Enter Run0 Flow Time0 Lx Fx).
+intros site x0 args b ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(Lx&Fx).
pose proof(proj2(proj1 Fx))as(_&rn&Count&_).
pose proof(proj1(proj2(proj2(proj2(proj2 Fx)))))as WorldX.
pose proof(path_mapped _ _ _ _ Me Site)as Mu.
pose proof(YN _ _(proj1 Mu)_ _ At0)as C.
assert(B0:b=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body x0 _ _ _ _ _ C Enter);reflexivity).
subst b.
destruct(Emit rn site x0 args _ ls rt v y0 At0 Here Enter Visit Run0 Flow Time0(conj Lx(eq_rect_r Rows Fx(with_count_same rn _ Count WorldX))))as(Ly&Fy).
split;[exact Ly|].
assert(End:FLOOKUP(globals y0)journal_key=Some(ValWord rn)).
{ pose proof(proj1(forallb_forall _ _)storage_global_check journal_key(or_introl eq_refl))as Check;apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[Cl Em].
rewrite(Yao _ _ Cl(Yh guestFn_emit_transfer_log,set_locals ls(dec_clock x0))C Em _ _ Run0);exact Count. }
assert(WorldY:FLOOKUP(globals y0)(strlit "ws")=Some(ValWord read_world)).
{ rewrite(world_run(Yh guestFn_emit_transfer_log)(set_locals ls(dec_clock x0))y0 _ C ltac:(vm_compute;reflexivity)Run0);exact WorldX. }
rewrite(with_count_same rn y0 End WorldY)in Fy;exact Fy.
Qed.
End Reads.
End QcxN.
Module QcxO.
Import QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas.
Import QUS Q0q Qgk Qaa QcK QXH Qaq QGS QJ QVV QJm Qx9 QSb.
Import Qck QcJ QY7 Qb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbk Qah QQ QaH Qgk QAi Qac Qai QJ Qab Qaj QQt QcG QkY QfF QaR QN QG Qae Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qau Qap.
Import alignment.
Import Qib QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad.
Import Qx9 QOt QSR Q5T QY1 Q5l Qxd Qcvg Qcvk Qclf Qclz Q22 QcxK QcmI.
Import QcxJ Qdc Qce Qqp Qcwo QcxL QcxM QcxI QcmH QcxN QmO QmH Qla QlT Qe9 QlO QcD QcF Qat Qa9 QcC Qbi QaD Qa0 Qbm QaR Qaa QbH Qav Qfd Qe3 QaS QdD QaJ.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
  Theorem YjNS p(s t:S)low r:code s=Yi ->check_marks[]p=true ->Yg8 p=true ->excludes_site Ynb Yno p=true ->YaJ low(globals s) ->evaluate(p,s)=(r,t) ->Yb2c r ->YaJ low(globals t).
Proof.
intros C Marks Pure No Init E Go.
assert(NoInit:forall q y args,reached p s q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbeE p s low 0).
{ apply(YbeH p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbeA p s lower(YlB low)C(Y33 p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(Ybe7 p s 0(YlB low)C(Y33 p s low C NoInit 0 Saved) (p,s)(reached_root _ _)Pure _ t E Go(N.le_0_l _)Init).
Qed.
Example launch_floor_checks:forall p,List.In p[preparation;Yrm;start_call] ->check_marks[]p=true/\Yg8 p=true/\excludes_site Ynb Yno p=true.
Proof. intros p[<-|[<-|[<-|[]]]];vm_compute;auto. Qed.
Lemma YjNT p(s t:S)hp:List.In p[preparation;Yrm;start_call] ->code s=Yi ->YaJ hp(globals s) ->evaluate(p,s)=(None,t) ->YaJ hp(globals t).
Proof. intros I C A E;destruct(launch_floor_checks p I)as(X&Y&Z);exact(YjNS p s t hp None C X Y Z A E Logic.I). Qed.
  Lemma YjNU(s:S)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->forall hp old fresh warm,Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->forall r,List.In r((old++fresh)++warm) ->Ybl s hp r ->forall b len c k,owns b len ->YV r c k ->YU b len c k.
Proof.
intros(h&os&fs&ws&H&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa& (Items&_) &_)hp old fresh warm Ptr Os Fs Ws r In R b len c k Own Seg.
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as<-.
assert(SameRow:forall x base specs xs ys,List.Forall2(YaU s base)specs xs ->List.Forall2(YaU s base)specs ys ->List.In x xs ->exists y,List.In y ys/\Yo y=Yo x).
{ intros x base specs xs ys F;revert ys;induction F as[|sp a sps az Row F IH];intros ys G I;[destruct I|].
inversion G as[|sp' b0 sps' bz RowB G'];subst;destruct I as[<-|I].
- exists b0;split;[now left|].
unfold YaU in Row,RowB.
destruct Row as((_&Row) &_),RowB as((_&RowB) &_);rewrite Row in RowB;now injection RowB.
- destruct(IH _ G' I)as(y&Iy&Ey);exists y;split;[now right|exact Ey]. }
assert(Find:exists y,List.In y((os++fs)++ws) /\Yo y=Yo r).
{ apply List.in_app_or in In as[In|In];[apply List.in_app_or in In as[In|In]|].
- destruct(SameRow r _ _ _ _ Os Bl In)as(y&Iy&Ey);exists y;split;[apply List.in_or_app;left;apply List.in_or_app;now left|exact Ey].
- destruct(SameRow r _ _ _ _ Fs Tr In)as(y&Iy&Ey);exists y;split;[apply List.in_or_app;left;apply List.in_or_app;now right|exact Ey].
- destruct(SameRow r _ _ _ _ Ws Wa In)as(y&Iy&Ey);exists y;split;[apply List.in_or_app;now right|exact Ey]. }
destruct Find as(y&Iy&Ey).
destruct(Items y Iy)as(Ry&Away).
rewrite(Yba s h h r y R Ry(eq_sym Ey))in Seg;exact(Away b len c k Own Seg).
Qed.
  Definition YjNV(w:word 64)item(b:word 64)len:=(b=w/\len=40) \/(b=Yo item/\len=88).
Lemma YjNW(s t:S)w item:Yay s w item ->FLOOKUP(globals t)(strlit "ws")=Some(ValWord w) -> (forall b len,YjNV w item b len ->forall a,YD b len a ->memory t a=memory s a) ->forall v q,Yay t v q ->v=w/\q=item.
Proof.
intros(h&Ph&_&Hi&_&Ws& (_&Slot) &_&Low&R)Key Keep v q(k&_&_&_&_&K& (_&Q) &_&_&Rq).
pose proof(eq_trans(eq_sym Key)K)as E;injection E as<-;split;[reflexivity|].
assert(Th:w2n(Yo item)+88<=w2n h).
{ destruct R as(Base&_&Str&Cont);exact(proj2(proj2(Yh1 s h _ _ _ _ Cont Base Str(Yo item)88(or_introl(conj eq_refl eq_refl))))). }
assert(Cell:forall b len i,YjNV w item b len ->i+8<=len ->w2n b+i+8<dimword 64 ->Yl t b i=Yl s b i).
{ intros b len i C Fit Big;unfold Yl;apply(Keep b len C);unfold YD;rewrite Yq by lia;lia. }
change(w2n Yy)with scratchStart in Hi.
pose proof(w2n_lt h)as Hb.
rewrite(Cell w 40 32(or_introl(conj eq_refl eq_refl))ltac:(lia)ltac:(lia)),Slot in Q;injection Q as Addr.
rewrite<-(YrX t k q(YaQ t k q Rq)),<-(YrX s h item(YaQ s h item R)).
unfold YEc,YQU;rewrite<-Addr.
now rewrite !(Cell(Yo item)88 _(or_intror(conj eq_refl eq_refl)))by lia.
Qed.
Theorem YjNX input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s z x y head:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbI start cut ->reached QG.entry_call start YaA p ->QT8.ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->evaluate(preparation,p)=(None,s) ->reached YaA p Ycj x ->evaluate(Yrm,z)=(None,x) ->Yx z=Yx s -> (exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yj head=Yj y ->cut<=clock y ->Ydp p dir(Yc0(YhD p)tx) ->YAP head dir(w2n tx) /\YMW head dir.
Proof.
intros D start U P Seeds Rp Open Prep PX Store Same Snap Txs StartRun Head Cut Area.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof Open as(Places&_&_&_& ((Tables&_) &Cache&_) &_& (Scan&Sep) &_).
destruct Places as(_&_&_&_&_&_&_&_&Geo&_).
destruct Cache as(w&item&_&Placed&LiveP&_&OwnC).
destruct(YjNR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p Geo Scan Sep Area)as(parts&records&zones&ix&Frozen&Clear&Bounds).
pose proof OwnC as(hp&_&_&_&Php&_&HpHi&BsTx&_).
pose proof LiveP as(h1&Ph1&_&_&WLow&Wn&_&_&Gap1&ItemR).
destruct Placed as(lo&hi&_&tab&bound&kinds&live&childs&CellT&EndT&_).
assert(TabE:tab=Yo item).
{ destruct LiveP as(_&_&_&_&_&_& (_&Sl) &_);unfold Yl in Sl;rewrite Sl in CellT;now injection CellT as<-. }
subst tab.
set(low:=YjNV w item).
set(W:=Build_ReadPieces(fun b len=>frozen_piece p dir parts records zones ix b len \/low b len)(fun a v=>v=memory p a)w bs).
assert(LowB:forall b len,low b len ->88<=w2n b/\24<=len/\w2n w<=w2n b/\w2n b+len<=w2n bs).
{ intros b len[(-> & ->)|(-> & ->)];unfold sourceBase in WLow;lia. }
assert(ClearW:@reads_clear W bs tx msg p).
{ intros h os fs wrs Ptr Os Fs Wrs r In R b len c0 k0[Pc|Pc]Seg.
- exact(Clear h os fs wrs Ptr Os Fs Wrs r In R b len c0 k0 Pc Seg).
- refine(YjNU p bs tx msg fence first _ OwnC h os fs wrs Ptr Os Fs Wrs r In R b len c0 k0 _ Seg).
right;destruct Pc as[Pc|(-> & ->)];[left;exact Pc|right;left;auto]. }
assert(BoundsW:forall b len,@read_piece W b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tx).
{ intros b len[Pc|Pc];[exact(proj1(Bounds b len Pc))|destruct(LowB b len Pc);lia]. }
pose proof(@ordinary_open_reads W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p child Open ClearW BoundsW)as OpenW.
assert(BsN:FLOOKUP(globals p)(strlit "bs")=Some(ValWord bs)).
{ destruct OwnC as(? & ? & ? & ? &_&_&_&_&_&_&_&_&Nb&_);exact Nb. }
assert(Kept:@reads_kept W log(@QcxI.ordinary_owns W bo arr pl rows n bs key tx log buf fence first packet stop)tx p).
{ split;[|split;[intros b len a _ _;reflexivity|split;[exact Wn|exact BsN]]].
intros b len Pc;split;[left;left;left;right;exact Pc|split;[|exact(proj2(proj2(BoundsW b len Pc)))]].
destruct Pc as[Pc|Pc];[left;exact(proj1(proj2(Bounds b len Pc)))|right;destruct(LowB b len Pc)as(_&_&L1&L2);exact(conj L1 L2)]. }
pose proof(@ordinary_launched_journal W input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x y head child)as L.
specialize(L D U P Seeds Rp OpenW Kept Prep PX Store Same Snap Txs StartRun Head Cut).
destruct L as(((TablesH&_) &_) & (_&_& (_&Values&WsH&_))).
cbn[read_piece YSb read_world W]in Values,WsH.
assert(Keep:forall b len,frozen_piece p dir parts records zones ix b len \/low b len ->forall a,YD b len a ->memory head a=memory p a)by(intros b len Pc a In;exact(Values b len a Pc In)).
pose proof(YI _ _ _ _ Prep Mp)as Ms.
pose proof(path_mapped _ _ _ _ Mp PX)as Mx.
pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Cz:code z=Yi)by(destruct(evaluate_invariants _ _ _ _ Store)as(_&_&_&_&_&_&Kc&_);rewrite<-Kc;exact(proj1 Mx)).
pose proof(f_equal(@globals _ _)Head:globals head=globals y)as Gh.
assert(Names:forall g,List.In g YjNI ->FLOOKUP(globals head)g=FLOOKUP(globals p)g).
{ intros g I;rewrite Gh.
rewrite(YjNL start_call x y g None I ltac:(cbn;tauto) (proj1 Mx)StartRun).
rewrite(YjNL Yrm z x g None I ltac:(cbn;tauto)Cz Store),Gz.
exact(YjNL preparation p s g None I ltac:(cbn;tauto) (proj1 Mp)Prep). }
destruct TablesH as(top&_&_&_&Ptop&_).
assert(Grow:w2n hp<=w2n top).
{ assert(A0:YaJ(w2n hp)(globals p))by(exists hp;split;[exact Php|change(w2n hp<=w2n Yy)in HpHi;lia]).
pose proof(YjNT preparation p s _ ltac:(cbn;tauto) (proj1 Mp)A0 Prep)as A1;rewrite<-Gz in A1.
pose proof(YjNT Yrm z x _ ltac:(cbn;tauto)Cz A1 Store)as A2.
destruct(YjNT start_call x y _ ltac:(cbn;tauto) (proj1 Mx)A2 StartRun)as(q&Pq&Lq&_).
rewrite<-Gh in Pq;pose proof(eq_trans(eq_sym Ptop)Pq)as Eq0;injection Eq0 as<-;exact Lq. }
pose proof(YbH _ _ _ _ PX)as Dp.
pose proof(reached_byte_order _ _ _ _ PX)as Bp.
destruct(evaluate_invariants _ _ _ _ StartRun)as(Dy&_&By&_).
pose proof(f_equal(@memaddrs _ _)Head:memaddrs head=memaddrs y)as Dh.
pose proof(f_equal(@be _ _)Head:be head=be y)as Bh.
assert(AtHead:Yr9 head dir(w2n tx)parts records zones ix).
{ refine(YPL p head dir _ _ _ _ _ hp top Frozen Mp Php Ptop Grow _ _(Names(strlit "bal_accounts")ltac:(cbn;tauto)) (Names(Yag false)ltac:(cbn;tauto))_).
- congruence.
- congruence.
- intros b len Pc a In;exact(Keep b len(or_introl(ex_intro _ hp(conj Php Pc)))a In). }
split;[exact(YhaI _ _ _ _ _ _ _ AtHead)|].
destruct AtHead as(t0&New&_&Name&Ready).
exists t0,parts,records,zones,ix;split;[exact New|split;[exact Name|split;[exact Ready|]]].
intros v q LiveH b len Pc c n0 Seg.
destruct(YjNW p head w item LiveP WsH(fun b0 l0 I=>Keep b0 l0(or_intror I))v q LiveH)as(-> & ->).
destruct Frozen as(h&Old&_).
assert(Pp:frozen_piece p dir parts records zones ix b len).
{ exists h;split;[exact(proj1 Old)|destruct Pc as[J|I];[left|now right]].
refine(YxF p head h t0 dir parts parts records zones Old _ b len J).
intros b0 l0 J0 a In;exact(Keep b0 l0(or_introl(ex_intro _ h(conj(proj1 Old)(or_introl J0))))a In). }
exact(proj2(proj2(Bounds b len Pp))w item LiveP c n0 Seg).
Qed.
End QcxO.
Module QcxP.
  Import Qc3z.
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
Import QT Qag QU Qan QaI QQ Qac QJ QY QN Qak Qh5.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QG Qai Qag QJ Qaf QT QN Qah Qaw QQ QaH QY Qab Qak Qac QaI QU Qan Qaz Qbz QaB Qgr QmN Qb8 QbY Qd5 Qa6 Qcd QdK Qe8 Qh5 QqO QXX QUX QoN QIu QT6 QkP Qqw QTd QcH4 Qct4 QxA QJc QuY QGz QcIC Q2h QcID Q9n QH7 QcII QMn QcD6 QbYN QcCt Qa5 QcIP QkV QnJ.
Open Scope N_scope.
Local Opaque guestAst Yi.
  Definition YjNY(start:state 64 HostMemory.HostMemory)lower:=forall sc msg,reached QG.entry_call start YcT sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YbF sc msg.
Theorem YjNZ input ctxt s0 k lower(eligible:word 64->Prop): (forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhrI eligible start(lower+1) ->YjNY start(lower+1).
Proof.
intros Eligible D start U P Res sc message Site Time Name.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yhql input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(Yeiu input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(Yeix input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9u input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhnw input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(YewP input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:YgP b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YPv b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh8Z start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YYp start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yas _ _ _ _ ToB)as Tbb.
destruct(YYO input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yaf _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")YdE YpB=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yaf _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key YdE YpB=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(YjF,b)=(None,bret) ->lower+1<=clock bret -> (YgP b bo arr pl rows n bs ws b/\YkX b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->YgP b bo arr pl rows n bs ws bret/\YkX bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaM b YjF b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y6I input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(reached_trans _ _ _ _ _ _ Rb CallAt)(YN _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YN _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YlK b Yja h ->evaluate(Ygk,h)=(None,hret) ->lower+1<=clock hret -> (YgP b bo arr pl rows n bs ws h/\YkX h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->YgP b bo arr pl rows n bs ws hret/\YkX hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yja h Ygk h).
{ change(reached(Seq Ygk Yhd)h Ygk h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y6I input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low Rs(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YN _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->lower+1<=clock init ->YgP b bo arr pl rows n bs ws init/\YkX init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(Yhr1 input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yewe b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Yewb start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP b bo arr pl rows n bs ws init/\YkX init bs bo)by(intros init R;pose proof(JointAt init R(Yewb start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhqm start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YeT start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yae x ->lower+1<=clock x ->YgP b bo arr pl rows n bs ws x/\YkX x bs bo).
{ intros x Rx Tx.
exact(Yewd start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->YgP b bo arr pl rows n bs ws u ->YgP b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yewl start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yae pre ->lower+1+1<=clock pre ->YlW bo arr pl rows n bs(fun c=>c=ws)pre ->YkX pre bs bo)by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhqq input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
destruct(Qct4.guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc&JB&Lk).
exact(Lk message Name).
Qed.
Theorem YR0 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yhq start(lower+1) ->YjNY start(lower+1).
Proof.
intros D start U P Res.
refine(YjNZ input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws) (fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhS9 input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgPg Yk2 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhgv input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhgc Yk2 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End QcxP.
Module QcxQ.
  Import Qby QaH QcZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc QbB QU ProtectedGlobal.
Import Parameters.
Import QG QQ QY Qbw QbN QaX Qa5.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QZ QhI QeT QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QMq Qd7 QfF Qgk QxH Qa4 Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qas Qt5.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import Qca QcK.
Import QiB Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QgM QC3 QzZ QBz Qww.
Import QUk QaNl QHu QgV.
Import ffi.
Import QlD QBI Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import Qas QZ QMq Qbw Qat Qby QN QT QJ QU QG QQ QY QbN QaX QaT Qab QbX Qd7.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QbX Qd7 QN QT QJ QU QG QQ QY QbN QaX QaT Qab QNI QYN Qb1F.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 YpR YhO=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)Yf3=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb5 QlT Qxd.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QaX Qa5 QbB QHu Qg6 Qd7 QcZ Qcoh QZg QeT.
    Lemma YjNa {F}(s b:state 64 F)msg ptr:Ya s(strlit "msg")msg ->Yl s msg 24=Word ptr ->reached Yd9 s create_branch b ->follows_route[seq_first;conditional_yes]Yd9 s create_branch b ->ptr=n2w 0/\b=s.
Proof.
intros Msg Cell _ Steps.
rewrite(proj2 Ysu)in Steps.
destruct Steps as(q&v&Dq&Edge&r&z&Dr&Next&Eq&Last).
cbn[descend]in Dq;injection Dq as<-;cbn[descend]in Dr;injection Dr as<-.
inversion Edge;subst.
inversion Next;subst.
split;[|reflexivity].
lazymatch goal with K:eval _ _=Some(ValWord ?w0)|-_=>rename K into G;rename w0 into w end.
lazymatch goal with K:(if negb(bool_decide(w=n2w 0))then _ else _)=_|-_=>rename K into Hw end.
lazymatch type of G with eval ?s0 _=_=>change(eval s0(Cmp asm.Equal Y3G(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G;destruct(eval s0 Y3G)as[[[x]| |]|]eqn:V;try discriminate G;destruct(YKx s0 _ 24 x V)as(m&Ptr&Read)end.
unfold Ya in Msg,Ptr;rewrite Msg in Ptr;injection Ptr as<-.
rewrite Cell in Read;injection Read as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[exact(proj1(bool_decide_spec _)Z)|].
injection G as<-;vm_compute in Hw;discriminate Hw.
Qed.
Example created_child_spine:spine_check YbSY YbSV(Ypy(strlit "process_message"))QcZ.creation_body=true.
Proof. vm_compute;reflexivity. Qed.
Definition YjNb(start w:state 64 HostMemory.HostMemory)msg site q sc els e u ls rt val mid c:=In site[Yh5;YcT] /\q=site/\reached QG.entry_call start site sc/\Ya sc(strlit "m")msg/\ QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]YhO els One/\ e=set_locals els(dec_clock sc) /\reached site sc YhO e/\Ya e(strlit "msg")msg/\ follows_route YpR YhO e Yd9 u/\follows_route[seq_first;conditional_yes]Yd9 u create_branch u/\ reached QG.entry_call start create_branch u/\reached Yd9 u create_branch u/\Ya u(strlit "msg")msg/\ QJ.entry_call u(strlit "account_deployable")YFz(Yh guestFn_account_deployable)ls rt/\ evaluate(Yh guestFn_account_deployable,set_locals ls(dec_clock u))=(Some(panSem.Return val),mid) /\ reached create_branch u QcZ.creation_body c/\Yj c=Yj mid/\clock c<=clock mid/\ Ya c(strlit "msg")msg/\reached QG.entry_call start QcZ.creation_body c/\ caller_path(Ypy(strlit "process_message"))YfG w QcZ.creation_body c.
Theorem YjNc(start w:state 64 HostMemory.HostMemory)msg:mapped start ->reached QG.entry_call start YfG w ->Ya w(strlit "msg")msg ->exists site sc els e u ls rt val mid c,YjNb start w msg site site sc els e u ls rt val mid c.
Proof.
intros Map At Mw;pose proof(proj1 Map)as C.
destruct(YeX _ _ _ _ start w child_route_checked C At)as(c&Rc&Down).
assert(Path:caller_path(Ypy(strlit "process_message"))YfG w QcZ.creation_body c)by exact(YtS _ _ _ _ _ _ _ child_route_checked created_child_spine(YN _ _ C _ _ Rc)Down).
destruct(Yj2E _ _ _ _ _ start c creation_callers C Rc)as(p&v&m&lc&In0&Rv&Mv&Mc&Ec&Eqc&VC).
destruct In0 as[<-|[]].
assert(m=msg).
{ pose proof(YcTH _ _ _ _(strlit "msg")c w child_route_checked ltac:(vm_compute;reflexivity)(YN _ _ C _ _ Rc)Down)as L.
unfold Ya in Mw,Mc;rewrite Mw,Mc in L;injection L as E0;exact(eq_sym E0). }
subst m.
destruct(YeX _ _ _ _ start v create_route_checked C Rv)as(e&Re&Steps).
destruct(Yj2E _ _ _ _ _ start e route_callers C Re)as(site&sc&m&els&In2&Rsc&Msc&Me&Enter&Ee&CE).
pose proof(YcTH _ _ _ _(strlit "msg")e v create_route_checked ltac:(vm_compute;reflexivity)(YN _ _ C _ _ Re)Steps)as Lm.
assert(m=msg)by(unfold Ya in Mv,Me;rewrite Mv,Me in Lm;injection Lm as E0;exact(eq_sym E0)).
subst m.
change(follows_route(YpR++[seq_first;conditional_yes;binding_tail;seq_second])YhO e creation_call v)in Steps.
destruct(YHH _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
destruct(YV7 e u p(YN _ _ C _ _ Re)Prefix)as(Slot& ->).
assert(Ru:reached QG.entry_call start Yd9 u)by exact(reached_trans _ _ _ _ _ _ Re(YdD _ _ _ _ _ Prefix)).
pose proof(YHH[seq_first;conditional_yes][binding_tail;seq_second]Yd9 u creation_call v Suffix)as(q&b&Pick&Rest).
pose proof Pick as Shape;rewrite(proj2 Ysu)in Shape.
destruct Shape as(q1&u1&D1&E1&q2&u2&D2&E2&Q&T);cbn[descend]in D1,D2;injection D1 as<-;injection D2 as<-;subst q u2.
assert(b=u)by(inversion E1;subst;inversion E2;subst;reflexivity).
subst b.
pose proof(YdD _ _ _ _ _ Pick)as Inner.
pose proof(reached_trans _ _ _ _ _ _ Ru Inner)as Rb.
destruct Rest as(cont&z& [= <-] &Bind&f&y& [= <-] &Guard&_&T);subst y.
change(child_run create_branch u YL5 z)in Bind;change(child_run YL5 z creation_call v)in Guard.
destruct(Ymq _ _ _ _ _ _ _ _ u z YbWY(YN _ _ C _ _ Rb)Bind)as(pc&ls&rt&val&mid&EnterD&RunD& ->).
assert(Tail:reached create_branch u creation_call v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Guard]).
unfold YL5 in Guard;inversion Guard;subst.
lazymatch goal with E:evaluate(If YDO Yt7 panLang.Skip,_)=(None,_) |- _=>apply YbWX in E;subst end.
pose proof(Qca.entry_body u _ _ _ _ _(YN _ _ C _ _ Rb)EnterD)as Body;change(pc=Yh guestFn_account_deployable)in Body;subst pc.
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya in Mv|- *;cbn[set_var set_locals locals]in Mv;rewrite FLOOKUP_UPDATE in Mv;exact Mv).
exists site,sc,els,(set_locals els(dec_clock sc)),u,ls,rt,val,mid,(set_locals lc(dec_clock(set_var(strlit "dep")val(set_locals(locals u)mid)))).
unfold YjNb.
assert(Late:clock(set_locals lc(dec_clock(set_var(strlit "dep")val(set_locals(locals u)mid))))<=clock mid)by(change(clock mid-1<=clock mid);lia).
repeat match goal with|- _/\ _=>split end;try assumption;try reflexivity.
exact(reached_trans _ _ _ _ _ _ Tail VC).
Qed.
End QcxQ.
Module QcxR.
  Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Qb4X Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qai QdZ Qan QhW Qh9 QY QU.
Import panProps.
Import Qb48 Qah QkM.
Import finite_map.
Import string.
Import mlstring.
Import QbO QGI Qb4Z Qek Qby.
Import panLang.
Import Qf5 Q2H Qb4B Qdx QcHD QAD.
Theorem creation_read_cold_return(body:prog 64)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YYH body ->Yfm YmL(phrase_tree_check YWC Yepb 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Ycg 20 owns key) ->Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->YwZ en tx fence ->YwZ mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold YbE;right;right;right;right;right;auto. }
refine(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Before body Checked(fun s=>YwZ s tx fence)mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as<-.
refine(YenS s z bs tx msg fence first owns(proj1 Reg)Protect Q(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame)_).
intros a L H;apply(table_older_words _ _ _ _ Frame);lia.
- intros site f args x child ls rt r z ->;exact(Yeq2 body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Source Me Sub Key site args x child ls rt r z).
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&_).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&_&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ Visit)as Code.
refine(YenS x z bs tx msg fence first owns(proj1 Reg)Protect Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YkW x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YFt x z a v Code);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
Theorem deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let body:=Yh guestFn_account_deployable in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Ycg 20 owns key) ->Yepf en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch ->registered en ->YwZ en tx fence ->YwZ mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
apply(creation_read_cold_return(Yh guestFn_account_deployable)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val(or_introl eq_refl)deployable_body_checked).
Qed.
End QcxR.
Module QcxS.
  Import QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import Qhr QfZ Qas QT Qag QU Qan Qah Qa6 QaE QnM Qd4 QQ Qc1 QbB Qai Qaf QJ QbR QTe QclZ Qagy QkY QY QkH QaR QN QG Qaz Qcp Qjp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QsP QAm Qml QbZ QaR Qat Qaz QaE.
Import QVT QLN.
Import Qe5 QcD Qcla QAD.
Theorem creation_pre_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first key packet(stop:word 64)owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower(Yh guestFn_get_pre_state_account)s msg packet ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_pre_state_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n bs ->w2n(YE bs)+59<=w2n tx ->Yav s ->Yci s bs tx msg fence first key ->Ya s(strlit "addr")key ->Y7 t bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->Yrb s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet/\ Yrb t bs pl rows n bo arr tx log buf msg fence first/\ (forall w q,Yay t w q ->Yay s w q).
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Before After Sponge KeyGap Links Key Name Tables PacketOwned Span(ws&kb&X&_&item&address&L&Place&Loc&JGap' &Empty&Rows&Sep) (world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(live_cache_unique s ws item world old(proj1(proj2 Place))Prior)as(Ew&Ei).
subst world old.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybk(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(YdUo start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(YN _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached Yev st p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF).
{ intros p u Route.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3s input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y7S input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof(Yu6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links KeyGap)as Ix.
destruct(YlJ s bs tx msg fence first key Key(proj2(proj2 Ix)))as(Tx&Bl).
destruct(Yiva input ctxt s0 k lower Yev st s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)L key ret ws item kb D Origin M Init Path U P(conj Place Rows)Before After Sponge Work Tx Bl Name Run Time)as(PlaceT&RowsT).
assert(Bag:Yrb t bs pl rows n bo arr tx log buf msg fence first).
{ exists ws,kb,(fun _ _=>False);split.
- exact(YeA t bs tx msg fence first _ owns Tables(fun _ _ bad=>False_rect _ bad)).
- exists item,address,L;refine(conj PlaceT(conj Loc(conj JGap'(conj _(conj RowsT _))))).
+intros b len Bad;contradiction.
+intros q I b len c width[Bad|Zone]Seg;[contradiction|exact(Sep q I b len c width(or_intror Zone)Seg)]. }
destruct PlaceT as(Placed&Prefix).
pose proof(YG4 t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,item;exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ split;[exact Bag|];intros w q Q.
destruct(live_cache_unique t w q ws item Q(proj1 Prefix))as(-> & ->);exact Prior. }
exists ws,item,(fun b len=>owns b len \/YnU ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj OldWork(conj Placed(conj(proj1 Prefix)(conj Gap(conj _(Yi6 t bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End QcxS.
Module QcxT.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhA Qdt Qbm QT QU Qb4X QcK QQ Qac Qek QdF QN QaT Qak.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb49 Qc7 Qb5 QT Qag Qan Qah QQ Qai QJ Qcw QN QG Qb48 QhW Qh9.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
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
Import QaD Qb5 Qas QT QJs QU Qb3 QaE QQ Qac Qek QJ QcG Qa0.
Import alignment.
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
Import QaD Qas QT QU Qb3 QaE QQ Qac Qek QJ Qab QcG Qby.
Import alignment.
Import panLang.
Import SourceSemantics.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qby Qb5 QQ QN QT Qap QcG QbN4 Qab QcK QJ QY QdF Qak Qac QU.
Import panProps.
Import Qcb6 Qx9 Qca.
Import HostMemory.
Import QbMu QkY Qai Qek Qw2 Qas QG.
Import QY1 Q5l Qcjn QcbA Qcjy QxH Qio QcG Q08 Qb49 Q9K QAD Qclc Qcld QSb Qcle Qeh QdZ Qaz QcHE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qzq.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb49 QaD Qas QT QU Qb4X Qb3 Qan Qah QQ Qac Qai Qek QJ Q9K QcG QkY QY QN QG Qby QdZ.
Import Qclf QcHF QcHE Qcli QAD.
Open Scope N_scope.
Local Definition read_calls:=Eval vm_compute in call_closure 5000[] (Qeh.callees(Yh guestFn_account_deployable)++Qeh.callees(Yh guestFn_get_account)++Qeh.callees(Yh guestFn_get_pre_state_account)).
Section Reads.
Variable getter:prog 64.
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Local Lemma read_count_check(Choice:YYH getter):List.forallb(Qag.entry_ok journal_key read_member)(functions guestAst)=true/\ Qag.keeps_key journal_key read_member getter=true.
Proof. destruct Choice as[->|[->| ->]];vm_compute;split;reflexivity. Qed.
Theorem creation_read_fee(Choice:YYH getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->Yg0 start getter en ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya en(strlit "addr")key ->Ycg 20 owns key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BsKey KeyLog Below Addr Operand Init Run Time Rows.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(read_count_check Choice)as Checked.
pose proof(proj2(proj1 Rows))as(_&rn&Count&_).
assert(Counts:forall q x,reached getter en q x ->FLOOKUP(globals x)journal_key=Some(ValWord rn)).
{ intros q x At;rewrite(proj2(Qag.Yaf _ _(proj1 Checked)_ _ _ _(proj1 Me)(proj2 Checked)At));exact Count. }
assert(End:FLOOKUP(globals mid)journal_key=Some(ValWord rn)).
{ rewrite(Qag.Yao _ _(proj1 Checked)(getter,en)(proj1 Me)(proj2 Checked)_ _ Run);exact Count. }
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;split;reflexivity).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply Ylb).
assert(KeyOwn:owns(YE bs)64)by(apply Sub;left;left;apply active_key_region).
assert(BsOwn:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxOwn:owns tx 72)by(apply Sub;left;left;right;auto).
assert(LogOwn:owns log YP)by(apply Sub;left;left;left;right;right;right;left;right;auto).
rewrite<-(with_count_same rn mid End).
refine(proj1(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun _ E=>False_rect _ E)getter ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcHF.pre_getter_checked]) (fun s=>fee_rows tx log fence(with_count rn s))mid val _ _ _ Me Run Time _ Init _)).
- intros s z h top Reg Frame Q.
exact(counted_growth rn s z bs tx log msg fence first owns h top(proj1 Reg)Region Frame Below Q).
- intros site f args x body ls rt r z ->Site Here Enter call Body Flow Cut Reg Q.
pose proof(path_mapped _ _ _ _ Me Site)as Mx.
pose proof(Ybz getter en site x _ args body ls rt Site Here Enter)as Inside.
destruct(YcD x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
rewrite(with_count_same rn call(Counts _ _ Inside))in Q;destruct Q as(Fee&St).
assert(Zk:FLOOKUP(globals z)journal_key=Some(ValWord rn)).
{ destruct(Qag.Yaf _ _(proj1 Checked)_ _ _ _(proj1 Me)(proj2 Checked)Inside)as(Kb&_).
rewrite(Qag.Yao _ _(proj1 Checked)(setter,call)(proj1 Mx)Kb _ _ Body);exact(Counts _ _ Inside). }
rewrite(with_count_same rn z Zk).
destruct(Yepu getter en call Choice(proj1 Me)Inside)as(field&holder&dst&k0&Kind&Fields).
pose proof(proj1 Reg)as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YF7 YX8]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
+rewrite Ts in G;injection G as<-;pose proof(Y7l getter en call key k0 Choice(proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg)ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[intro E;discriminate E|right;exact Operand])TxOwn LogOwn Fee St).
+rewrite Bs in G;injection G as<-;pose proof(Y7l getter en call key k0 Choice(proj1 Me)Addr Inside Key)as ->.
exact(mark_fee_links call z bs tx msg fence first owns log(Some true)YaL dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst Key Val Body BsOwn Region ltac:(split;[reflexivity|right;exact Operand])TxOwn LogOwn Fee St).
- intros child x z v Kind At Ev Cut Reg Q.
rewrite(with_count_same rn x(Counts _ _ At))in Q;destruct Q as(Fee&St).
destruct(Y4J input ctxt s0 k getter en child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(path_mapped _ _ _ _ M To)as Mx.
assert(Zk:FLOOKUP(globals z)journal_key=FLOOKUP(globals x)journal_key).
{ destruct(Qag.Yaf _ _(proj1 Checked)_ _ _ _(proj1 Me)(proj2 Checked)At)as(Kb&_).
exact(Qag.Yao _ _(proj1 Checked)(child,x)(proj1 Mx)Kb _ _ Ev). }
rewrite(with_count_same rn z(eq_trans Zk(Counts _ _ At))).
pose proof(proj1 Reg)as(hp&os&fs&warm&Hp&Al&Hi&_).
assert(Old:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a).
{ intros a Low Top;destruct Kind as[->| ->].
- apply(YkW x z a v(proj1 Mx));[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia.
- apply(YFt x z a v(proj1 Mx));[|exact Ev].
apply(YFE input ctxt s0 k x z hp nib a lower v D To Hp Hi Top Bound);try assumption;lia. }
destruct(Yie child x z(w2n hp)v(proj1 Mx)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity) (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Ev)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)g=FLOOKUP(globals x)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S0);apply andb_true_iff in A as(G&W).
assert(K:Qag.keeps_key g Yr6 child=true)by(destruct Kind as[->| ->];assumption).
exact(Qag.Yao _ _ G(child,x) (proj1 Mx)K _ _ Ev). }
exact(fee_links_scratch x z bs tx log msg fence first hp next owns(YE bs) (w2n pl)Bl BsKey KeyLog KeyOwn Prefix(proj1 Reg)Hp H(proj1 Span) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(fun a Low Top _=>Old a Low Top)Below Zk Fee St).
- split.
+exact(Yepw getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(fun _=>False)Choice Me Sub(fun _ E=>False_rect _ E) (ex_intro _ key(conj Addr Operand))).
+intros child x z v Kind At Ev Cut Reg.
destruct(Y4J input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
- rewrite(with_count_same rn en Count);exact Rows.
Qed.
Theorem creation_read_region_fee(Choice:YYH getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(en mid:T)val:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->QAD.wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yepv en bs tx msg fence first owns ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->fee_rows tx log fence en ->fee_rows tx log fence mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Sub BK KL Below(key&extra&Addr&Gr&Operand)Init Run Time Rows.
exact(creation_read_fee Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(fun b len=>owns b len \/extra b len)en mid val key D U P Nib Sponge Bl Arr Floor(QAD.wrapper_under_output input ctxt s0 k lower getter en msg packet D Origin)Root Room(fun b len B=>or_introl(Sub b len B))BK KL Below Addr Operand(conj Gr(proj2 Init))Run Time Rows).
Qed.
End Reads.
End QcxT.
Module QcxU.
  Import QcD Qe5.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQY Qbt QfZ Qbfw Qas QZ QT QU QC1 Qdv QQp QcH6 Qb3w Qmv Qan Qah QaE QaM QQ QcZ Qd7 QbB Qac Qai QbRY Qkm QJ QcTo QcU0 QlZ QTe QcPz Qagy Qfb Qsv QDM QkY QY QN Qc5 QG Qaz Qcp QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QiM QclM QAD.
Theorem pinned_creation_prefix stamp input ctxt initial k lower(entry s:S)msg packet bs pl rows n bo arr tx log buf fence first owns world kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->Ya entry(strlit "msg")msg ->YEr entry bs tx log msg fence first owns ->Yav entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+59<=w2n tx ->w2n YG<=w2n bs ->caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->lower<=clock s ->YcU stamp entry bs pl rows n bo arr tx log buf msg fence first world kb X ->YcU stamp s bs pl rows n bo arr tx log buf msg fence first world kb X.
Proof.
intros D start U P(site&l&v&Seen&Bound&_&_&_&_&Later)Msg(((Storage&_) &Key) &Names&_&_&Place&_)Links BL LX Gap Sponge Path Cut Seed.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybk(set_locals l(dec_clock site))).
{ eapply reached_child;[exact Seen|eapply bound_run;exact Bound]. }
destruct(YdUo start _(proj1 Map)Wrapper)as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Wrapper)Later)as M.
destruct(YhoM entry s msg tx fence M Msg Storage Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qmv.Yxr creation_body entry _ YfG s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qmv.Yxr creation_body entry _ YfG s _ YfG marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3w.YUE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
destruct(Yho7 entry z bs tx msg fence first owns Data Dom Byte Key)as(key&extra&Field&Gr&Operand).
assert(Target:Yl entry msg 32=Word key)by(unfold Yl in*;now rewrite(f_equal fst Data:memory z=memory entry)in Field).
pose proof(Named key Target)as LocalKey.
destruct(Place key Target)as(Al&Low).
pose proof(Y8h z bs tx msg fence first _ key Gr Al Low Operand)as Kz.
assert(Bz:YcU stamp z bs pl rows n bo arr tx log buf msg fence first world kb X).
{ refine(YtI stamp entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX _ Seed).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun a _=>f_equal(fun d=>fst d a)Data)))). }
set(builder:=BuilderKeyBuffer buf).
assert(Tz:Ybu z bs pl rows n bo arr tx log builder msg fence first).
{ pose proof Bz as(_&item&address&L&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(YJH entry z Data Dom Byte Links)as W.
pose proof(Yu6 z bs pl rows n bo arr tx log builder msg fence first RM W Gap)as Ix.
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
destruct(W bs tx B T)as(Order&Fields&_).
exact(conj RM(conj(proj2(proj2 Ix))(conj Order Fields))). }
destruct(Y8p z marked _ _ Execute)as(pc&ls&sh&rv&fin& (args&Actual&Lookup&Tick) &Body&Shape& ->).
assert(Fn:FLOOKUP Yi(strlit "mark_account_created")=Some([(strlit "addr",One)],(Yh guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mz)in Lookup;destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock z))in*.
destruct(Ym7 z en bs pl rows n bo arr tx log builder msg fence first key eq_refl Tz Kz)as(Te&Ke).
pose proof(YiSL stamp en fin bs pl rows n bo arr tx log buf msg fence first key rv world kb X Mz BL LX Te Addr Ke Body(pinned_frame stamp z en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bz))as Bf.
destruct(YQX en fin bs pl rows n bo arr tx log builder msg fence first key rv Mz Te Addr Ke Body)as(Tf&Keep&_).
pose proof(Yca en fin bs tx msg fence first key Keep Ke)as Kf.
set(m:=set_locals(locals z)fin)in*.
pose proof(path_mapped _ _ _ _ M AtMark)as Mm.
destruct(Y8p m s _ _ Inc)as(b&ll&rt&value&last&Enter&Call&_& ->).
pose proof Enter as(vs&Act&Look&_).
assert(Decl:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mm)in Look;destruct(Yed _ _ _ _ _ _ _ _ Decl Look)as(w& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Act;change(FLOOKUP(locals z)(strlit "target"))with(FLOOKUP(locals m)(strlit "target"))in LocalKey.
rewrite LocalKey in Act;injection Act as<-.
set(u:=set_locals ll(dec_clock m))in*.
assert(V:reached creation_body entry(Yh guestFn_increment_nonce)u).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))|eapply called_run;exact Enter]. }
destruct(Ym7 fin u bs pl rows n bo arr tx log builder msg fence first key eq_refl Tf Kf)as(Tu&Ku).
pose proof(proj1(Yl8 creation_body entry _ u log(proj1 M)ltac:(split;reflexivity)V Names))as J.
apply(pinned_frame stamp last(set_locals(locals m)last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl).
exact(YiRr stamp X world kb input ctxt initial k st u last key lower bs pl rows n bo arr tx log buf msg fence first value D Init(reached_trans _ _ _ _ _ _ Route V)U P Mm Tu Arg(or_intror Ku)J Sponge Call Cut(pinned_frame stamp fin u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX eq_refl Bf)).
Qed.
Import Qab Qe5 QsP QAm Qml QbZ QaR Qat Qaz QaE.
Import QiM QLN QAD.
  Theorem creation_prefix_caches input ctxt initial k lower(entry s call:S)msg packet bs pl rows n bo arr tx log buf fence first owns(stop:word 64):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in YC QG.entry_call start lower ->YB QG.entry_call start lower ->wrapper_packet_origin start lower creation_body entry msg packet ->Ya entry(strlit "msg")msg ->YEr entry bs tx log msg fence first owns ->Yav entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+59<=w2n tx ->w2n YG<=w2n bs ->caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->lower<=clock s ->Yj call=Yj s ->Yrb entry bs pl rows n bo arr tx log buf msg fence first ->Y7 call bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->process_cache_exit start entry bs arr tx msg fence first packet ->Yrb call bs pl rows n bo arr tx log buf msg fence first/\ Yow call bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start call bs arr tx msg fence first packet/\ (forall v q,Yay call v q ->Yay entry v q).
Proof.
intros D start U P Origin Name Seed Links BL LX Limit Sponge Path Time E(ws&kb&X&Old)Tables PacketOwned Span(world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb X entry Old)as(stamp&Pin).
pose proof(proj2(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb X stamp entry Pin))as AtStart.
destruct(live_cache_unique entry ws(fst stamp)world old AtStart Prior)as(Ew&Ei).
subst world old.
pose proof(pinned_creation_prefix stamp input ctxt initial k lower entry s msg packet bs pl rows n bo arr tx log buf fence first owns ws kb X D U P Origin Name Seed Links BL LX Limit Sponge Path Time Pin)as Moved.
pose proof(pinned_frame stamp s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Moved)as Post.
split;[exists ws,kb,X;exact(proj1(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb X stamp call Post))|].
destruct Post as(_&newer&ptr&group& (Placed&Prefix) &Loc&JGap' &_&_&_&Eq&_).
subst newer.
pose proof(YG4 call ws(fst stamp)kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique call v q ws(fst stamp)Z(proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/YnU ws(fst stamp)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj OldWork(conj Placed(conj(proj1 Prefix)(conj Gap(conj _(Yi6 call bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End QcxU.
Module QcxV.
  Import QcD Qe5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import panSem.
Import lemmas.
Import alist.
Import panProps.
Import QiZ Qhr Qas QT Qag QTx Qdv QQp Qaw Qan Qah Qa6 QnM Qd4 QQ Qc1 QbB Qai Qcc Qaf QJ QbR QcTn QcTz QTe QcPz Qagy Qfb QkY QY QkH QN QG Qcp Qjp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QcD Qe5 Qas Qab.
Open Scope N_scope.
Import QsP QAm Qml QbZ QaR Qat.
Import QclF QiM QVT QLN QclG QAD.
Theorem root_deploy_cache input ctxt s0 k lower s t ret bs pl rows n bo arr tx log buf msg fence first ws kb packet owns X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower(Yh guestFn_account_deployable)s msg packet ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yav s ->YbC s log ->Y45 s bs tx msg fence first owns ->Yy2 s msg ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb X ->forall stop:word 64,Y7 t bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->w2n packet+96<=w2n stop ->process_cache_exit start s bs arr tx msg fence first packet ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb X/\ Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet/\ (forall v q,Yay t v q ->Yay s v q).
Proof.
intros D start(site&ls&ret0&At&Enter&_&_&_&_&Later)U P Run Time Sponge Links(J&_) ((key&extra&Name&Group&Query) &Cell)Placement Seed.
pose proof Seed as(_&item&address&L&Place&Gaps&JGap&Empty&Rows&Sep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Wrapper:reached QG.entry_call start Ybk(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct(YdUo start _(proj1 M)Wrapper)as(st&Init&From).
pose proof(reached_trans _ _ _ _ _ _ From Later)as Path.
pose proof(YN _ _(proj1 M)_ _ Init)as C.
assert(Origin:forall p u,reached Yev st p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF).
{ intros p u Route.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3s input ctxt s0 k st D Init). }
pose proof Place as(_& (hp&_&_&_&_& (Ws&_)) &_).
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ st _ s C(proj2 ws_pointer_after_init)Path))in Ws.
destruct(Y7S input ctxt s0 k st D Init)as(h&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
destruct(YiRq input ctxt s0 k st _ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Init Path RM J)as(High&Order&_&Before&After&_).
pose proof(Yu6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Links ltac:(lia))as Ix.
destruct(Placement key(Cell key Name))as(Al&Low).
pose proof(Y8h s bs tx msg fence first _ key Group Al Low Query)as Key.
destruct deploy_getter_obs_tables as(T1&T2&T3&T4&T5).
assert(Ob:Yiuy(Yh guestFn_account_deployable)=true)by reflexivity.
pose proof(evaluate_clock _ _ _ _ Run)as Tk.
destruct(Yld Yiuy start s _ lower T1 T2 T3 T4 T5(fun _=>eq_refl)(fun _ _=>eq_refl)M(Qaw.Yaa _ _ _ D)U P Ob(reached_trans _ _ _ _ _ _ Wrapper Later)ltac:(lia))as(top&fp&sp& (_&Fp&Sp) & (_&_&B1&B2&_)).
intros stop Tables PacketOwned Span(world&old&kept&bytes&Guard&MsgGap&Owned&Size&OldWork&_&Prior&Gap&Apart&_).
destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb X s Seed)as(stamp&Pin).
pose proof(proj2(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb X stamp s Pin))as AtStart.
destruct(live_cache_unique s ws(fst stamp)world old AtStart Prior)as(Ew&Ei).
subst world old.
pose proof(YiSI stamp X ws kb Yev st input ctxt s0 k s t sp key ret lower bs pl rows n bo arr tx log buf msg fence first D Origin Init Path Work Before After U P Run Time Sp ltac:(lia)Sponge Order Name Key Ix Pin)as Post.
split;[exact(proj1(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb X stamp t Post))|].
destruct Post as(_&newer&ptr&group& (Placed&Prefix) &Loc&JGap' &_&_&_&Eq&_).
subst newer.
pose proof(YG4 t ws(fst stamp)kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Current.
split.
- exists ws,(fst stamp);exact(conj Loc(conj Placed(conj(proj1 Prefix)(conj JGap' Current)))).
- split.
2:{ intros v q Z;destruct(live_cache_unique t v q ws(fst stamp)Z(proj1 Prefix))as(<- & <-);exact Prior. }
exists ws,(fst stamp),(fun b len=>owns b len \/YnU ws(fst stamp)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len),(w2n stop-w2n packet).
refine(conj _(conj MsgGap(conj(or_introl PacketOwned)(conj _(conj Work(conj Placed(conj(proj1 Prefix)(conj Gap(conj _(Yi6 t bs tx msg fence first _ _ Tables Current)))))))))).
+right;left;right;auto.
+lia.
+intros b len Seg Late;split;[exact(proj1(Apart _ _ Seg Late))|right;right;right;exact Seg].
Qed.
End QcxV.
Module QcxW.
  Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Qb4X Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qai QdZ Qan QhW Qh9 QY QU.
Import panProps.
Import Qb48 Qah QkM.
Import finite_map.
Import string.
Import mlstring.
Import QbO QGI Qb4Z Qek QxM Qby.
Import panLang.
Import Qf5 Q2H Qb4B Qdx Qb4Y Q7P Q2G Qat Qa9 QcHe QAD.
Local Opaque evaluate Yi guestAst.
Theorem regular_account_read(body:prog 64)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:YYH body ->Yfm YmL(phrase_tree_check YWC Yepb 7)body=true ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Ycg 20 owns key) ->Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body ->registered en ->commit_rows en tx fence ->commit_rows mid tx fence/\registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold YbE;right;right;right;right;right;auto. }
refine(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Before body Checked(fun s=>commit_rows s tx fence)mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
exact(YRq s z bs tx msg fence first owns h top(proj1 Reg)Protect Frame Q).
- intros site f args x child ls rt r z ->Visit Here Enter call Ev Flow Cut0 R(S&h&Ptr&A).
destruct(Yeq1 body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R(conj S A))as(Sz&Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top&_&_&_&H&_).
split;[exact Sz|exists top;exact(conj H(YRg z bs tx msg fence first owns h top(proj1 Rz)H Az))].
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz&_).
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&_&Max&TxLo&_&Fm&Ff&Fh&_&Ts&_).
pose proof(proj1 Rz)as(h0&os0&fs0&ws1&Top&_&_&_&_&_&_&_&_&TsZ&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ Visit)as Code.
enough(Pair:storage_before z tx fence/\YSC z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(YRg z bs tx msg fence first owns h h0(proj1 Rz)Top(proj2 Pair)))]. }
refine(YXJ x z bs tx msg fence first owns h(proj1 Reg)Protect Ptr Q(proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts))_).
intros a L H;destruct Kind as[->| ->].
+apply(YkW x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YFt x z a v Code);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QcxW.
Module QcxX.
  Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Qb4X Q9K QkY QcG QT QG QQ QJ Qaf Qac Qau Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qai QdZ Qan QhW Qh9 QY QU.
Import panProps.
Import Qb48 Qah QkM.
Import finite_map.
Import string.
Import mlstring.
Import QGI Qek Qby.
Import panLang.
Import Qf5 Q2H Qdx Qb4B.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcHE Q9K.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdx Q9K QcHF QAD.
Local Example pre_getter_checked:Yfm YmL(phrase_tree_check YWC Yepb 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem registered_account_read_updates body(reader:body=getter \/body=pre_getter)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower body en msg packet ->reached QG.entry_call start body en ->evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch body.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(Yepw body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror reader)Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet sub x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Range a W);pose proof(Fits packet(w2n stop-w2n packet)(Sub _ _(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+apply(YkW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YFt x z a v C);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QcxX.
Module QcxY.
  Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Q9K QkY QcG QT QG QQ QJ Qaf Qac Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qc7 Qai QdZ Qan QY QU Qad.
Import panProps.
Import Qah QkM.
Import finite_map.
Import string.
Import mlstring.
Import QGI Qek Qby.
Import panLang.
Import Qf5 Q2H Qdx Qb4B.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcHE Q9K.
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Qdx Qdg QcHF Q9K Qav Ql1 QaT Qat QhA QcK Q7q QbJ0 QcS QbLB.
Import Parameters.
Import QcHR QAD QcxX.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16[strlit "get_pre_state_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker(p:prog 64):=match p with|DecCall _ _ f _(Seq(If _(panLang.Return(Var Global k))_)_)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root") |_=>false end.
Local Example pre_read_excludes_storage:forallb(YaD root_read_marker pre_member)(functions guestAst)=true/\ excludes_site root_read_marker pre_member pre_getter=true/\root_read_marker(Yh guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example pre_read_plan:Yfm YmL(phrase_tree_check YWC Yepb 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth en mid val key a cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower pre_getter en msg packet ->reached QG.entry_call start Ya4 depth ->reached Ya4 depth pre_getter en ->YeK cap(globals depth) ->cap<=w2n a ->scratchStart<=w2n a ->evaluate(pre_getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order Cap High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Depth Read)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates pre_getter(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x[])Sub ltac:(intros x[])Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yepg en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)pre_getter pre_read_plan Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(Yfp0 input ctxt s0 k x z v a D(reached_trans _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(Yhp4 en x z pre_getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_intror eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+pose proof(reached_trans _ _ _ _ _ _ Read Site)as Rw;destruct(Y7s depth x cap(YN _ _(proj1 M)_ _ Depth)Order Rw)as(fp&sp&Fp&Sp&Lim).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&_).
destruct(wrapper_path_nibble input ctxt s0 k lower pre_getter en msg packet after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(Ydyt input ctxt s0 k x z v nib a h sp lower D(reached_trans _ _ _ _ _ _ Root Site)High Ptr Max Sp ltac:(lia)U P Cut Bound Above Ev);exact Prior).
change(w2n Yy<=w2n a)in High;pose proof(proj1 Init)as(top&_&_&_&_&_&HMax&Bst&Txf&Fenc&Msf&E&_);lia.
+destruct pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaR _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.
End QcxY.
Module QcxZ.
  Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Qb4X Q9K QkY QcG QT QG QQ QJ Qaf Qac Qau Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qai QdZ Qan QhW Qh9 QY QU.
Import panProps.
Import Qb48 Qah QkM.
Import finite_map.
Import string.
Import mlstring.
Import QGI QcHD Qek Qby.
Import panLang.
Import Qdx QcHE QAD QcxR.
Local Abbreviation getter:=(Yh guestFn_get_account).
Theorem nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word 64->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let reg:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->wrapper_packet_origin start lower getter en msg packet ->reached QG.entry_call start getter en ->evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet) -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) ->Ya en(strlit "addr")key ->Ycg 20 owns key ->reg en ->YwZ en tx fence ->YwZ mid tx fence/\reg mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init Cold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(creation_read_cold_return getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val(or_intror(or_introl eq_refl))nonce_getter_checked D U P Nib Sponge Bl Origin Root Run Time Room(fun a W=>proj2(Range a W))Sub(ex_intro _ key(conj Addr Operand))_ Init Cold).
split;[exact(Yepw getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch(or_intror(or_introl eq_refl))Me Sub Covered(ex_intro _ key(conj Addr Operand)))|].
intros body x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
- exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P R Ev Cut).
- destruct(proj1 R)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Range a W);pose proof(Fits packet(w2n stop-w2n packet)(Sub _ _(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+apply(YkW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
+apply(YFt x z a v C);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End QcxZ.
Module Qcxa.
  Import QcD Qzq.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas QT QQp Qb3 Qan Qai QJ QLN Q0o QkY QN QG QdZ Qcp Q08 QQ Qah Qac Qb4A Qb49 QhW Qh9 Qb48 QY Qaf Qaa Qb4X QcG Qau QTx Qdv.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import QclG QsP QAm QeK QclH QAD QcxV.
Theorem deploy_keeps_caches input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop)en mid val packet stop:let owns:=Yai base packet stop in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Y45 en bs tx msg fence first owns ->YbC en log ->Yy2 en msg ->wrapper_packet_origin start lower(Yh guestFn_account_deployable)en msg packet ->reached QG.entry_call start(Yh guestFn_account_deployable)en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered en ->Yav en ->Yrb en bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start en bs arr tx msg fence first packet ->registered mid/\Yav mid/\Yrb mid bs pl rows n bo arr tx log buf msg fence first/\ Yow mid bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start mid bs arr tx msg fence first packet/\ (forall v q,Yay mid v q ->Yay en v q).
Proof.
intros owns registered D start U P Nib Sponge Pl Floor Arr Included OperandSeed Journal Placement Origin Root Run Time Room Fit Init Links Bag Prior.
pose proof OperandSeed as((key&extra&Addr&Gr&Operand) &_).
set(wide:=fun b len=>owns b len \/extra b len).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Protect:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->wide b len)by(intros b len R;left;left;exact(Included _ _ R)).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
set(a:=(msg+n2w 16)%w).
assert(Offset:w2n a=w2n msg+16)by(unfold a;apply Yq;pose proof(w2n_lt packet);lia).
assert(Sub:forall x len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop x len ->wide x len)by(intros x len[R|R];left;[left;now apply Included|now right]).
assert(Out:Yav mid/\YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\ forall q,q=a ->memory mid q=memory en q).
{ refine(YiMd _(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val(fun q=>q=a)D U P Nib Sponge Pl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D Origin)Root Run Time Room Sub ltac:(intros q ->;lia)_(YiMf _(or_introl eq_refl)en lower bs tx msg fence first wide key(path_mapped _ _ _ _ M Root)ltac:(apply Protect;left;left;left;auto)ltac:(apply Protect;left;right;auto)Addr Operand) (conj Gr(proj2 Init))Links).
split.
- refine(Yepw _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun q=>q=a) (or_introl eq_refl) (path_mapped _ _ _ _ M Root)Sub _(ex_intro _ key(conj Addr Operand))).
intros q ->;exists fence,(w2n first-w2n fence);split;[apply Protect;right;auto|unfold YD;lia].
- intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros q ->;pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
*apply(YkW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YFt x z a v C);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Out as(Ln& (Wide&Reg) &_).
pose proof(YeA mid bs tx msg fence first owns wide Wide(fun b len Own=>or_introl Own))as Tables.
split;[exact(conj Tables Reg)|]. split;[exact Ln|].
destruct Bag as(world&kb&X&Old).
destruct(root_deploy_cache input ctxt s0 k lower en mid val bs pl rows n bo arr tx log buf msg fence first world kb packet owns X D Origin U P Run Time ltac:(lia)Links Journal OperandSeed Placement Old stop Tables(or_intror(conj eq_refl eq_refl))Fit Prior)as(Bundle&Result).
split;[exists world,kb,X;exact Bundle|exact Result].
Qed.
End Qcxa.
Module Qcxb.
  Import QTx QU2 QcHN Qab Qdv QcHB QcHA Qb4Y QbRY.
Import panLang.
Import QcHr QQp Qaa QZ.
Import string.
Import mlstring.
Import QcHD.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QzZ Qb4X Q9K QTV QkY QcG QT QG QQ QJ Qaf Qac Qau Qas QaD Qb3.
Open Scope N_scope.
Import SourceSemantics.
Import Qb4A Qb49 Qai QdZ Qan QhW Qh9 QY.
Import panProps.
Import QGI Qb48 Qah QkM QPu QcHs QDM Qcku QAD QcxR.
  Theorem deployment_journal_seed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop) (watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) -> (forall a,watch a ->exists b len,base b len/\YD b len a) ->forall en mid val packet stop,let owns:=Yai base packet stop in Y45 en bs tx msg fence first owns ->YwZ en tx fence ->YbC en log ->Yho1 en msg fence ->Yl en msg 24=Word(n2w 0) ->Yy2 en msg ->YOX en bs tx msg fence first ->wrapper_packet_origin start lower(Yh guestFn_account_deployable)en msg packet ->reached QG.entry_call start(Yh guestFn_account_deployable)en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->YEr mid bs tx log msg fence first owns/\ (forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Low Included Covered en mid val packet stop owns(KeyRegion&Target)InitialStorage InitialNames Env Zero Loc SenderSeed Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct KeyRegion as(key&previous&Addr&Gr0&Q0).
destruct(Yhq1 en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)as(extra&sender&Gr&Operand&SenderCell&SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YT5 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YT5 msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(Yho0 en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:YwZ mid tx fence/\YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\ forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _(ex_intro _ key(conj Addr Operand))_(conj Gr(proj2 Init))InitialStorage).
{ intros b len[B|B];left;[left;now apply Included|now right]. }
split.
{ apply(Yepx en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen(path_mapped _ _ _ _ M Root)).
- intros b len[B|B];left;[left;now apply Included|now right].
- intros a[W|Fields].
+destruct(Covered a W)as(b&len&R&C);exists b,len;split;[left;now left|exact C].
+exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold YD;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto)D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet(w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
*apply(YkW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YFt x z a v C);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Broad as(AfterStorage& (Final&Cat) &Keep);split;[|intros a W;exact(Keep a(or_introl W))];split.
2:{ split;[|split;[apply(Yho2 en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold Yl;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(YKr en mid msg(Keep _(or_intror(or_introl eq_refl)))Loc)|];exists sender,wide;split;[unfold Yl;rewrite(Keep _(or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(Yeqa(Yh guestFn_account_deployable)en mid _ log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold Yl;rewrite(Keep _(or_intror(or_introl eq_refl)));exact(Target key Addr).
Qed.
End Qcxb.
Module Qcxc.
  Import QclO Qzq Qi4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaM QQ QaH Qdg Qgk Qac Qai QJ Qab QQt QcG QkY QfF QY QN QG Qby Qcp QcHo Q0o Q08 QdZ Qan QaD Qb3 Qas QcHF Qau QbKo QclU Qaa QcHq Qil QcHR QcS QcHe Qcla QcPz QJm Qx9 QLN QaE Qap Qek Qaz.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account).
Import QcD Qclh QAD QcxY QcxS QcxW QcxX.
Theorem creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (depth x fin:S)value key frame cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+59<=w2n tx ->wrapper_packet_origin start lower pre x msg packet ->reached QG.entry_call start Ya4 depth ->reached Ya4 depth pre x ->YeK cap(globals depth) ->cap<=w2n(frame+n2w 112)%w ->YH frame ->evaluate(pre,x)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya x(strlit "addr")key ->Ycg 20 owns key ->aligned 3 key ->w2n msg+176<=w2n key ->Yav x ->Yrb x bs pl rows n bo arr tx log buf msg fence first ->live x ->transfer_fields x msg tx fence frame owns -> (forall w q,Yay fin w q ->Yay x w q) /\ (live fin/\transfer_fields fin msg tx fence frame owns) /\ Yav fin/\Yrb fin bs pl rows n bo arr tx log buf msg fence first/\ (forall i,i+8<=176 ->Yl fin msg i=Yl x msg i) /\ forall a,Yiv4 tx log owns a ->memory fin a=memory x a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd O RootDepth At Order Cap Rec Read Cut Room Span Sub Name Query Al Low W Bag(R&Cold&Cache) (Q&Link&Src&Dst).
pose proof(reached_trans _ _ _ _ _ _ RootDepth At)as ToRead.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&A&Max&BT&TF&FM&MF&_).
set(watch:=fun a=>Qau.YD msg 176 a \/Yiv4 tx log owns a).
assert(Range:forall a,watch a ->w2n pl<=w2n a/\w2n a+8<=w2n packet).
{ intros a[[Lo Hi]|(Lo&Hi&_)];lia. }
assert(Inside:forall a,YD msg 176 a ->YD fence(w2n first-w2n fence)a).
{ intros a[Lo Hi];unfold YD;lia. }
assert(Slab:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Save:forall a,watch a ->exists b len,owns b len/\YD b len a).
{ intros a[A0|(_&_&SeenWord)];[exists fence,(w2n first-w2n fence);exact(conj Slab(Inside a A0))|exact SeenWord]. }
pose proof(registered_account_read_updates _(or_intror eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value key D U P Nib Sponge Bl Arr Floor O ToRead Read ltac:(lia)Room Range Sub Save Name Query)as Updates.
destruct(YiMd _(or_intror(or_intror eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value watch D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D O)ToRead Read ltac:(lia)Room Sub(fun a A=>proj2(Range a A))Updates(YiMf _(or_intror(or_intror eq_refl))x lower bs tx msg fence first owns key(path_mapped _ _ _ _ M ToRead)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R W)as(Wf&Rf&Kf).
destruct(creation_pre_cache input ctxt s0 k lower x fin value bs pl rows n bo arr tx log buf msg fence first key packet stop owns D O U P Read Cut BL LX ltac:(lia)KeyEnd W(Y8h x bs tx msg fence first owns key(proj1 R)Al Low Query)Name(proj1 Rf) (Sub _ _(or_intror(conj eq_refl eq_refl)))Span Bag Cache)as(Cf&Pf&BagF&Back).
split;[exact Back|].
assert(MsgKeep:forall i,i+8<=176 ->Yl fin msg i=Yl x msg i).
{ intros i Fit;unfold Yl;apply Kf;left;unfold YD.
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
split;[|exact(conj Wf(conj BagF(conj MsgKeep(fun a W0=>Kf a(or_intror W0)))))].
split;[exact(conj Rf(conj Cf Pf))|].
split.
{ exact(proj1(regular_account_read _ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin value(or_intror(or_intror eq_refl))ProofBatch0118.QcHF.pre_getter_checked D U P Nib Sponge Bl O ToRead Read ltac:(lia)Room(fun a A=>proj2(Range a A))Sub(ex_intro _ key(conj Name Query))Updates R Q)). }
split.
- assert(Hi:scratchStart<=w2n(frame+n2w 112)%w).
{ destruct Rec as(F&Top&_);change(w2n frame+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yl;rewrite(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key(frame+n2w 112)%w cap D U P Nib Sponge Bl Arr Floor O RootDepth At Order Cap Hi Read Cut Room Sub Name Query R);exact Link.
- destruct Src as(a&Sa&Qa);destruct Dst as(b&Db&Qb);split.
+exists a;split;[rewrite MsgKeep by lia;exact Sa|exact Qa].
+exists b;split;[rewrite MsgKeep by lia;exact Db|exact Qb].
Qed.
End Qcxc.
Module Qcxd.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfZ Qas QZ QT QU QC1 Qdv QQp QcH6 Qb3w Qmv Qan Qah QaE QaM QQ QcZ Qd7 Qac Qai QbRY Qkm QJ QcTo QcU0 QlZ Qfb Qsv QDM QkY QY QN QG Qcp QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QiM QclJ Qae QkS QaD Qas QZ QT QU QU2 Qdv QQp QcHP QcHE QcHO Qb3 Qan Qaa Qah QaE QQ QcHB Qac Qai QbRY QcHr QJ QaU Qab Q7P QcHN QDM QcHH QcG QPC QcHC QkY QkM Qb4Y QcHF QY QaR Qau QG QdZ QaM Qd7 QcZ QJm QcHe QcHs Qby Qzh QTx QclN QAD QcxZ.
Theorem creation_transfer_origin input ctxt s0 k lower(entry s call:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbW bs tx log bo arr floor ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->Ya entry(strlit "msg")msg ->YEr entry bs tx log msg fence first owns ->Yav entry ->caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->lower<=clock s ->Yj call=Yj s ->let reg:=fun u=>YbK u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in reg entry ->forall(after:S)hp child,table_heap_frame call after hp hp ->Yl after child 112=Word msg ->exists wide:word 64->N->Prop,(forall b len,owns b len ->wide b len) /\ Y7 after bs tx msg fence first wide/\ Yl after msg 8=Word fence/\Yl after fence 152=Word(n2w 0) /\ Yl after msg 24=Word(n2w 0) /\Yy2 after msg/\ transfer_fields after msg tx fence child wide/\ (forall a,YD msg 176 a ->memory after a=memory entry a) /\ (forall b len a,owns b len ->YD b len a ->w2n log+YP<=w2n a ->w2n a+8<=w2n packet ->memory after a=memory entry a).
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Included Bounds Origin Root Room Msg((Storage&Key) &Names&Env&Zero&Loc&Sender)Links Path Cut Frame reg Init after hp child HF Link.
destruct Key as(target&previous&TargetCell&Gr&Operand).
destruct(Yhq1 entry bs tx msg fence first owns previous target Gr Operand Sender)as(YM8&sender&TargetTables&TargetQuery&SenderCell&SenderQuery).
set(protected:=fun b len=>owns b len \/YM8 b len).
assert(Protect:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len)by(intros b len H;left;apply Included;exact H).
set(fields:=fun a=>YT5 msg fence a \/YD msg 176 a).
set(seen:=fun a=>fields a \/ (w2n log+YP<=w2n a/\w2n a+8<=w2n packet/\ exists b len,owns b len/\YD b len a)).
pose proof TargetTables as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(FieldSpan:forall a,fields a ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[Field|Field];[exact(Yho0 entry msg fence a(proj1 Env)Field)|unfold YD in Field;lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|[Lo[Hi _]]];[pose proof(FieldSpan a W)|];unfold YbW in Bounds;lia).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|[Lo[Hi _]]];[pose proof(FieldSpan a W)|];unfold YbW in Bounds;lia).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros a[Fields|[Lo _]];[pose proof(FieldSpan a Fields)|];unfold YbW in Bounds;lia. }
assert(Saved:forall a,seen a ->exists b len,protected b len/\YD b len a).
{ intros a[Fields|(_&_&b&len&R&C)];[|exists b,len;exact(conj(or_introl R)C)].
exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YD;lia]. }
assert(BroadKey:Yho3 entry bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(Yen entry bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Nonce:YhoY entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as InnerPath.
destruct(Yl8(Yh guestFn_process_create_message)entry _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)InnerPath Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YRg u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(Yfr7 u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root InnerPath))(Arg key Key)Query _ Room _ AwaySeen Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as InnerPath.
pose proof(YaP _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key D U P Nib Sponge Bl Arr Floor _(reached_trans _ _ _ _ _ _ Root InnerPath)Ev ltac:(lia)Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier InnerPath))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(or_introl Rb)C). }
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(YhoM entry s msg tx fence Me Msg(proj1 Storage)Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qmv.Yxr creation_body entry _ YfG s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qmv.Yxr creation_body entry _ YfG s _ YfG marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3w.YUE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ Me AtZ)as Mz.
assert(Packet:protected packet(w2n stop-w2n packet))by(apply Protect;right;auto).
assert(Rz:YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
{ pose proof(proj1 Init)as(h&a&b&c&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(YhJ entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Me(conj TargetTables(proj2 Init))Packet Room _ _ _).
- constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(Yhp2 entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected Protect Mz Rz BroadKey Data Dom Byte Named Execute)as(Cold&NamedKey&KeptKey&Rt&Keep).
destruct(YhoZ entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen marked s(fun st=>commit_rows st tx fence)ltac:(intros u v E Q;change(commit_rows(Yj v)tx fence);now rewrite E) (path_mapped _ _ _ _ Me AtMark) (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Cut(conj NamedKey(conj KeptKey(Cold Storage)))Rt Packet Room BeforeSeen Nonce Inc)as(Rows&Rs&K).
pose proof(YgR s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Rs)as Rc.
assert(RowsC:commit_rows call tx fence)by(change(commit_rows(Yj call)tx fence);now rewrite Frame).
pose proof(YRq call after bs tx msg fence first protected hp hp(proj1 Rc)ltac:(apply Protect;left;left;left;right;right;right;right;right;auto)HF RowsC)as RowsA.
destruct HF as[H T A Span BG TG Domain Byte0 Older].
pose proof(proj1 Rc)as(h&os&fs&warm&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Carry:forall a,seen a ->memory after a=memory entry a).
{ intros a W;rewrite Older by(pose proof(Fits _ _ Packet);pose proof(BeforeSeen a W);lia).
rewrite(f_equal(@memory _ _)Frame:memory call=memory s), (K _ W).
destruct(Saved a W)as(b&len&R&Fit);rewrite(Keep b len a R Fit).
now rewrite(f_equal fst Data:memory z=memory entry). }
exists protected;split;[intros b len I;left;exact I|].
split;[exact(YHm call after bs tx msg fence first hp hp protected(proj1 Rc)H T A Span BG TG Domain Byte0 Older)|].
pose proof(proj1 Env)as(_&_&E8&E152).
assert(WordAt:forall i,i+8<=176 ->Yl after msg i=Yl entry msg i).
{ intros i Fit;unfold Yl;apply Carry;left;right;unfold YD.
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(Addr:Yl after msg 32=Word target)by(rewrite WordAt by lia;exact TargetCell).
split;[unfold Yl;rewrite(Carry(msg+n2w 8)%w ltac:(unfold seen,fields,YT5;tauto));exact E8|].
split;[unfold Yl;rewrite(Carry(fence+n2w 152)%w ltac:(unfold seen,fields,YT5;tauto));exact E152|].
split;[rewrite WordAt by lia;exact Zero|].
split;[exact(YKr entry after msg(WordAt 32 ltac:(lia))Loc)|].
split;[|split].
2: { intros a W;apply Carry;left;right;exact W. }
2: { intros b len a R C Lo Hi;apply Carry;right;split;[exact Lo|split;[exact Hi|now exists b,len]]. }
refine(conj RowsA(conj Link(conj _(ex_intro _ target(conj Addr TargetQuery))))).
exists sender;split;[rewrite WordAt by lia;exact SenderCell|exact SenderQuery].
Qed.
End Qcxd.
Module Qcxe.
  Import Qzq.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas QT Qdv QcHE Qb3 Qan Qah QQ Qac Qai QJ QaU Q0o Q08 QclJ Qca6 Q7P QkY Qb4Y QY QG QdZ.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Import QclK QAD QcxZ.
Local Opaque evaluate guestAst.
Theorem payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first en packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len) ->YbW bs tx log bo arr floor ->YbC en log ->wrapper_packet_origin start lower(Yh guestFn_process_create_message)en msg packet ->reached QG.entry_call start(Yh guestFn_process_create_message)en ->w2n msg+176<=w2n packet ->Yiv2 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold.
assert(Sub:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->wide b len)by(intros b len B;left;exact(Protect b len B)).
split.
2:{ intros u z value Visit Arg R C Ev Links.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(Yl8(Yh guestFn_process_create_message)en _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Path Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YRg u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
exact(proj2(YigD u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key value(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Path))(Arg key Key)Query Sub Room Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev Links)). }
intros getter z value GAt Arg R ColdG Ev Links.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(YaP _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
assert(FromPacket:wrapper_packet_origin start lower(Yh guestFn_get_account)getter msg packet).
{ destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))). }
destruct(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun _=>False)getter z value key D U P Nib Sponge Bl Arr Floor FromPacket To Ev ltac:(lia)Room(fun _ E=>False_rect _ E)Sub(fun _ E=>False_rect _ E) (Arg key Key)Query R ColdG)as(After&Final&_).
split;[exact After|split;[exact Final|]].
exact(proj2(YiMe _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide getter z value D U P Nib Sponge Bl Floor Arr(wrapper_under_output input ctxt s0 k lower _ _ _ _ D FromPacket)To Ev ltac:(lia)Room Sub(ex_intro _ key(conj(Arg key Key)Query)) (YiMf _(or_intror(or_introl eq_refl))getter lower bs tx msg fence first wide key(path_mapped _ _ _ _ M To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto) (Arg key Key)Query)R Links)).
Qed.
End Qcxe.
Module Qcxf.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbt Qbfw Qas QT QU QC1 Qdv Qmv Qan Qah QaM QQ QcZ Qd7 Qac Qai QbRY Qkm QJ QcTo QcU0 QlZ Qfb Qsv QkY QY QN QG Qaz QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QiM QcaO QclJ QkS QaD Qas QT QU Qdv QcHE Qb3 Qan Qah QQ QcHB Qac Qai QbRY QcHr QJ QaU Qab QcHN QcG QkY QkM Qb4Y QY QG Qaz QdZ QaM Qd7 QcZ QJm Qby.
Import QclD Qclf Qclw QAD QcxZ.
Local Abbreviation body:=(Yh guestFn_increment_nonce).
Theorem marked_nonce_fee input ctxt s0 k lower(entry s t:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbW bs tx log bo arr floor ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->QAD.wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->YbC entry log ->let call:=Yvl(strlit "increment_nonce")[Var Local(strlit "target")]in reached creation_body entry call s ->lower<=clock t ->YhoW s bs tx msg fence first owns ->YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->evaluate(call,s)=(None,t) ->nonce_fee tx log fence s ->nonce_fee tx log fence t.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect(Lo&End&Hi&Tx&Lim)BK KL Origin Root Room Names call At Time((arg&LocalKey&Cell) & (key&extra&Target&Gr&Operand) &Cold)R Ev Fee.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as M.
rewrite Target in Cell;injection Cell as<-.
destruct(Y8p s t _ _ Ev)as(pc&ls&sh&v&fin&Enter&Execute&Shape& ->).
pose proof Enter as(args&Actual&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(w& -> &Addr& ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold Ya in LocalKey;rewrite LocalKey in Actual;injection Actual as<-.
set(en:=set_locals ls(dec_clock s))in*;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet))by(exact(YgR s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Gr(proj2 R)))).
assert(Visit:reached QcZ.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
change(lower<=clock fin)in Time.
assert(Sub:forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->wide b size)by(intros b size B;left;exact(Protect b size B)).
refine(YMl _ _ _ fin(set_locals(locals s)fin)eq_refl _).
refine(Yiux bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide en fin v M Execute(conj Cold(conj Ren(YMl _ _ _ s en eq_refl Fee)))_ Room _ ltac:(lia)_ _).
- apply Sub;right;auto.
- apply Sub;left;right;auto.
- intros u z value GAt Arg(C&Reg&Fees)Run.
pose proof(reached_trans _ _ _ _ _ _ Visit GAt)as Inner.
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as Path.
pose proof(YaP _ _ _ _ GAt)as T;rewrite Execute,Run in T;cbn[snd]in T.
assert(O:QAD.wrapper_packet_origin start lower(Yh guestFn_get_account)u msg packet).
{ destruct Origin as(o&l&ret&V&E&Ex&Cut&N&Hp&Earlier);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj Cut(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Inner))))))). }
destruct(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun _=>False)u z value key D U P Nib Sponge Bl Arr Floor O Path Run ltac:(lia)Room ltac:(intros;contradiction)Sub ltac:(intros;contradiction) (Arg key Addr)Operand Reg C)as(C1&R1&_).
refine(conj C1(conj R1(getter_journal input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide u z value key D U P Nib Sponge Bl Arr Floor _ Path Room Sub BK KL ltac:(lia) (Arg key Addr)Operand Reg Run ltac:(lia)Fees))).
exact O.
- intros u z value CAt Arg(C&Reg&Fees)Run.
pose proof(reached_trans _ _ _ _ _ _ Visit CAt)as Inner.
pose proof(Yl8 creation_body entry _ u log(proj1 Me)ltac:(split;reflexivity)Inner Names)as N.
pose proof(proj1 Reg)as(h&os&fs&warmRows&Ptr&_).
exact(proj2(proj2(commit_journal u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide key value(path_mapped _ _ _ _ Me Inner) (Arg key Addr)Operand Sub Room Lo ltac:(lia)ltac:(lia)ltac:(lia)N Reg(conj(proj1 C) (ex_intro _ h(conj Ptr(YRg u bs tx msg fence first wide fence h(proj1 Reg)Ptr(proj2 C)))))Run Fees))).
Qed.
End Qcxf.
Module Qcxg.
  Import QclO Qzq Qi4 QTx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfL QZ QT Qa4 QU QaG QaM QQ QaH Qdg Qgk Qac Qai Qbr Ql4 Qij QJ QaU Qab Qaj QQt QcG QkY QfF QY QN QG Qby Qcp QyW QcHo QdZ Qan QaD Qb3 Qas QaL QbKo QclU QcHq Qil QcS QJm Qx9 QLN QaE Qap Qig Qaz.
Import alignment.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account).
Import QcbK Qclg Qclh QlZ QcHn QVV QaH QAm Qclb.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import Qclj QAD Qcxc.
Local Example pre_keeps_active:call_global_check(strlit "ev")(enabled(YHB(strlit "ev")))(Yh guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.
  Section Split.
Variable P:T->Prop.
Variable child:word 64.
Hypothesis Frame:forall u v:T,mapped u ->Yj v=Yj u ->P u ->P v.
Hypothesis Suffix:forall raised u v rv,mapped u ->P u ->YF u child ->evaluate(Y4S,u)=(YdZ raised rv,v) ->P v.
Theorem creation_dispatch_entry raised(s t:T)msg key ret:mapped s ->YF s child ->Yan s child 112 msg ->Yl s msg 24=Word(n2w 0) ->Yl s msg 32=Word key ->evaluate(YaN,s)=(YdZ raised ret,t) ->P s -> (forall en fin v,reached YaN s(Yh guestFn_get_pre_state_account)en ->Yj en=Yj s ->Ya en(strlit "addr")key ->evaluate(Yh guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
destruct(Yhps raised _ _ s t child msg ret(reached_root _ _)Ev Link Zero Run)as(arm&end1&To&Name&Fa&Fend&Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:Yl arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>Yl x msg 32)Fa)Key)).
destruct(Yhpt raised _ _ arm end1 msg key ret To(proj1 Ma)Name Ka Body)as(en&fin&v&post&last&At&Addr&EnFrame&Ex&Post&Pf&Tail&Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(YI _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(YI _ _ _ _ Tail Mp)as Ml.
assert(Active:YF post child).
{ unfold YF in*.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(YbU _ _(@Yoh HostMemory.HostMemory _)_ pre_keeps_active en fin _(proj1 Me)Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa))Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf(Read en fin v At(eq_trans EnFrame Fa)Addr Ex(Frame s en M(eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml(eq_trans Fend Last)(Suffix raised post last ret Mp Ppost Active Tail)).
Qed.
End Split.
Import QclD Qcli.
Import QcD QAD Qcxc.
Theorem creation_depth_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (depth finish:S)raised v frame cap:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+59<=w2n tx ->wrapper_packet_origin start lower Ya4 depth msg packet ->reached QG.entry_call start Ya4 depth ->YeK cap(globals depth) ->cap<=w2n(frame+n2w 112)%w ->YH frame ->evaluate(Ya4,depth)=(YdZ raised v,finish) ->lower<=clock finish ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YF depth frame ->Yl depth msg 8=Word fence ->Yl depth fence 152=Word(n2w 0) ->Yl depth msg 24=Word(n2w 0) ->Yy2 depth msg ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->nonce_fee tx log fence depth ->Yav depth ->Yrb depth bs pl rows n bo arr tx log buf msg fence first ->live depth ->transfer_fields depth msg tx fence frame owns -> (forall w q,Yay finish w q ->Yay depth w q) /\ (live finish/\transfer_fields finish msg tx fence frame owns) /\ nonce_fee tx log fence finish/\Yav finish/\Yrb finish bs pl rows n bo arr tx log buf msg fence first/\ (forall i,i+8<=176 ->Yl finish msg i=Yl depth msg i) /\ forall a,Yiv4 tx log owns a ->memory finish a=memory depth a.
Proof.
intros D start live M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Origin Root Order Cap Rec Body Time Room Span Sub Active Env Empty Zero Place BK KL Fees Links Bag Live Fields.
pose proof Fields as(_&Link&_&key&Addr&Query).
destruct(Place key Addr)as(Al&Low).
pose proof(path_mapped _ _ _ _ M Root)as Md.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
set(G:=fun s=>(forall w q,Yay s w q ->Yay depth w q) /\ (live s/\transfer_fields s msg tx fence frame owns) /\ nonce_fee tx log fence s/\Yav s/\Yrb s bs pl rows n bo arr tx log buf msg fence first/\ (forall i,i+8<=176 ->Yl s msg i=Yl depth msg i) /\ forall a,Yiv4 tx log owns a ->memory s a=memory depth a).
assert(Exit:forall a b,Yj b=Yj a ->G a ->G b).
{ intros a b E(Back& (L&F) &Fee&C& (w&kb&X&Bundle) &Keep&Band);split.
{ intros vv q Z;apply Back;exact(Ypm b a vv q Z(f_equal Yx(eq_sym E))(f_equal memaddrs(eq_sym E))(f_equal be(eq_sym E))). }
split.
2:{ split;[exact(YMl _ _ _ a b E Fee)|].
split;[exact(Ycc a b E C)|split].
- exists w,kb,X;exact(YiQx a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LX E Bundle).
- split;intros i Fit;unfold Yl;rewrite(f_equal(@memory _ _)E:memory b=memory a);[exact(Keep i Fit)|exact(Band i Fit)]. }
split.
- exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a b E L).
- exact(Yihq a b bs tx msg fence first frame owns owns(proj1(proj1 L))Prefix(f_equal(@Yx HostMemory.HostMemory)E) (f_equal(@memaddrs 64 HostMemory.HostMemory)E) (f_equal(@be 64 HostMemory.HostMemory)E)F). }
destruct(YSN raised depth finish frame msg fence v(proj1 Md)Active(Ycr depth frame 112 Md Rec ltac:(lia)eq_refl)Link Env Empty Body)as(dispatch&ended&rv&ToBody&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md ToBody)as Ms.
apply(Exit ended finish End).
refine(creation_dispatch_entry G frame(fun u t _=>Exit u t)_ raised dispatch ended msg key rv Ms _ _ _ _ Eval(Exit depth dispatch Frame(conj(fun _ _ Z=>Z)(conj(conj Live Fields)(conj Fees(conj Links(conj Bag(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))))))_).
- intros flag fa fb result MapA(Back& (L&F) &Fee&C&B&Words&Band)Act RunA.
destruct(creation_read_suffix start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns flag fa fb frame result Rec MapA Act RunA Owned Room Prefix L F BL LX ltac:(apply Sub;left;right;auto)Fee C B)as(Rev&Next&Ft&Ct&Bt&Kept&ReadBand).
split;[exact(fun w q Z=>Back w q(Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj(fun i Hi=>eq_trans(Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans(ReadBand i Hi) (Band i Hi))))))).
- exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Frame)Active).
- exact(conj(Ycr dispatch frame 112 Ms Rec ltac:(lia)eq_refl) (eq_trans(f_equal(fun x=>Yl x frame 112)Frame)Link)).
- exact(eq_trans(f_equal(fun x=>Yl x msg 24)Frame)Zero).
- exact(eq_trans(f_equal(fun x=>Yl x msg 32)Frame)Addr).
- intros x fin value Earlier Same Name Read(Back& (L&F) &Fee&C&B&Words&Band).
pose proof(reached_trans _ _ _ _ _ _ ToBody Earlier)as At.
pose proof(YaP _ _ _ _ At)as Cut;rewrite Body,Read in Cut;cbn[snd]in Cut.
assert(Source:wrapper_packet_origin start lower pre x msg packet).
{ destruct Origin as(o&l&ret&V&E&Ex&C0&N&Hp&Earlier0);exists o,l,ret.
exact(conj V(conj E(conj Ex(conj C0(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 At))))))). }
pose proof(creation_read_fee pre(or_intror(or_intror eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x fin value key D U P Nib Sponge Bl Arr Floor(QAD.wrapper_under_output input ctxt s0 k lower pre x msg packet D Source) (reached_trans _ _ _ _ _ _ Root At)Room Sub BK KL LX Name Query(proj1 L)Read ltac:(lia)Fee)as Ft.
destruct(creation_pre_live input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth x fin value key frame cap D M U P Nib Sponge Bl Arr Floor BL LX KeyEnd Source Root At Order Cap Rec Read ltac:(lia)Room Span Sub Name Query Al Low C B L F)as(Rev&Next&Ct&Bt&Kept&ReadBand).
split;[exact(fun w q Z=>Back w q(Rev w q Z))|].
exact(conj Next(conj Ft(conj Ct(conj Bt(conj(fun i Hi=>eq_trans(Kept i Hi) (Words i Hi))(fun i Hi=>eq_trans(ReadBand i Hi) (Band i Hi))))))).
Qed.
End Qcxg.
Module Qcxh.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfZ Qas QT QU QC1 Qdv QcH6 Qb3w Qmv Qan QaM QQ QcZ Qd7 Qac Qai QbRY Qkm QJ QcTo QcU0 QlZ Qfb Qsv QDM QkY QN QG Qaz QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QiM QclJ Qae QaD Qas QT QU Qdv QcHP QcHO Qb3 Qan QQ QcHB Qac Qai QbRY QcHr QJ Qab QcHN QDM QcHH QcG QcHC QkY QG Qaz QdZ QaM Qd7 QcZ QJm Qby Qclw Qclx QclD Qcjy Qcly QAD Qcxf.
Theorem creation_prefix_fee input ctxt s0 k lower(entry s call:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbW bs tx log bo arr floor ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->Ya entry(strlit "msg")msg ->YEr entry bs tx log msg fence first owns ->caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->lower<=clock s ->Yj call=Yj s ->let reg:=fun u=>YbK u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in reg entry ->nonce_fee tx log fence entry ->nonce_fee tx log fence call.
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Included Bounds BK KL Origin Root Room Msg((Storage&Key) &Names&Env&Zero&Loc&Sender)Path Cut Frame reg Init(Fee&St).
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(YhoM entry s msg tx fence Me Msg(proj1 Storage)Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qmv.Yxr creation_body entry _ YfG s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qmv.Yxr creation_body entry _ YfG s _ YfG marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3w.YUE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ Me AtZ)as Mz.
assert(Packet:owns packet(w2n stop-w2n packet))by(apply Included;right;auto).
assert(Rz:YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ pose proof(proj1 Init)as(h&a&b&c&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(YhJ entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Me(conj(proj1 Init)(proj2 Init))Packet Room _ _ _).
- constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(Yhp2 entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Included Mz Rz Key Data Dom Byte Named Execute)as(Cold&NamedKey&KeptKey&Rt&Keep).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(same_journal bs msg tx log fence first owns ltac:(lia)entry z(proj1 Init)ltac:(apply Included;left;right;auto)Data Dom Byte Fee St)as AtZFee.
pose proof(Yivp entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Included Mz Rz Key Data Dom Byte Named Execute AtZFee)as Marked.
refine(YMl _ _ _ s call Frame _).
exact(marked_nonce_fee input ctxt s0 k lower entry marked s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U P Nib Sponge Bl Arr Floor Included(conj Lo(conj End(conj Hi(conj Tx Lim))))BK KL Origin Root Room Names(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Cut(conj NamedKey(conj KeptKey(Cold Storage)))Rt Inc Marked).
Qed.
End Qcxh.
Module Qcxi.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcQY QfZ Qas QT QU QC1 Qdv QcH6 Qb3w Qmv Qan QaM QQ QcZ Qd7 Qac Qai QbRY Qkm QJ QcTo QcU0 QlZ Qfb Qsv QDM QkY QN QG Qcp QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QiM QaD QcaO QcHP Qas QclJ QclK QdZ Qan Qdv QcG Qb3 Qae QkS Qab QfL QclL QAD Qcxe.
Theorem creation_prefix_registered input ctxt s0 k lower(entry s call:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbW bs tx log bo arr floor ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->Ya entry(strlit "msg")msg ->YEr entry bs tx log msg fence first owns ->Yav entry ->caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->lower<=clock s ->Yj call=Yj s ->let reg:=fun u=>YbK u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in reg entry ->reg call/\Yav call.
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Protect Bounds Origin Root Room Msg((Storage&Key) &Names&_)Links Path Cut Frame reg Init.
pose proof(path_mapped _ _ _ _ Map Root)as M.
destruct(YhoM entry s msg tx fence M Msg(proj1 Storage)Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qmv.Yxr creation_body entry _ YfG s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qmv.Yxr creation_body entry _ YfG s _ YfG marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3w.YUE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ M AtZ)as Mz.
assert(Packet:owns packet(w2n stop-w2n packet))by(apply Protect;right;auto).
assert(Rz:reg z).
{ pose proof(proj1 Init)as(h&a&b&c&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(YhJ entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Packet Room _ _ _).
- constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(Yhp2 entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Protect Mz Rz Key Data Dom Byte Named Execute)as(Cold&NamedKey&KeptKey&Rt&Keep).
pose proof(Yigg entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Protect Mz Rz Key Data Dom Byte Named Execute(YJH entry z Data Dom Byte Links))as Lt.
destruct(Yiv3 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns marked s(path_mapped _ _ _ _ M AtMark) (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Cut(conj NamedKey(conj KeptKey(Cold Storage)))Rt Packet Room Lt(payment_nonce_closed input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first entry packet stop owns D U P Nib Sponge Bl Arr Floor Protect Bounds Names Origin Root Room)Inc)as(Rs&Ls).
exact(conj(YgR s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Rs) (Ycc s call Frame Ls)).
Qed.
End Qcxi.
Module Qcxj.
    Import Qceg Qced QcdM Qcjx Qcjt Qh5 QaE Qcji Qcjy QJ Qaj QfF Qcjz Qbr4 Q5T QSR QOt QkM Qck0 QcdH QaH Qcp Qx9 Qas Qck1 Qcks Qckm QdZ Qan Qaz Qcjw QGS Qt5 QSj QVV QJm Qdv QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qab QY QQ QfF Qgk QaH Qavj QkY QaR Qk3 QaD Qb3 Qas Qae QZ Qac Qby QfA Qad Qai Qah QT QN QU QaT Qat Qm6 QcG.
Open Scope N_scope.
Import HostMemory.
Import QbKo QSE QsP QAm Qcje Qag Qo3 Qav.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")YmX Ycq=true.
Proof. vm_compute;reflexivity. Qed.
Import QT.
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
Import QaD Qas QZ QU Qdv Qb3 Qmv Qah QQ Qof QbB QvP Qac Qai QJ QkY QN QG Qaz Qae Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QkM Qag QaR.
Import alignment.
Import HostMemory.
Import QyK QsP Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG Qaf QY Qab QU QbB QvP Qb3r QkM QaD QaR Qb3 Qas Qt5 Qk3 QfA QaQ Qby Qae QJ Qaz QaE QZ Qh5 QaH Qah QQ Qac Qad Qau Qb5.
Open Scope N_scope.
Import Qcho QAm Qcb0 Qxd QSj.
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
Import QaD Qas QZ QU Qdv Qb3 Qmv Qah QQ Qof QbB QvP Qac Qai QJ QkY QN QG Qaz Qae Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QkM Qag QaR.
Import alignment.
Import HostMemory.
Import QyK QsP Qan.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qxd Qb5 QZ Qag QU Qb3 Qk3 QUd QaX QaM QQ Qg6 QqE QbB QJ Qab QaR QN Qae Qby Qbb Qad.
Open Scope N_scope.
Import QaD QacM Qbv QzZ Qm6 Qby Qad Qae.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL Qaj QbB QY QaM QQ QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QcZ QBz Qaf Qgk QY Qah Qai QaH QgE QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import Qof QaX QZ QMq Qa4 Qac Qavj.
Local Opaque evaluate Yi.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Local Opaque Yi guestAst evaluate.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaH QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QgE QbX QaM Qaj QcZ Qd7 QaI.
Local Opaque Yi guestAst evaluate.
Import QaD QaH Qai.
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
Import QG QQ Qaj.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import QZ Qan.
Import alignment.
Import Qof QfF Qgk Qm6.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5r QiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qaj.
Import asm.
Import QU QiB.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QiB QaH.
Import QbX.
Import Qg6.
Import Qm6.
Import QBz Qbv Q59.
Import Q5r Qby QaD Qaz QN QT QJ Qaf Qag QbB QU QG Qaj QQ QY QaX Qae Qad Qac Qah QaT QZ Qan QaI Qab Qat QMq Qd7 Qof Q7e QfF Qgk Qa4 Qas QgE QqE Qb2.
Import ffi.
Import QbB.
Import QY QaX Qae Qad Qah QaT QZ.
Import Qab Qaz Qat.
Import QKL QNI.
Import Qag QQ Qac Qan Qas.
Import Qav QaH QiB QgE QbX QaM Qaj QcZ Qd7 QN QT QJ Qaf QU QG Qb1H QcD7 QaI.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG Qaj.
Import asm.
Import QU QgE Qaf.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX Qd7 QfF.
Import extra.
Import option.
Import list.
Import Qg6.
Import Qai QZ Qof Qgk Qm6.
Import QBz Qbv Q59.
Import Qd7 Q5r QY.
Open Scope N_scope.
Local Opaque guestAst Yi.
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
Import QkY QaD Qt5 QbB Qr5 QG QJ QQ QY Qah QaI Qai QU Qad Qab QZ Qh5 Qas Qac QaE Qaz QN QT Qaf Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qd7 Qg6 QaX QkY QJ Qaf.
Open Scope N_scope.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import QT Qai QJ QY QN QG.
Import words.
Import Qby QaD QaH QcZ Qaz Qai.
Import QN QT QJ Qaf QaM Qag Qdc QbB QU ProtectedGlobal Qav.
Import QG Qaj QQ QY QaX Qae Qad Qac Qah QaT QZ Qan QhI QaI QbY Qab Qat QfS QaE Qa9 Qau QbX QMq Qd7 Qof Q7e QfF Qgk Qm6 QxH Qbk Qa4 Qap.
Import Qee.
Import option.
Import QbM QaQ Qb3 Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB QgE Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QnL QgM QzZ QBz Qbv Qbb Qww Q59 QacM.
Import QUk Qb2 QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL QaD Qas QZ QQf QMq Qav Qbk QaE Qau Qat Qo3 Qaz Qby QcD Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qan Qab QbX Qd7.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import Qaz Qd7 QaI QNI QYN Qb1F QaD QZ Qm6 Qbk QQ QaH Qgk Qof Qac QJ Qab Qaj QfF QY QN Qae Qby.
Import Base.
Import Qas QZ Qm6 Qan Qbk QaM Qgk Qof Qaf QfF Qat Qaz Qbb Qad QU Qby QiB QcYc QcYd QaD QT Qah QQ QaH Qac Qai QJ Qab QY QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import QZg Qcoi QNI QdO Qb5 QlO.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH QaD Q8h Qas Qdv Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Qcp Q0O QnZ Qb3 QdZ Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qoi QnK QhK QhO QcZT QqH QcD QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QaE Qaz.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ.
Import Qpy Qtj Qbb QcZ Qbk Qb2 QIZ Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2 QgE.
Import Qaj.
Import QgM.
Import ProtectedGlobal Qa4.
Import QaM Qan Qah Qlc QCF Quj Qag QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qaf Qav QG2 QHj QG QaH QT QU Qap QN QQ QZ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee Qbv QR7.
Import Qad Qae QaR Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD Qd7 QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw QgE Qww.
Import QP5 QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo Quw.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qbb Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import QbB Qai Qow QOD Qha QhA Qkb QzZ QnL QcZ Qah QfF Qof QUk QgM QbX Qr7 Qhl Qa9 Qau Qef.
Import QcZW Qan Qbsv.
Import Qbsg Qbh0 Q9a QbjE Qb5 QbS4 QPW Qa2 Q9o QAJ Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Qb2 Q9b Q7X Qaz Qcp QhV QaT Qk2 Qdx QpI QSu QyS QaE QnT Qas Qb5y Q9X Qbv Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import Qa4 RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ QZ Qgk QaH QJ Qaf Qa3 QaP Qab QU QaD.
Import Qap FrameIterationWork Qaj.
Import QY QeG Q8o Qag Qcs Qjc QcG QaR Qby Qae Qad Q2V QRp QcK Qac Qbk.
Import QRp.
Import QUo Qlc.
Import RunInvCont.
Import Qdc QLM QhA QaI QnL QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QLq QqE QMj QfS Qaz QLA QFD QdO QEC QMa QaM QhI QbY Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QgE QcZ Qg6 QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qan Qwr QD2 Qb2 QbB QME QaE QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QaD Qb3 QaR QEH Qau.
Import QiN QTA QaT QjJ QRY QnT QSu QcK Qdx Qby.
Import Qa4 QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD Qav.
Import Qef.
Import Q7l Qbk Qae QbRy Qac Qd7 Qah Qag QU.
Import QPP QQh Qow Quj QbX QCu Qaj.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb Qaf QaMp QAJ QQ Qbb QCJ Qcs QzL Qbv QbLt QcZX Qbu Qup Qap Qad Qvj.
Import QZ Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG QkV.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qaf Qng Qpd Qgs QaI Qaz QaE QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qkh QZ Qab Qac QfW Qfp Ql5 Qae Qan Qa2 QoP Qbp QaP Qjv Qah QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QZ Qgr Qsm QaM Qgs QoX Qae QmN QcIP Qbb QS7 QDM QkV Qh5.
Import Q5d Q6K QUh QcoA QcoB QrQ QcoD QcoE.
Import QaD Qas Qb2 QU Qdv Qan FrameIterationWork Qa3 QaP QQ QaH Qai Qaj Qqt QhK Qn6 QqK Qi4 QcG QaR QN QG Qaz Qcp.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne QdZ Qh4 Qb3 QfI QcU5 QpB Qcs QJ QrG Qoo Qlp Qol.
Import BBCopy QaI.
Import QY Qab QoF QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QaE QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6.
Import panSem.
Import Qyp QfI QcG Q7Y QWZ QaH.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB QbY QT Qag QU QJc QqO QuY Qan Qah QaI QcII QQ Qac Qai Qaf QJ Qab QXX QY QN QG Qaz QcIL QcIP Q6K Q1J QKn Qc3y QkV QZ Qh5 Q5d QUh QDm.
Import panSem.
Import Qcpk Qcpl.
Import panSem.
Import panSem.
Import QeN QYj QBZ QKV QV6 Qef QYk Qy0 Qaj QXB QUI QaM Qdc QbB ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO Qb5 QiF Qbb Qnj Qha QgV Qkb QiP.
Import Qaz.
Import Qah.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QbY Qac QaI QdO Qab QaQ QT Qag QU Qan QQ Qaf QJ QN QED Qat Qau QiN QaE QZ Qas QG QY Qae Qai QaT Qav Qad Qo3 QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj QcD Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH QfA QKn Qcpr QXq QPz QcqK Qsj.
Import panSem.
Import Qq2 Q7r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q5P.
Import Q9C Qhv QSB QTd QbY.
Local Opaque evaluate.
Import QTi Q5d QkV QyK Qh5.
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
Import Qah QcIQ QQ Qai QJ QN QG QaT QkV Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qby QaD QaH QcZ Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QbB QU ProtectedGlobal Qav.
Import Parameters.
Import QG Qaj QQ QY QaX Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT.
Import lemmas.
Import QZ Qan QhI QaI QbY Qab Qat QfS QaE Qa9 Qau.
Import alignment.
Import QbX QMq Qd7 Qof Q7e QfF Qgk Qm6 QxH Qbk Qa4 Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qb3 Q9v Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB QgE Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QnL QgM QzZ QBz Qbv Qbb Qww Q59 QacM.
Import QUk Qb2 QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import QaD Qas QZ QQf QMq Qav Qbk QaE Qau Qat Qo3 Qaz Qby QcD Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qan Qab QbX Qd7.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import Qaz.
Import QbX Qd7 Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qan Qab QaI QNI QYN Qb1F.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 YpR YhO=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)Yf3=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb5 QlT Qxd Qcp.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QAD Q4D QcvR QcIQ QkV.
Open Scope N_scope.
Import QT8 Qb2 Q59.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qcwp QclL QclM QclN Qcly QclD Qcen QcmN Qcm1 QSE QcZ QDM QTx QJm QLN Qclf QZg.
Import QWG.
  Import QAD QcxU Qcxc Qcxd Qcxf Qcxg Qcxh Qcxi.
Definition YAI(start:S)lower(bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (p:S)child:=QAD.wrapper_packet_origin start lower YaA p msg packet/\ (forall q z,reached YaA p q z ->YbC z log) /\ (opened_child_layout p child/\Yl p child 112=Word msg/\YdH p child msg/\Ybi p child msg/\Ya p(strlit "msg")msg/\Ya p(strlit "child")child) /\ ((Y7 p bs tx msg fence first owns/\YnC p bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)) /\ Yow p bs pl rows n bo arr tx log buf msg fence first/\process_cache_exit start p bs arr tx msg fence first packet) /\ transfer_fields p msg tx fence child owns/\ (Yl p msg 8=Word fence/\Yl p fence 152=Word(n2w 0) /\Yl p msg 24=Word(n2w 0) /\Yy2 p msg) /\ nonce_fee tx log fence p/\Yrb p bs pl rows n bo arr tx log buf msg fence first.
Theorem YjNd input ctxt s0 k cut(c w o t:S)lw ls rt child bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(base:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->base b size) ->YbW bs tx log bo arr floor ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->QAD.wrapper_packet_origin start cut QcZ.creation_body c msg packet ->reached QG.entry_call start QcZ.creation_body c ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Ya c(strlit "msg")msg ->YEr c bs tx log msg fence first base ->Yav c ->nonce_fee tx log fence c ->Yrb c bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start c bs arr tx msg fence first packet ->YbK c bs pl rows n bo arr tx log buf ws dir floor msg fence first base packet(w2n stop-w2n packet) ->caller_path(Ypy(strlit "process_message"))YfG w QcZ.creation_body c ->let en:=set_locals lw(dec_clock w)in reached YfG w Ycq en ->Ya en(strlit "msg")msg ->reached QG.entry_call start root_open o ->Yx o=Yx en ->Ya o(strlit "msg")msg ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->let p:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)in reached Ycq en YaA p ->cut+1<=clock p ->exists wide:word 64->N->Prop,(forall b len,base b len ->wide b len) /\ YAI start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p child/\ (forall v q,Yay p v q ->Yay c v q) /\ (forall a,YD msg 176 a ->memory p a=memory c a) /\ (forall b len a,base b len ->YD b len a ->w2n log+YP<=w2n a ->w2n a+8<=w2n packet ->memory p a=memory c a).
Proof.
intros D start U P Nib SpPl PlBs Protect Geo BSKey KeyLog Src Root Room Span Name J0 Ln FeeC Bag Before Reg AtBind en WP Men Ro MO Mo Ent Run p EP Time0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof(Yas _ _ _ _ WP)as Tw.
pose proof(Yas _ _ _ _ EP)as Tp.
assert(SiteTime:cut<=clock w)by(change(clock en)with(clock w-1)in*;lia).
assert(Ren:reached QG.entry_call start Ycq en)by exact(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ AtBind)WP)).
destruct(creation_prefix_registered input ctxt s0 k cut c w en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)Protect Geo Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg)as(InitEn&LinksEn).
destruct(creation_prefix_caches input ctxt s0 k cut c w en msg packet bs pl rows n bo arr tx log buf fence first base stop D U P Src Name J0 Ln BsLog ltac:(lia)ltac:(lia)ltac:(lia)AtBind SiteTime eq_refl Bag(proj1 InitEn) (Protect _ _(or_intror(conj eq_refl eq_refl)))Span Before)as(BagEn&ColdEn&PlacedEn&PrefixBack).
pose proof(creation_prefix_fee input ctxt s0 k cut c w en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)Protect Geo BSKey KeyLog Src Root Room Name J0 AtBind SiteTime eq_refl Reg FeeC)as FeeEn.
pose proof(proj1 InitEn)as(top&_&_&_&HpStop&Align&Max&BsTx&TxFence&FenceMsg&MsgFirst&TopFirst&_).
  assert(MsgLow:w2n msg+176<=scratchStart).
{ change(w2n Yy)with scratchStart in Max;lia. }
assert(U1:YC QG.entry_call start(cut+1))by(intros pp a f args b ls0 sh Pair R Here Enter Cut Aren;exact(U pp a f args b ls0 sh Pair R Here Enter ltac:(lia)Aren)).
assert(P1:YB QG.entry_call start(cut+1))by(intros tag a sp0 fp0 R Cut;exact(P tag a sp0 fp0 R ltac:(lia))).
assert(Tt:cut<=clock t)by(change(cut+1<=clock t)in Time0;lia).
destruct(Y3K input ctxt s0 k o ls rt t child cut D U1 P1 Ro Ent Run Tt)as(Captured&Lay).
destruct(YRZ input ctxt s0 k o ls rt t child cut D U1 P1 Ro Ent Run Tt msg Mo MsgLow)as(Link&HeapT).
pose proof(path_mapped _ _ _ _ M Ro)as Mobs.
pose proof(reached_trans _ _ _ _ _ _ Ren EP)as Rp.
pose proof(path_mapped _ _ _ _ M Ren)as Mn;pose proof(path_mapped _ _ _ _ M Rp)as Ma.
assert(OpenKeys:forall key0,List.In key0 Y8c ->FLOOKUP(globals p)key0=FLOOKUP(globals en)key0).
{ intros key0 I;pose proof opening_catalog_names_kept_jstor as Checks;rewrite forallb_forall in Checks;specialize(Checks key0 I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[_ Open].
change(FLOOKUP(globals t)key0=FLOOKUP(globals en)key0);rewrite(YbU key0 _(YbM key0 10)Yf3 Open(set_locals ls(dec_clock o))t _(proj1 Mobs)Run).
change(FLOOKUP(globals o)key0=FLOOKUP(globals en)key0);now rewrite(f_equal snd MO:globals o=globals en). }
assert(Words:forall a,w2n a<scratchStart ->memory p a=memory en a).
{ intros a La;change(memory t a=memory en a);rewrite HeapT by exact La;exact(f_equal(fun m=>m a)(f_equal fst MO:memory o=memory en)). }
assert(HF:table_heap_frame en p top top).
{ constructor;try assumption;try lia.
- unfold Yn;rewrite OpenKeys;[exact HpStop|cbn;tauto].
- apply OpenKeys;cbn;tauto.
- apply OpenKeys;cbn;tauto.
- exact(YbH _ _ _ _ EP).
- exact(reached_byte_order _ _ _ _ EP).
- intros a La;apply Words;change(w2n Yy)with scratchStart in Max;lia. }
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mn)open_process_keeps_cache_pointer EP))as WsAfter.
destruct(packet_cache_open start en p top top bs pl rows n bo arr tx log buf msg fence first packet HF WsAfter ColdEn PlacedEn)as(ColdP&Current).
assert(Handles:YdH p child msg).
{ pose proof(Yfnl en bs tx msg fence first base(proj1 InitEn))as Hs.
destruct(Hs 152(or_introl eq_refl))as(tab&Addr&FitTab).
pose proof(f_equal fst MO:memory o=memory en)as Mem.
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory o)msg i)+32<=scratchStart).
{ intros i I;destruct(Hs i I)as(q&Slot&Fit);unfold load_table;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl o msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
exact(Yd7E input ctxt s0 k o ls rt t child cut D U1 P1 Ro Ent Run Tt msg tab MsgLow Mo Slot Tabs). }
assert(Linked:Ybi p child msg).
{ pose proof(Yfnl en bs tx msg fence first base(proj1 InitEn))as Hs.
destruct(Hs 152(or_introl eq_refl))as(tab&Addr&FitTab).
pose proof(f_equal fst MO:memory o=memory en)as Mem.
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory o)msg i)+32<=scratchStart).
{ intros i I;destruct(Hs i I)as(q&Slot&Fit);unfold load_table;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl o msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
destruct(YdDd input ctxt s0 k o ls rt t child cut D U1 P1 Ro Ent Run Tt msg tab MsgLow Mo Slot Tabs)as((tb&_&H168&H152) &L176&_&_).
split;[|exact L176].
change(theWord(Yl t child 168)=theWord(Yl t msg 152));now rewrite H168,H152. }
destruct(creation_transfer_origin input ctxt s0 k cut c w en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)Protect Geo Src Root Room Name J0 Ln AtBind SiteTime eq_refl Reg p top child HF Link)as(wide&Inc&Group&Env&Empty0&Zero0&Placement&Transfer&MsgKeep&ReadKeep).
exists wide;split;[exact Inc|split;[|split;[|exact(conj MsgKeep ReadKeep)]]].
- split.
{ destruct Src as(site&el&ret0&V&E&R&C&N&Hp&J).
exists site,el,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J(reached_trans _ _ _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ AtBind)(reached_trans _ _ _ _ _ _ WP EP))))))))). }
split.
{ intros q z R;pose proof J0 as(_&Nm&_).
exact(Yl8 QcZ.creation_body c q z log(YN _ _(proj1 M)_ _ Root)ltac:(split;reflexivity) (reached_trans _ _ _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ AtBind)(reached_trans _ _ _ _ _ _ WP(reached_trans _ _ _ _ _ _ EP R)))Nm). }
split;[exact(conj Lay(conj Link(conj Handles(conj Linked(conj Mo eq_refl)))))|].
split.
{ split;[split;[exact Group|]|exact(conj ColdP Current)].
refine(proj2(YhJ en p bs pl rows n bo arr tx log buf ws dir floor msg fence first base packet _ top top Mn InitEn(Protect _ _(or_intror(conj eq_refl eq_refl)))Room HF _ _));apply OpenKeys;cbn;tauto. }
split;[exact Transfer|split;[exact(conj Env(conj Empty0(conj Zero0 Placement)))|split]].
+refine(Qclf.fee_rows_growth en p bs tx log msg fence first base top top(proj1 InitEn)_ HF ltac:(lia)_ FeeEn).
*apply Protect;left;right;auto.
*apply OpenKeys;unfold Y8c;cbn;tauto.
+destruct BagEn as(world&kb&X&Old);exists world,kb,X.
destruct HF as[Ptr0 Ptr1 Align0 Span0 _ _ Dom Byte Older].
refine(YiSM en p top top bs pl rows n bo arr tx log buf msg fence first world kb X Ptr0 Ptr1 Align0 Span0 Dom Byte _ BsLog ltac:(lia) (fun a _=>Older a)Old).
intros g[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];try exact WsAfter;apply OpenKeys;cbn;tauto.
- intros v q Z;apply PrefixBack.
destruct ColdEn as(world&item&_&Place&L0&_).
exact(Yivr en p bs top top world item HF ltac:(lia)WsAfter L0 Place v q Z).
Qed.
End Qcxj.
Module Qcxk.
  Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH QGS QJ QJm Qx9 QSb.
Import QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH Qgk QAi QJ Qab QQt QcG QkY QfF QaR QN Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import QcxO QcxL QZF Qe9 Qla QlT QnJ QcG QeB QlO Qat.
  Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YXw(s:T)bs tx msg fence first(small large:word 64->N->Prop):Y7 s bs tx msg fence first large ->(forall b len,small b len ->large b len) ->Y7 s bs tx msg fence first small.
Proof.
intros(hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa& (Items&Pairs) &ND&Lim)Sub.
exists hp,os,fs,ws;refine(conj H(conj A(conj Hi(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tr(conj Wa(conj(conj _ Pairs)(conj ND _))))))))))))))).
- intros r I;destruct(Items r I)as(Ready&Away);split;[exact Ready|intros b len c k Own;exact(Away b len c k(Sub b len Own))].
- intros b len Own;exact(Lim b len(Sub b len Own)).
Qed.
Lemma Y3Q(s:T)bs tx msg fence first(one two:word 64->N->Prop):Y7 s bs tx msg fence first one ->Y7 s bs tx msg fence first two ->Y7 s bs tx msg fence first(fun b len=>one b len \/two b len).
Proof.
intros(hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa& (Items&Pairs) &ND&Lim)Two.
exists hp,os,fs,ws;refine(conj H(conj A(conj Hi(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tr(conj Wa(conj(conj _ Pairs)(conj ND _))))))))))))))).
- intros r I;destruct(Items r I)as(Ready&Away);split;[exact Ready|].
intros b len c k[Own|Own]Seg;[exact(Away b len c k Own Seg)|].
exact(YjNU s bs tx msg fence first two Two hp os fs ws H Bl Tr Wa r I Ready b len c k Own Seg).
- intros b len[Own|Own];[exact(Lim b len Own)|].
destruct Two as(h2& ? & ? & ? &H2&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Lim2).
pose proof(eq_trans(eq_sym H)H2)as E;injection E as<-;exact(Lim2 b len Own).
Qed.
Theorem YjNe(area:word 64->N->Prop)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(s:T):YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Ydp s dir(Yc0 area tx) ->YbF s msg ->w2n arr+128<=floor ->exists extra parts records zones index,Y7 s bs tx msg fence first(fun b len=>owns b len \/extra b len) /\ Yr9 s dir(w2n tx)parts records zones index/\ forall b len,frozen_piece s dir parts records zones index b len ->extra b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx/\area b len.
Proof.
intros Reg(h2&more&others&zs&DirB&PB&IB&_)Warm Floor.
assert(Limit:YAP s dir(w2n tx)).
{ exists h2,more,others,zs;split;[exact DirB|split].
- intros b len P;exact(proj1(PB b len P)).
- intros item Name Ready b len I;exact(proj1(IB item Name Ready b len I)). }
destruct(YiO8 s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Reg Limit Warm Floor)as(hp&parts&records&zones&index&Hp&_& (h1&DirA& (PA&IA) &Name&Ready) &Own&Span).
assert(h1=hp)by(pose proof(proj1 DirA)as A;unfold Yn in A,Hp;rewrite Hp in A;now injection A);subst h1.
assert(h2=hp)by(pose proof(proj1 DirB)as A;unfold Yn in A,Hp;rewrite Hp in A;now injection A);subst h2.
pose proof(YhaF s hp dir parts records zones more others zs DirA DirB)as Meet.
set(rs:=fun v=>records v/\others v)in*.
assert(ToA:forall b len,YeW s hp dir parts rs zones b len ->YeW s hp dir parts records zones b len).
{ intros b len P;destruct P as[J|[([A _] &L)|(ad&k& [A _] &V&L)]];[now left|right;left;auto|right;right;exists ad,k;auto]. }
assert(ToB:forall b len,YeW s hp dir parts rs zones b len ->YeW s hp dir more others zs b len).
{ intros b len P.
apply(YxF s s hp hp dir more parts others zs DirB(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] &L)|(ad&k& [_ A] &V&L)]];[now left|right;left;auto|right;right;exists ad,k;auto]. }
exists(fun b len=>YeW s hp dir parts records zones b len \/YV index b len),parts,rs,zones,index.
split;[exact Own|split].
- exists hp;split;[exact Meet|split;[split|split;[exact Name|exact Ready]]].
+intros b len P;exact(PA b len(ToA b len P)).
+exact IA.
- intros b len(h&Ph&Piece).
assert(h=hp)by(unfold Yn in Ph,Hp;rewrite Hp in Ph;now injection Ph);subst h.
destruct Piece as[P|P].
+destruct(Span b len(or_introl(ToA b len P)))as(L&H).
exact(conj(or_introl(ToA b len P))(conj L(conj H(proj2(PB b len(ToB b len P)))))).
+destruct(Span b len(or_intror P))as(L&H).
exact(conj(or_intror P)(conj L(conj H(proj2(IB index Name Ready b len P))))).
Qed.
End Qcxk.
Module Qcxl.
    Import Qceg Qced QcdM Qcjx Qbz Qcjt Qh5 QaE Qcji Qcjy QJ Qaj QfF Qcjz QchB QfL QTI Q5T QSR QOt QkM Qck0 QcdH QaH Qcp Qx9 Qas Qck1 Qgn Qcks Qckm QdZ Qan Qaz Qcjw QGS Qt5 QSj QVV QJm Qdv QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qaf QJ Qab QY QQ QfF Qgk Qa5 QaH QkY QkS QaD Qb3 Qas QhN Qae QZ Qac Qaa Qby QfA Qad Qai Qah QT QN QU QaT Qat QcG.
Open Scope N_scope.
Import HostMemory.
Import QbKo QSE QsP QAm Qcje Qag Qav.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")YmX Ycq=true.
Proof. vm_compute;reflexivity. Qed.
Import QT.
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
Import QaD Qas QZ QU Qdv Qb3 Qmv Qah QQ QPu QbB QvP QTN QRK Qac Qai QJ Q0g QIr QhN QkY Qdw Qa5 QN QG Qaz Qae Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZQ QkM Qag.
Import alignment.
Import HostMemory.
Import QyK QsP QU9 Qan.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG Qaf QY Qab QU QbB QvP Qb3r QkM QaD Qdw Qb3 Qas Qt5 QfA QaQ Qby Qae QJ Qaz QaE QZ Qh5 QaH QhN Qaa Qbz Qah Qa5 QQ Qac Qad QkS Qau Qb5.
Open Scope N_scope.
Import Qcho QAm Qcb0 QcbJ Qxd QSj.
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
Import QaD Qas QZ QU Qdv Qb3 Qmv Qah QQ QPu QbB QvP QTN QRK Qac Qai QJ Q0g QIr QhN QkY Qdw Qa5 QN QG Qaz Qae Qh5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZQ QkM Qag.
Import alignment.
Import HostMemory.
Import QyK QsP QU9 Qan.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qxd Qb5 QZ Qag QU Qb3 QUd QaX QaM QQ Qg6 QqE QbB QyH QJ Qab Qdw QN Qae Qby Qbb Qad Qvl QER QZ6 Qb3m.
Open Scope N_scope.
Import QaD Qbv QzZ Qby Qad Qaa Qae.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa5 QnL Qaj QbB QY QaM QQ QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QbX Qap QcZ QBz Qaf Qgk QY Qah Qai QaH QfF Qab.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QyH QaX QZ QMq Qa4 Qac.
Local Opaque evaluate Yi.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Local Opaque Yi guestAst evaluate.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaH QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QbX QaM Qaj QcZ Qa5 QaI.
Local Opaque Yi guestAst evaluate.
Import QaD QaH Qai.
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
Import QG QQ Qaj.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import QZ Qan.
Import alignment.
Import QfF Qgk.
Import extra.
Import option.
Import asm.
Import list.
Import alist.
Import Q5r QiB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qaj.
Import asm.
Import QU QiB.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QiB QaH.
Import QbX.
Import Qg6.
Import QBz Qbv.
Import Q5r Qaa Qby QaD Qaz QN QT QJ Qaf Qag QbB QU QG Qaj QQ QY Qbw QaX Qa5 Qae Qad Qac Qah QaT QZ Qan QaI Qb8 Qab Qat QMq QfF Qgk Qa4 Qas QqE QyH Qvl.
Import ffi.
Import QbB.
Import QY Qbw QaX Qae Qad Qah QaT QZ.
Import Qb8 Qab Qaz Qat.
Import QKL QNI.
Import Qag QQ Qac Qan Qas.
Import Qav QaH QiB QbX QaM Qaj QcZ Qa5 QN QT QJ Qaf QU QG Qb1H QcD7 QaI.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaH QG Qaj.
Import asm.
Import QU Qaf.
Import Parameters.
Import QaX Qa5.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbX QfF.
Import extra.
Import option.
Import list.
Import Qg6.
Import Qai QZ Qgk.
Import QBz Qbv.
Import Q5r QY.
Open Scope N_scope.
Local Opaque guestAst Yi.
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
Import QkY QaD Qdw Qt5 QbB Qr5 QG QJ QQ QY Qah QaI Qai QU Qad Qab QZ Qh5 Qas Qaa Qac QaE Qa5 Qaz QN QT Qaf QhN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qg6 QaX QRK QkY QJ Qaf.
Open Scope N_scope.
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
Import extra.
Import Parameters.
Import SourceSemantics.
Import alignment.
Import Qb8 QT Qai QJ QY QN QG QkP.
Import words.
Import QkP Qby QaD QaH QcZ Qaz Qai Qaa.
Import QN QT QJ Qaf QaM Qag Qdc QbB QU QaS ProtectedGlobal Qbz Qav.
Import QG Qaj QQ QY Qbw QaX Qa5 Qae Qad Qac Qah QaT QZ Qan QhI QaI QbY Qb8 Qab Qat QfS QaE Qa9 Qau QbX QMq QfF Qgk QxH Qbk Qa4 Qap.
Import Qee.
Import option.
Import QbM QaQ Qdw Qb3 Q9v QZ6 Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QnL QgM QzZ QBz Qbv Qbb Qww.
Import QyH QUk Qvl QHu QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL QaD Qas QZ QQf QMq Qbw Qav Qbk QaE Qau Qat Qaz Qby QcD Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qan Qab QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbX QU QaX.
Import Qaz QaI QNI QYN Qb1F QaD QZ Qbk QQ QaH Qgk Qac QJ Qab Qaj Qdw QfF QY QN Qae Qby.
Import Base.
Import Qas QZ Qan Qbk QaM Qgk Qaf QfF Qat Qaz Qbb Qad QU Qby QiB QcYc QcYd QaD QT Qaa Qah QQ QaH Qac Qai QJ Qab Qdw QY QN QG Qae.
Import HostMemory.
Import pan_commonProps.
Import Qdw QZg Qcoi QNI QdO Qb5 QlO QkP.
Import Qceo Qcep Qne QiV Qq1 QoF QqG Qoz Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QaS QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj QpH QmH QaD Q8h Qas Qdv Qn8 Q1a Qlj QgQ Qh4 QcJ Qi4 QcG QfF Qgn Qcp Q0O QnZ Qb3 QdZ Qcfk Qe9 Qcd4 Qcd1 Qcd2 Qcd3 QeB QnJ Qcd6 Qcfl Qlp.
Import QcWv Q60 QfI QcXB Qau Qcft Qcfs Qcg1 Qcg9 QcgG QJK QcYI Qol Qoo QcYv Q7R QlT Qla Qoi QnK QhK QhO QcZT QqH QcD QmO QYX QcYH Q7Y.
Import Qx4 Qwz QiB.
Import QmD.
Import QaE Qaz Qbz.
Import QbES QbBM QbBJ QbBL.
Import Qil SiteTracker.
Import Qdx Q8R QbR5 QQi.
Import Qf9 QZE Q8x QbBr QbBs QbBu QbBz QBR Qk2 QaQ Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QjF QiK.
Import QbF.
Import QEx QwK QPT.
Import Qkz.
Import QAa Q4J.
Import Qj5 Qgr.
Import Q17 Qgk Q0u QcK QHK QyN Q8y.
Import QeG QdH QoT.
Import QtL QF7 Qcs QPW QAJ QoL.
Import Qpy Qa5 Qbb QcZ Qbk Qat Qa9.
Import QMs QKr QCO.
Import Qbp.
Import Qac QmN Qsx Qhj QbY Qem QSF Qww QAw QaP Qf0 Qa2.
Import Qaj.
Import QgM.
Import ProtectedGlobal Qa4.
Import QaM Qan Qah Qlc QCF Quj Qag QAR QaI Qa3 QCl QCy QDk QkO QbX QtK QmZ.
Import MessageFields.
Import QIY.
Import Qaf Qav QG2 QHj QG Qb8 QaH QT QU Qaa Qap QN QQ QZ Qum QbM QiZ Qab.
Import FrameIterationWork.
Import QJ QY Qai Qee Qbv QR7 Qvr.
Import Qad Qae Qby QV0 Qvj Qgp Qbu QBh Qbe Qa7.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QfW QXc.
Import Qar1 Qx4.
Import Qlc QhD Qbw QaX QaI QgV.
Import QIY.
Import Q4G.
Import QAw Qww.
Import QP5 QaS QnC.
Import QEx QwK Qgp Qvj Q8G.
Import Qkz QP2 QF4 QUo Quw.
Import QA1 QbOs Qbgz Qbse Qbst.
Import Q2X QE1 QRk QbRq Qbb QfY Qsm Qbp QiV QoX QgQ Qee Qbu.
Import BBCopy.
Import Qat Qfp.
Import BBPc Q5Q QUa QXY.
Import Qwa.
Import QbB Qai Qow QOD Qha QhA Qkb QzZ QnL QcZ Qah QfF Qvl QUk QgM QbX Qr7 Qhl Qa9 Qau Qef.
Import QcZW Qan Qbsv.
Import Qbsg Qbh0 Q9a QbjE Qb5 QbS4 QPW Qa2 Q9o QAJ QoL Qbsu Qbsh QcX0 Qbh1 QcQv QbF Qup Q9b Q7X Qaz Qcp QhV QaT Qk2 Qdx QpI QSu QyS QaE QnT Qas Qb5y Q9X Qbv Q9y Qb5z Qb60 QaM Q6Z QtL QDq.
Import Qdw ProtectedGlobal.
Import Qa4 RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ QZ Qgk QaH QJ Qaf Qa3 QaP Qab QU QaD.
Import Qap Qaa FrameIterationWork Qaj.
Import QY QeG Qag Qcs Qjc QcG QkS Qby Qae Qad Q2V QRp QcK Qac Qbk.
Import QRp.
Import QUo Qlc QaS.
Import Qdw.
Import RunInvCont.
Import Qdc QLM QhA QaI QnL QgV QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ.
Import QBf LowCells QKU.
Import QER QLq QqE QMj QfS Qaz QLA QFD QeB QdO QEC QMa QaM Qa5 QhI QbY Qb8 Qa9 QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QcZ Qg6 QyH Qvl QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import QBR QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf Qke.
Import Qkm.
Import Qan Qwr QD2 QbB QME Qbz QaE QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat QaD Qb3 QEH Qau.
Import QiN QTA QaT QjJ QRY QnT QSu QcK Qdx Qby.
Import Qa4 QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD Qav.
Import Qef.
Import Q7l Qbk Qae QbRy Qac Qbw Qah Qag QU.
Import QPP QQh Qow Quj QbX QCu Qaj.
Import QtL Qkz QVW QF7 Qadj Qab QeG QaX QT Qqb Qaf QaMp QAJ QQ Qbb QCJ Qcs QzL Qbv QbLt QcZX Qaa Qbu Qup Qap Qad Qvj.
Import QZ Qgp FrameIterationWork Qa3 Qbp QaP QaH QJ Qa2.
Import QoJ Q2X QAv Qai QY QN Qgs QG QkV.
Import Qag Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qaf Qng Qpd Qgs QaI Qaz QaE QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QY Qiq QmW Qkh QZ Qaa Qab Qac QfW Qfp Ql5 Qae Qan QfY Qa2 QoP Qbp QaP Qjv Qah QQ Qai QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Parameters SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qb8 QZ Qgr Qsm QaM QnE Qgs QoX Qae QmN QcIP Qbb QS7 QDM QkV Qa5 Qh5.
Import Q5d Q6K QUh QcoA QcoB QrQ QcoD QcoE.
Import QaD Qas QU Qdv Qan FrameIterationWork Qa3 QaP QQ QaH Qai Qaj Qqt QhK Qn6 QqK Qi4 QcG QN Qgn QG Qaz Qcp.
Import QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs QcJ Q1a Qlj QnZ QcSW Q0O Qne QdZ Qh4 Qb3 QfI QcU5 QpB Qcs QJ QrG Qoo Qe9 Qlp Qol.
Import BBCopy QaI.
Import QY Qab QoF QqC Qn8 Qad Qah QgZ Qbp Qac QT QnK Qoi QaE QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6.
Import panSem.
Import Qyp Qyo QfI QcG Qgn QkP Q7Y QWZ QaH Qb8.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB Qb8 QbY QT Qag QU QJc QqO QuY Qan Qah QaI QcII QQ Qac Qai Qaf QJ QnE Qab QXX QY QN QG Qaz Qbz QcIL QcIP QkP Q6K Q1J QKn Qc3y QkV QZ Qh5 Qa5 Q5d QUh QDm.
Import panSem.
Import Qcpk Qcpl.
Import panSem.
Import panSem.
Import QeN QYj QBZ QKV QV6 Qef QYk Qy0 Qaj QXB QUI QaM Qdc QbB ProtectedGlobal Qbw QaX Qa5 QhI Qb8 QfS Qbe QlT QCf QlO Qb5 QiF Qbb Qnj Qha QgV Qkb QiP.
Import Qaz.
Import Qbz Qah.
Import QKL.
Import QXL QX6.
Import QYm.
Import QM4 QYB QYO QbY Qac QaI QdO Qab QhN QaQ QT Qag QU Qan QQ Qaf QJ QN QED Qat Qau QiN QaE QZ Qaa Qas QG QY Qae Qai QaT Qav Qad QaS QDm Qt5 QNq QWZ Qe9 Qla QeB QYJ QUL QPq QEc QWm Q0D Q0M Qyj QcD Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH Qyo QfA QKn Qcpr QXq QPz QcqK Qsj.
Import panSem.
Import Qq2 Q7r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q5P.
Import Q9C Qhv QSB Qvy QnE QbY.
Local Opaque evaluate.
Import QTi Q5d QkV QyK Qvy Qh5.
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
Import Qah QcIQ QQ Qai QJ Qa5 QN QG QaT QkV Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qby QaD QaH QcZ Qaz Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QbB QU QaS ProtectedGlobal Qbz Qav.
Import Parameters.
Import QG Qaj QQ QY Qbw QaX Qa5 Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT.
Import lemmas.
Import QZ Qan QhI QaI QbY Qb8 Qab Qat QfS QaE Qa9 Qau.
Import alignment.
Import QbX QMq QfF Qgk QxH Qbk Qa4 Qap.
Import Qee.
Import extra.
Import option.
Import QbM QaQ Qdw Qb3 Q9v QZ6 Qas Qt5 Qazy Qazz.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK Q5r.
Import QiB Qa2 Qa7 Qg6 Qbe QqE Qha.
Import Qf0 QgI QnL QgM QzZ QBz Qbv Qbb Qww.
Import QyH QUk Qvl QHu QgV.
Import ffi.
Import Qwt Qlc.
Import Qg2 QtU Qpy.
Import QiF Qef Qnj.
Import Qkb QiP.
Import QaI QNI QKL.
Import words alignment.
Import SourceSemantics Parameters.
Import QaD Qas QZ QQf QMq Qbw Qav Qbk QaE Qau Qat Qaz Qby QcD Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qan Qab QbX.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import Qaz.
Import QbX Qai QN QT QJ Qag QU QG QQ QY QaX Qae Qac Qah QaT Qan Qab QaI QNI QYN Qb1F.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 YpR YhO=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)Yf3=true.
Proof. vm_compute;reflexivity. Qed.
Import Qb5 QlT Qdw QER QZ6 Qxd QcbJ Qcp.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yf3)[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QAD Q4D QcvR Qcoh QTI QcIQ QkV QIr.
Open Scope N_scope.
Import QT8 QnJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qcwp Qcwq QcxQ QZg QQp QGI QTx QPu QDM QcG Qcku QclH Qcli QclD QsP QcXy QLN QcZ QHu QAm Qclf QVe QWG QlZ.
  Import QAD QcxT QcxU Qcxa Qcxb Qcxc Qcxd Qcxf Qcxg Qcxh Qcxi.
Definition YOF(start:S)lower(sc c:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)floor(fence first packet stop:word 64) (base:word 64->N->Prop):=Ybe start pl/\w2n YG<=w2n pl/\w2n pl+64<=w2n bs/\ (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->base b size) /\ YbW bs tx log bo arr floor/\w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log/\ QAD.wrapper_packet_origin start lower QcZ.creation_body c msg packet/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\Ya c(strlit "msg")msg/\ YEr c bs tx log msg fence first base/\Yav c/\nonce_fee tx log fence c/\ Yrb c bs pl rows n bo arr tx log buf msg fence first/\process_cache_exit start c bs arr tx msg fence first packet/\ YbK c bs pl rows n bo arr tx log buf ws dir floor msg fence first base packet(w2n stop-w2n packet) /\ (exists b,reached QG.entry_call start YaM b/\lower<=clock b/\Ya b(strlit "pl")pl) /\ FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\ Yis start pl/\w2n(YE bs)+52<=w2n bo/\w2n(YE bs)+64<=w2n arr+128/\ w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n stop<=w2n Yy.
Import QcxL Qcxk Qcwp Qe9 Qla QlT QmO QnJ.
  Definition YEo(c:state 64 HostMemory.HostMemory)(dir arr tx:word 64)(base:word 64->N->Prop):=exists parts records zones ix,Yr9 c dir(w2n tx)parts records zones ix/\ forall b len,frozen_piece c dir parts records zones ix b len ->base b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx/\YhD c b len.
Import Qcwo Qcfk QcxO.
Local Example deploy_index_check:keeps_key(Yag false)no_builder_init(Yh guestFn_account_deployable)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjNf(s t:state 64 HostMemory.HostMemory)r:code s=Yi ->evaluate(Yh guestFn_account_deployable,s)=(r,t) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false).
Proof.
intros C Run.
pose proof(proj1(List.forallb_forall _ _)catalog_name_checks(Yag false)ltac:(cbn;tauto))as K;apply andb_true_iff in K as[Closed _].
exact(Yao _ _ Closed(Yh guestFn_account_deployable,s)C deploy_index_check r t Run).
Qed.
Theorem YjNg input ctxt s0 k cut(sc mid c midd:S)els lsd rtd val msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) -> (forall m0,Ya sc(strlit "m")m0 ->YbF sc m0) -> (exists tx dir,FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\FLOOKUP(globals sc)(strlit "bal_accounts")=Some(ValWord dir) /\ forall t,later_words sc t ->Ydp t dir(Yc0(YhD t)tx)) ->YjMj start sc cut ->Y4r sc ->Yav sc ->YIu sc ->reached QG.entry_call start YcT sc ->QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")]Ybk els One ->let e:=set_locals els(dec_clock sc)in follows_route YpR YhO e Yd9 mid ->follows_route[seq_first;conditional_yes]Yd9 mid create_branch mid ->Ya mid(strlit "msg")msg ->let en:=set_locals lsd(dec_clock mid)in QJ.entry_call mid(strlit "account_deployable")YFz(Yh guestFn_account_deployable)lsd rtd ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),midd) ->cut+1+1<=clock midd ->reached create_branch mid QcZ.creation_body c ->Yj c=Yj midd ->Ya c(strlit "msg")msg ->exists bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base,YOF start(cut+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base/\ YbF c msg/\YEo c dir arr tx base.
Proof.
intros D start U P WarmSc AreaSc Facts Reserve SiteLinks FeeSite Rsc Enter e Steps1 Pick Mw en EnterD RunD Time DC Same Mc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start Ybk e)by(eapply reached_child;[exact Rsc|eapply bound_run;exact Enter]).
pose proof(YdD _ _ _ _ _ Steps1)as VisitMid.
pose proof(YdD _ _ _ _ _ Pick)as ToBranch.
pose proof(reached_trans _ _ _ _ _ _ At VisitMid)as Rmid.
pose proof(reached_trans _ _ _ _ _ _ Rmid ToBranch)as Rbranch.
assert(ToDep:reached create_branch mid(Yh guestFn_account_deployable)en)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact EnterD]).
pose proof(reached_trans _ _ _ _ _ _ Rbranch ToDep)as Ren.
pose proof(Yas _ _ _ _ ToDep)as Tw.
pose proof(evaluate_clock _ _ _ _ RunD)as Td.
pose proof(Yas _ _ _ _ VisitMid)as Te.
assert(Tsc:cut+1<=clock sc)by(change(clock e)with(clock sc-1)in Te;lia).
destruct Facts as(en0&b&bo&arr&pl&rows&n&bs&ws&Ren0&Path0&Rb&Pl&CatB&Places&SpBs&KeyBo&St&Indexed&CacheSc&Packet&Fee&_&_).
assert(Tb:cut+1<=clock b).
{ destruct(YJp start en0 M Ren0)as(init0&_&_&_&_&_&Seen&ToEn&_).
destruct(YLH start init0 M Seen)as(b3&Atb&ToLoop).
pose proof(YeT start b b3(proj1 M)Rb Atb)as<-.
pose proof(Yas _ _ _ _ Path0).
pose proof(Yas _ _ _ _ ToEn).
pose proof(Yas _ _ _ _(YdD _ _ _ _ _ ToLoop));lia. }
destruct(Ymg input ctxt s0 k b(cut+1)D U P Tb Rb)as(pl0&_&_&_&_&Nib&SpPl&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E)).
subst pl0.
pose proof(YxD input ctxt s0 k b(cut+1)pl D U P Rb Tb Pl)as Digit.
assert(PlBs:w2n pl+64<=w2n bs)by exact(proj1(proj2(proj2(proj1 CatB)))).
assert(BoArr0:w2n bo<=w2n arr)by(pose proof CatB as(_& (idx&hx&k0&lg&ow&tb&_&_&_&_&_&_&_&BA&_) &_);lia).
assert(KeyLo:w2n(YE bs)<=w2n bo)by lia.
destruct Fee as(Inv&Env&_).
destruct Env as((tx&log&buf&dir&floor&fence&e0&ToE&ToSite&Fence&J&B&Buf&Floor&Group&Scan&Seed&Install&msg0&first&Named&Warm&Regular&SenderRegion&Empty&ptr&Target&Dest&Safe) &Position).
set(base:=YOr(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)(YE bs)arr).
destruct(Install msg0 first Warm)as(Tables&Cold&Storage0).
pose proof(Yhqh sc bs tx msg0 fence first _ _ bo arr KeyLo BoArr0 Tables)as Small.
assert(Low:ptr=n2w 0 \/sourceBase<=w2n ptr)by(destruct Safe as[Z|[L H]];auto).
assert(Fields0:Yhqf sc bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first)by(exact(conj Named(conj Target(conj Low(conj J(conj B(conj Buf(conj Floor(conj Small Scan))))))))).
pose proof(Yj2I input ctxt s0 k(cut+1)bo arr pl rows n bs ws sc els msg0 ptr tx log buf dir floor fence first D U P Rsc Enter ltac:(cbv zeta;change(cut+1<=clock e);lia)Inv Fields0)as Layout.
destruct Reserve as(bs0&tx0&msg1&f0&ft0&key&Bs0&Ts0&Msg0&Sender&SendCell&Reg).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
unfold Ya in Msg0,Named;rewrite Named in Msg0;injection Msg0 as<-.
set(owns0:=Yiqz base key).
assert(Full:YaV sc bs tx msg0 fence first owns0)by exact(Yiqy sc bs tx msg0 fence first f0 ft0 base key Tables Reg).
pose proof(YeqZ e bo arr pl rows n bs ws msg0 ptr tx log buf dir floor fence first(YeYm _ _ _ _ _ _ _ sc e(path_mapped _ _ _ _ M Rsc)eq_refl Inv)Layout)as Journal.
destruct Packet as(env&pl1&rs1&n1&bo1&arr1&tx1&log1&buf1&Via&T0&J0&Earlier).
rewrite Ts in T0;injection T0 as<-.
pose proof(proj1(proj1 Journal))as Jsite.
change(FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log))in Jsite.
rewrite Jsite in J0;injection J0 as<-.
pose proof(YibF start sc env(cut+1+1)bs pl rows n bo arr tx log buf msg0 fence first owns0 pl1 rs1 n1 bo1 arr1 buf1 M Via SpBs Full(fun b0 len R=>or_introl(or_introl R))Warm Earlier)as Owned.
pose proof(proj2 Journal)as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(FeeStart:YeV tx log e).
{ destruct(FeeSite bs tx log Bs Ts Jsite ltac:(lia)ltac:(lia))as(Ln&OwnJ).
exact(conj(Ycc sc e eq_refl Ln)(YDj sc e tx log eq_refl OwnJ)). }
pose proof Layout as(NamedE&Region&Cell&_&Geom&SkSite&LogSite&_&Cat).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(proj1 Ms)as Ce.
destruct(YTc e mid Yd9 msg0 ptr Ce NamedE Region Cell Steps1)as(_&Mmid&CellMid&_).
assert(msg0=msg)by(unfold Ya in Mw,Mmid;rewrite Mw in Mmid;injection Mmid as E;exact(eq_sym E)).
subst msg0.
destruct(YjNa mid mid msg ptr Mmid CellMid ToBranch Pick)as(Zero&_).
assert(Null:Yl mid msg 24=Word(n2w 0))by(rewrite CellMid,Zero;reflexivity).
destruct Region as(packet&fp&sp&Arena&Ordered&Room).
destruct(YN5 e mid Yd9 packet fp sp Ce Arena Ordered Steps1)as(Ptrs&Order&Span&Keep).
set(stop:=Yac packet(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key0,List.In key0[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals mid)key0=FLOOKUP(globals e)key0).
{ intros key0 In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YCm key0(Reflected key0 In)e mid Yd9 packet fp sp Ce Arena Ordered Steps1). }
assert(Heap:table_heap_frame e mid packet stop).
{ constructor;try assumption;[exact(proj1 Arena)|exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|exact(YbH _ _ _ _ VisitMid)|exact(reached_byte_order _ _ _ _ VisitMid)]. }
pose proof(fun key0 H=>YCm key0(Yihw key0 H)e mid Yd9 packet fp sp Ce Arena Ordered Steps1)as GKeep.
pose proof(YenC e mid packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns0 Ms Full Cat Heap Span Keys)as Init.
destruct(packet_cache_seed start e mid bs pl rows n bo arr tx log buf msg fence first packet stop owns0(creation_cache_frame sc e bs pl rows n bo arr tx log buf msg fence first eq_refl Owned) (YihX start sc e bs arr eq_refl CacheSc)Full(fun b0 len Own=>or_introl(or_introl Own))Heap Span(GKeep(strlit "ws")ltac:(unfold Yr3;cbn;tauto)))as(Placed&ColdCache).
assert(KeyLog:w2n(YE bs)+64<=w2n log).
{ destruct Inv as(_&All).
destruct(All ws eq_refl)as(_&idxJ&_).
destruct idxJ as(idx&heap0&sk&j&owner&tab&_&SK&J1&Cap&_&After0&_).
change(FLOOKUP(globals sc)sk_key=Some(ValWord(YE bs)))in SkSite.
rewrite SkSite in SK;injection SK as<-;rewrite Jsite in J1;injection J1 as<-;exact After0. }
assert(BSKey:w2n bs+80<=w2n(YE bs))by(pose proof Places as(b2&_&_&_&_&_&_&_&Kb&_);exact Kb).
set(owns:=Yai owns0 packet stop)in*.
pose proof(path_mapped _ _ _ _ M Rmid)as Mmap.
assert(SFrame:table_heap_frame sc mid packet stop)by(destruct Heap;constructor;assumption).
assert(PlBs0:w2n pl<=w2n bs)by lia.
assert(Incl0:forall b0 len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b0 len ->owns0 b0 len)by(intros b0 len Own;exact(or_introl(or_introl Own))).
assert(ProtectBase:forall b0 len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b0 len ->owns b0 len).
{ intros b0 len[R|R];[left;exact(Incl0 b0 len R)|right;exact R]. }
pose proof(Yho6 sc mid els ptr bs tx msg fence first packet stop owns0(YN _ _(proj1 M)_ _ Rmid) (Incl0 _ _ ltac:(left;left;left;auto))Cold Full Target(proj2 Dest)Heap Room ltac:(lia)Mmid Null lsd rtd EnterD)as Operand.
assert(Src:QAD.wrapper_packet_origin start(cut+1)(Yh guestFn_account_deployable)en msg packet).
{ exists sc,els,sc;exact(conj Rsc(conj Enter(conj eq_refl(conj Tsc(conj NamedE(conj(proj1 Arena) (reached_trans _ _ _ _ _ _ VisitMid(reached_trans _ _ _ _ _ _ ToBranch ToDep)))))))). }
assert(NamesMid:YbC mid log).
{ destruct(proj1 Journal)as(J1&Cap1);unfold YbC;rewrite !GKeep by(unfold Yr3;cbn;tauto);exact(conj J1 Cap1). }
pose proof(YhoB sc mid els ptr msg packet stop Target(proj2 Dest)Heap Room Null)as Place.
pose proof(YgR mid en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ eq_refl Init)as RegEn.
  destruct AreaSc as(tx2&dir2&Ts2&Dir2&Area).
rewrite Ts in Ts2;injection Ts2 as<-.
pose proof(proj2 RegEn)as(hpr&psr&rsr&zsr&_&_&_&_& (_&DirEn&_) &_).
assert(dir2=dir).
{ assert(E2:FLOOKUP(globals mid)(strlit "bal_accounts")=FLOOKUP(globals sc)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
change(FLOOKUP(globals mid)(strlit "bal_accounts")=Some(ValWord dir))in DirEn;rewrite DirEn,Dir2 in E2;now injection E2. }
subst dir2.
assert(Later:later_words sc en).
{ split;[|split;[exact(table_memory_domain _ _ _ _ SFrame)|split;[exact(table_byte_order _ _ _ _ SFrame)|]]].
- exists packet,stop;split;[exact(table_heap_before _ _ _ _ SFrame)|split;[exact(table_heap_after _ _ _ _ SFrame)|split;[exact Align|split;[exact Bound|]]]].
intros a _ High;exact(table_older_words _ _ _ _ SFrame a High).
- intros k0 I;destruct I as[<-|I];[exact(GKeep(strlit "ws")ltac:(unfold Yr3;cbn;tauto))|].
apply Keys;cbn in I|-*;tauto. }
pose proof(WarmSc msg Named)as WarmS.
assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
assert(LoadSame:forall u v:state 64 HostMemory.HostMemory,(forall a,YD msg 176 a ->memory v a=memory u a) ->YbF u msg ->YbF v msg).
{ intros u v K W;unfold YbF,load_table in*.
rewrite !K by(unfold YD;rewrite Yq by lia;lia);exact W. }
assert(WarmEn:YbF en msg).
{ apply(LoadSame sc en);[|exact WarmS].
intros a(_&High);apply(table_older_words _ _ _ _ SFrame a);lia. }
destruct(YjNe(YhD en)bs pl rows n bo arr tx log buf ws dir floor msg fence first _ packet _ en RegEn(Area en Later)WarmEn FloorBound)as(extra&parts&records&zones&ix&OwnR&FrozenEn&Pieces).
set(owns1:=fun b0 len=>owns0 b0 len \/extra b0 len).
assert(Wider:forall b0 len,Yai owns0 packet stop b0 len ->Yai owns1 packet stop b0 len)by(intros b0 len[R|R];[left;left;exact R|right;exact R]).
assert(RegEn1:YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yai owns1 packet stop)packet(w2n stop-w2n packet)).
{ split;[|exact(proj2 RegEn)].
apply(YXw en bs tx msg fence first _ _ OwnR);intros b0 len[[R|R]|R];[left;left;exact R|right;exact R|left;right;exact R]. }
assert(Operand1:Y45 en bs tx msg fence first(Yai owns1 packet stop)).
{ destruct Operand as((key0&room0&K0&O0& (Sz&Q0)) &Cell0);split;[|exact Cell0].
exists key0,room0;split;[exact K0|split].
- apply(YXw en bs tx msg fence first _ _(Y3Q en bs tx msg fence first _ _ O0 OwnR)).
intros b0 len[[[R|R]|R]|R];[left;left;left;exact R|right;right;exact R|left;left;right;exact R|left;right;exact R].
- split;[exact Sz|intros a I;destruct(Q0 a I)as(b0&len& [O|O] &C);exists b0,len;split;[left;exact(Wider b0 len O)|exact C|right;exact O|exact C]]. }
assert(Incl1:forall b0 len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b0 len ->owns1 b0 len)by(intros b0 len Own;left;exact(Incl0 b0 len Own)).
set(watch:=fun a=>(exists b0 len,frozen_piece en dir parts records zones ix b0 len/\YD b0 len a) \/YD msg 176 a).
pose proof(proj1 RegEn)as(hpo&_&_&_&_&_&_&_&TxFence&FenceMsg&MsgFirst&_).
assert(WatchLow:forall a,watch a ->w2n pl<=w2n a).
{ intros a[(b0&len&Pc&L&_)|(L&_)];[destruct(Pieces b0 len Pc)as(_&Lo1&_)|];lia. }
assert(WatchHigh:forall a,watch a ->w2n a+8<=w2n packet).
{ intros a[(b0&len&Pc&_&H1)|(_&H1)];[destruct(Pieces b0 len Pc)as(_&_&Hi1&_)|];lia. }
assert(WatchOwned:forall a,watch a ->exists b0 len,owns1 b0 len/\YD b0 len a).
{ intros a[(b0&len&Pc&C)|(L&H1)].
- exists b0,len;exact(conj(or_intror(proj1(Pieces b0 len Pc)))C).
- exists fence,(w2n first-w2n fence);split;[apply Incl1;right;split;reflexivity|unfold YD;lia]. }
destruct(deployment_journal_seed input ctxt s0 k(cut+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first owns1 watch D U P Nib SpPl PlBs0 ltac:(lia)ltac:(lia)WatchLow Incl1 WatchOwned en midd val packet stop Operand1(YenT sc mid els tx msg bs fence first packet stop owns0 Storage0 Cold Full(Incl0 _ _ ltac:(left;left;right;right;right;right;right;auto))Heap Room)NamesMid(YhoA sc mid els ptr msg fence packet stop Target(proj2 Dest)Empty Heap Room Null)Null Place(Yhnx mid en _ _ _ _ _ eq_refl(Yg43 sc mid bs tx msg fence first packet stop SenderRegion SFrame Room))Src Ren RunD ltac:(lia)Room Span WatchHigh RegEn1)as(SeedD&Watched).
assert(FeeMid:nonce_fee tx log fence mid).
{ destruct Owned as(world&item&_&_&_&_&G).
refine(Qclf.fee_rows_growth sc mid bs tx log msg fence first _ packet stop G _ SFrame ltac:(lia)_ _).
- left;right;auto.
- apply GKeep;unfold Yr3;cbn;tauto.
- exact(YMl _ _ _ e sc eq_refl(conj FeeStart(Yitq e bs tx fence Cold Storage0))). }
assert(FeeD:nonce_fee tx log fence midd).
{ exact(creation_read_region_fee(Yh guestFn_account_deployable) (or_introl eq_refl)input ctxt s0 k(cut+1)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en midd val D U P Nib SpPl PlBs0 ltac:(lia)ltac:(lia)Src Ren Room ProtectBase BSKey KeyLog ltac:(lia) (proj1 Operand)RegEn RunD ltac:(lia) (YMl _ _ _ mid en eq_refl FeeMid)). }
assert(LowBs:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)SpBs).
assert(BagE:Yrb en bs pl rows n bo arr tx log buf msg fence first).
{ destruct(YibB e bs pl rows n bo arr tx log buf msg fence first owns0 Full Incl0 LowBs BSKey ltac:(lia) (proj1 Journal)Storage0(proj2 FeeStart) (creation_cache_frame sc e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Owned))as(world&kb&X&Old).
exists world,kb,X.
destruct Heap as[Hp New Align0 Span0 _ _ Dom Byte Older].
exact(YiSM e en packet stop bs pl rows n bo arr tx log buf msg fence first world kb X Hp New Align0 Span0 Dom Byte GKeep BsLog ltac:(lia) (fun a _=>Older a)Old). }
destruct(deploy_keeps_caches input ctxt s0 k(cut+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first owns1 en midd val packet stop D U P Nib SpPl PlBs0 ltac:(lia)ltac:(lia)Incl1 Operand1 NamesMid Place Src Ren RunD ltac:(lia)Room Span RegEn1(Ycc mid en eq_refl(Yib5 e mid bs tx msg fence first packet stop owns0 Full Heap(proj1 FeeStart)))BagE(process_exit_frame start mid en bs arr tx msg fence first packet eq_refl Placed))as(RegD&LinksD&BagD&ColdD&ExitD&BackD).
assert(Digits:w2n(YE bs)+59<=w2n tx)by lia.
exists bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,packet,stop,(Yai owns1 packet stop).
split;[|split].
2:{ change(YbF(Yj c)msg);rewrite Same;apply(LoadSame en midd);[|exact WarmEn].
intros a C;exact(Watched a(or_intror C)). }
2:{ pose proof(path_mapped _ _ _ _ M Ren)as MenD.
destruct(evaluate_invariants _ _ _ _ RunD)as(DomD&_&ByteD&_).
pose proof(f_equal(@memory _ _)Same:memory c=memory midd)as Mcd.
pose proof(f_equal(@globals _ _)Same:globals c=globals midd)as Gcd.
pose proof(f_equal(@memaddrs _ _)Same:memaddrs c=memaddrs midd)as Dcd.
pose proof(f_equal(@be _ _)Same:be c=be midd)as Bcd.
{ pose proof FrozenEn as(hf&DirF&_&NameF&_).
pose proof(proj1 RegD)as(top&_&_&_&Ptop&_).
assert(Grow:w2n hf<=w2n top).
{ pose proof(proj1 DirF)as Pf.
pose proof(eq_trans(eq_sym(table_heap_after _ _ _ _ SFrame))Pf)as Eh;injection Eh as Eh.
assert(HfHi:w2n hf<=scratchStart)by(rewrite<-Eh;exact(proj2 Bound)).
assert(A0:YaJ(w2n hf)(globals en))by(exists hf;split;[exact Pf|split;[apply N.le_refl|exact HfHi]]).
destruct(YjNS(Yh guestFn_account_deployable)en midd _ _(proj1 MenD)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)A0 RunD Logic.I)as(q&Pq&Lq&_).
pose proof(eq_trans(eq_sym Ptop)Pq)as Eq0;injection Eq0 as<-;exact Lq. }
pose proof(proj2 RegD)as(hq&pq&rq&zq&oq&fq&ixq&_& (_&DirM&_) &_).
assert(DirEq:FLOOKUP(globals midd)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts"))by(rewrite DirEn;exact DirM).
assert(IxEq:FLOOKUP(globals midd)(Yag false)=FLOOKUP(globals en)(Yag false)).
{ exact(YjNf en midd _(proj1 MenD)RunD). }
assert(Keep0:forall b0 len,YeW en hf dir parts records zones b0 len \/YV ix b0 len ->forall a,YD b0 len a ->memory c a=memory en a).
{ intros b0 len Pc a C;rewrite Mcd;apply Watched;left;exists b0,len;split;[exists hf;exact(conj(proj1 DirF)Pc)|exact C]. }
exists parts,records,zones,ix;split.
- exact(YPL en c dir _ _ _ _ _ hf top FrozenEn MenD(proj1 DirF)ltac:(unfold Yn;rewrite Gcd;exact Ptop)Grow(eq_trans Dcd DomD) (eq_trans Bcd ByteD)ltac:(rewrite Gcd;exact DirEq)ltac:(rewrite Gcd;exact IxEq)Keep0).
- intros b0 len(h0&Ph0&Pc).
assert(Pe:frozen_piece en dir parts records zones ix b0 len).
{ exists hf;split;[exact(proj1 DirF)|destruct Pc as[J1|I];[left|now right]].
exact(YxF en c hf h0 dir parts parts records zones DirF(fun b1 l1 J2=>Keep0 b1 l1(or_introl J2))b0 len J1). }
destruct(Pieces b0 len Pe)as(Ex&Lo1&Hi1&Out).
split;[left;right;exact Ex|split;[exact Lo1|split;[exact Hi1|]]].
intros w0 q0 Lv;apply(Out w0 q0);apply BackD.
refine(Ypm c midd w0 q0 Lv _(eq_sym Dcd)(eq_sym Bcd));exact(f_equal Yx(eq_sym Same)). } }
unfold YOF.
split;[exact Nib|split;[exact SpPl|split;[exact PlBs|split;[exact(fun b0 size I=>Wider b0 size(ProtectBase b0 size I))|split;[exact(proj2 Journal)|split;[exact BSKey|split;[exact KeyLog|]]]]]]].
split;[|split;[exact Room|split;[exact Span|split;[exact Mc|]]]].
{ exists sc,els,sc;exact(conj Rsc(conj Enter(conj eq_refl(conj Tsc(conj NamedE(conj(proj1 Arena) (reached_trans _ _ _ _ _ _ VisitMid(reached_trans _ _ _ _ _ _ ToBranch DC)))))))). }
split;[exact(Yhq3 midd c bs tx log msg fence first _ Same SeedD)|].
split;[exact(Ycc midd c Same LinksD)|split;[exact(YMl _ _ _ midd c Same FeeD)|]].
assert(LogTx:w2n log+YP<=w2n tx)by lia.
split;[destruct BagD as(w&kb&X&Pack);exists w,kb,X;exact(YiQx midd c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BsLog LogTx Same Pack)|].
split;[exact(process_exit_frame start midd c bs arr tx msg fence first packet Same ExitD)|].
split;[exact(YgR midd c bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Same RegD)|].
split;[exists b;exact(conj Rb(conj Tb Pl))|split;[exact Ts|split;[exact Digit|split;[exact KeyBo|]]]].
pose proof(system_builder_storage_key_bound _ _ _ _ _ _ Geom)as G1.
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geom)as G2.
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geom)as G3.
exact(conj G1(conj G2(conj G3(proj2 Bound)))).
Qed.
End Qcxl.
Module Qcxm.
  Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QcK QXH Qag Qaq QGS QJ QVV QJm Qx9 QSb.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QaH Qgk QAi QJ Qab QQt QcG QkY QfF QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap.
Import alignment.
Import QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qx9 QSR Q5T QY1 Q5l Qxd Qcvg Qcvk Qclf Qclz Q22 QcxK QcmI.
Import QcxJ Qdc Qce Qqp Qcwo QcxL QcxM QcxI QcmH QcxN QmO QmH QlT QlO Qat Qa9 QbH Qav Qfd Qe3 QaS QdD.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
  Import QcxO Qcwo Qcxj.
  Definition YjNh(p:prog 64):bool:=negb(keeps_key(strlit "no_such_key") (fun f=>negb(bool_decide(f=strlit "frame_start")))p).
Lemma YjNi:forallb(YaD YjNh writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjNj low(c p:S):code c=Yi ->YaJ low(globals c) ->reached QcZ.creation_body c YaA p ->YaJ low(globals p).
Proof.
intros C Init Site.
assert(No:excludes_site Ynb Yno QcZ.creation_body=true)by(vm_compute;reflexivity).
assert(NoInit:forall q y args,reached QcZ.creation_body c q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Marks:check_marks[]QcZ.creation_body=true)by(vm_compute;reflexivity).
assert(Pure:Yg8 QcZ.creation_body=true)by(vm_compute;reflexivity).
assert(Saved:YbeE QcZ.creation_body c low 0).
{ apply(YbeH QcZ.creation_body c low C Marks);intros lower Old key sh tail st Here Bound.
exact(YbeA _ c lower(YlB low)C(Y33 _ c low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Here eq_refl Bound). }
exact(YbeA _ c 0(YlB low)C(Y33 _ c low C NoInit 0 Saved)YjNh YjNi Init Pure _ _ Site ltac:(vm_compute;reflexivity) (N.le_0_l _)).
Qed.
Lemma YjNk(c p:S)key:List.In key YjNI ->code c=Yi ->reached QcZ.creation_body c YaA p ->FLOOKUP(globals p)key=FLOOKUP(globals c)key.
Proof.
intros Key C At.
pose proof(proj1(List.forallb_forall _ _)catalog_name_checks key Key)as K;apply andb_true_iff in K as[Closed _].
assert(Root:keeps_key key no_builder_init QcZ.creation_body=true)by(destruct Key as[<-|[<-|[]]];vm_compute;reflexivity).
exact(proj2(Yaf _ _ Closed _ c _ p C Root At)).
Qed.
End Qcxm.
Module Qcxn.
    Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk Qaw Qaa QcK QXH QGS QJ QVV QJm Qx9 QSb.
Import QcJ QY7 Qb5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QU Qaw Qbk Qah QQ QaH Qgk QAi Qac Qai QJ Qab QQt QcG QkY QfF QY QN QG Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qau Qap.
Import alignment.
Import QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad.
Import QaE Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import Qaf.
Import QcwC.
Import Qcvg QcwD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcwF QcwG Qi4 QcQ0 QfI QLN QnJ QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa2 Qlp.
Import QeB Qat QYX.
Import Qcwp Qcwq Qcwr QcxO QcxP QcvR QT8 QcwD Qg6 Qd7 QaX Qa5 QZg QmH Qe9 Qhv QkV Qbw QaI QRe.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcxQ Qcxj Qcxl QZg Qqs QyH Qd7 Qg6 QcZ QbB QqE QcD Qbv.
    Lemma system_never_creates input ctxt s0 k lower(sc u:state 64 HostMemory.HostMemory)els msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yh5 sc ->Ya sc(strlit "m")msg ->lower<=clock sc ->let e:=set_locals els(dec_clock sc)in reached QG.entry_call start YhO e ->Ya e(strlit "msg")msg ->follows_route YpR YhO e Yd9 u ->follows_route[seq_first;conditional_yes]Yd9 u create_branch u ->False.
Proof.
intros D start U P At Msg Time e Re Me Steps Pick.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YKb start sc msg lower M(Yaa _ _ _ D)At U P Time Msg)as(ptr&Low&Region&Cell).
destruct(YTc e u Yd9 msg ptr(YN _ _(proj1 M)_ _ Re)Me Region Cell Steps)as(_&Mu&Cu&_).
destruct(YjNa u u msg ptr Mu Cu(YdD _ _ _ _ _ Pick)Pick)as(Zero&_).
subst ptr;revert Low;vm_compute;intro Bad;apply Bad;reflexivity.
Qed.
Import Qcxm QcxL Qcwp QcxP Qe9 QmO QnJ QeB QlO Qat Qbk.
  Theorem YjNl input ctxt s0 k lower(x p:state 64 HostMemory.HostMemory)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Ymw start(lower+1) ->Yfe start(lower+1) ->Yhq start(lower+1) ->lower+1+1<=clock x ->QZg.Y9N start x p msg ->exists sc c child bo arr pl rows n bs ws tx log buf dir floor fence first packet stop base wide,reached QG.entry_call start YcT sc/\lower+1+1<=clock p/\reached YcT sc YaA p/\ YOF start(lower+1)sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base/\ (forall b len,base b len ->wide b len) /\ YAI start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p child/\ (forall v q,Yay p v q ->Yay c v q) /\ (forall a,YD msg 176 a ->memory p a=memory c a) /\ (forall b len a,base b len ->YD b len a ->w2n log+YP<=w2n a ->w2n a+8<=w2n packet ->memory p a=memory c a) /\ YbF p msg/\YEo p dir arr tx wide.
Proof.
intros D start U P Systems Txs Rest TimeX Launch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&Rp&Prep&Txs0&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rw).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:lower+1+1<=clock p)by lia.
destruct(YjNc start w msg M Rw Mw)as(site&sc&els&e&u&lsd&rtd&val&mid&c&In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc&Path).
pose proof(Yas _ _ _ _ EP)as T1.
pose proof(Yas _ _ _ _ WP)as T2.
pose proof(Yas _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ Path))as T3.
assert(ToP:reached site sc YaA p).
{ refine(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Pick) (reached_trans _ _ _ _ _ _ DC(reached_trans _ _ _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ Path)(reached_trans _ _ _ _ _ _ WP EP)))))). }
pose proof(Yas _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (reached_trans _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
pose proof(YM6 input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(YLd input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YD0 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid0&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
destruct(YjNg input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P(fun m0 Hm=>YR0 input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia)Hm) (Y5B input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia)DC SameC Mc)as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry&WarmC&ReadsC).
pose proof Entry as(Nib&SpPl&PlBs&Protect&Geo&BSKey&KeyLog&Src&Room&Span&_&Seed&Ln&FeeC&Bag&Before&Reg&_&_).
destruct(YjNd input ctxt s0 k(lower+1)c w o t lw ls rt child bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D U P Nib SpPl PlBs Protect Geo BSKey KeyLog Src Rc Room Span Mc Seed Ln FeeC Bag Before Reg Path WP Men Ro Gen Mo Ent Open ltac:(rewrite<-Ep;exact EP)ltac:(rewrite<-Ep;exact TimeP))as(wide&Inc&OpenS&Back&Msgs&Keeps).
rewrite<-Ep in OpenS,Back,Msgs,Keeps.
exists sc,c,child,bo,arr,pl,rows,n,bs,ws,tx,log,buf,dir,floor,fence,first,packet,stop,base,wide.
refine(conj Rsc(conj TimeP(conj ToP(conj Entry(conj Inc(conj OpenS(conj Back(conj Msgs(conj Keeps(conj _ _)))))))))).
{ assert(MsgFit:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
unfold YbF,load_table in*.
rewrite !Msgs by(unfold YD;rewrite Yq by lia;lia);exact WarmC. }
destruct ReadsC as(parts&records&zones&ix&Frozen&Pieces).
assert(CtoP:reached QcZ.creation_body c YaA p)by exact(reached_trans _ _ _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ Path)(reached_trans _ _ _ _ _ _ WP EP)).
pose proof(path_mapped _ _ _ _ M Rc)as Mpc.
pose proof Frozen as(hf&DirF&_).
pose proof(proj1 Reg)as(hc&_&_&_&Phc&_&HcHi&_&_&FenceMsg&MsgFirst&_).
pose proof(proj1 DirF)as Pf.
assert(HfHi:w2n hf<=w2n Yy)by(pose proof(eq_trans(eq_sym Pf)Phc)as Eh;injection Eh as ->;exact HcHi).
destruct(YjNj(w2n hf)c p(proj1 Mpc)ltac:(exists hf;exact(conj Pf(conj(N.le_refl _)HfHi)))CtoP)as(top&Ptop&Grow&_).
pose proof(proj1 Reg)as(_&_&_&_&_&_&_&_&TxFence&_).
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(Keep0:forall b len,YeW c hf dir parts records zones b len \/YV ix b len ->forall a,YD b len a ->memory p a=memory c a).
{ intros b len Pc a C;destruct(Pieces b len ltac:(exists hf;exact(conj Pf Pc)))as(Ow&Lo&Hi&_).
apply(Keeps b len a Ow C);destruct C as(C1&C2);lia. }
exists parts,records,zones,ix;split.
- exact(YPL c p dir _ _ _ _ _ hf top Frozen Mpc Pf Ptop Grow(YbH _ _ _ _ CtoP) (reached_byte_order _ _ _ _ CtoP) (YjNk c p(strlit "bal_accounts")ltac:(left;reflexivity) (proj1 Mpc)CtoP) (YjNk c p(Yag false)ltac:(right;left;reflexivity) (proj1 Mpc)CtoP)Keep0).
- intros b len(h0&Ph0&Pc).
assert(Pe:frozen_piece c dir parts records zones ix b len).
{ exists hf;split;[exact Pf|destruct Pc as[J1|I];[left|now right]].
exact(YxF c p hf h0 dir parts parts records zones DirF(fun b1 l1 J2=>Keep0 b1 l1(or_introl J2))b len J1). }
destruct(Pieces b len Pe)as(Ow&Lo&Hi&Out).
split;[exact(Inc b len Ow)|split;[exact Lo|split;[exact Hi|]]].
intros w0 q0 Lv;exact(Out w0 q0(Back w0 q0 Lv)).
Qed.
End Qcxn.
Module Qcxo.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbB QBI QyH QnL Qkf Qel QqE Qg6 QaX QaM QgM Qak Qae Qby Qji QaH QcL QR5 QZ QU QG QN QT QJ Qaf QY Qab.
Open Scope N_scope.
Import QBz QfF QPY QgE QaWh QcZ Qd7 Qaj QbX QdR Qpm.
  Local Opaque evaluate Yi.
Lemma YjNm {F} ds rest:forall p(s:state 64 F)b u q t,follows_route ds p s b u ->follows_route rest b u q t ->follows_route(ds++rest)p s q t.
Proof.
induction ds as[|d ds IH];intros p s b u q t A B.
- destruct A as(-> & ->);exact B.
- destruct A as(c&v&De&Ru&Tl);exists c,v;exact(conj De(conj Ru(IH _ _ _ _ _ _ Tl B))).
Qed.
  Theorem YjNn {F}(s t:state 64 F)msg ptr packet:code s=Yi ->Ya s(strlit "msg")msg ->Yqk s msg ->Yl s msg 24=Word ptr ->sourceBase<=w2n ptr ->Yn s packet ->evaluate(Ybk,s)=(Some(panSem.Return(ValWord packet)),t) ->exists w lw mid frame post last,let en:=set_locals lw(dec_clock w)in follows_route Y2B YhO s(Ysd(strlit "process_message"))w/\Ya w(strlit "msg")msg/\ reached(Ysd(strlit "process_message"))w Ycq en/\Ya en(strlit "msg")msg/\ evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\ reached Ybk s Ylp post/\Yj post=Yj mid/\ Ya post(strlit "out")packet/\evaluate(Ylp,post)=(Some(panSem.Return(ValWord packet)),last) /\ Yj t=Yj last/\w2n msg+176<=w2n packet.
Proof.
intros C Msg Region Cell Low Top Run.
destruct(Yhh _ _ _ _(proj1 Ysu)_ _ _ _ _(reached_root Ybk s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y9w _ _ _ _ _ Path)as Steps;change(follows_route YpR YhO s Yd9 route)in Steps.
destruct(YTc s route Yd9 msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YbQp(strlit "out")Yd9 ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as<-.
pose proof(YczF route last msg ptr _ Arg Read Low E)as Guard.
pose proof(YN _ _ C _ _ Visit)as Cr.
destruct(Ykq _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
pose proof E as E0.
rewrite(proj2 Ysu)in E.
set(sel:=If YOi create_branch YMs)in*.
assert(Route:evaluate(sel,route)=evaluate(YMs,route)).
{ unfold sel;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite Guard;reflexivity. }
change(evaluate(Seq sel Ylp,route)=(Some(panSem.Return(ValWord packet)),last))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,Route in E.
destruct(evaluate(YMs,route))as[[r|]post]eqn:Call.
{ injection E as -> ->;exfalso;exact(YiM YMs eq_refl _ _ _ Call). }
rename E into Results.
destruct(YqI _ _ _ _ _ Call)as(vs&p&ls&rt&value&mid&Args&Look&Exec& ->).
assert(D:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Ycq,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cr D Look)as ->.
set(en:=set_locals ls(dec_clock route))in*.
set(post:=set_var(strlit "frame")value(set_locals(locals route)mid))in*.
destruct(YbDS post last _ Results)as(o&frame&Word&Fr).
assert(Ret:value=ValWord frame).
{ unfold post,Ya in Fr;cbn[set_var set_locals locals]in Fr;rewrite FLOOKUP_UPDATE in Fr;now injection Fr. }
subst value.
assert(Tick:clock route<>0)by exact(YB6 _ _ _ _ _ Call).
assert(Left:child_run Yd9 route sel route)by(unfold sel;rewrite(proj2 Ysu);apply seq_left_run).
assert(Down:child_run sel route YMs route)by exact(branch_run _ _ _ _ _ Guard).
assert(At:reached Yd9 route Ylp post).
{ rewrite(proj2 Ysu);eapply reached_child;[apply reached_root|].
exact(seq_right_run sel Ylp route post Route). }
assert(Bind:Ya post(strlit "out")packet).
{ unfold post,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(Message:Ya en(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Arg;rewrite Arg in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Cr,D in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as LocalShape _;unfold en;rewrite<-LocalShape;reflexivity. }
assert(Room:w2n msg+176<=w2n packet).
{ destruct Region as(hp&fp&sp&Arena&Ordered&Room).
pose proof(eq_trans(eq_sym(proj1 Arena))Top)as Eq;injection Eq as<-;exact Room. }
exists route,ls,mid,frame,post,last;cbv zeta.
split;[|split;[exact Arg|split;[|split;[exact Message|split;[exact Exec|split;[exact(reached_trans _ _ _ _ _ _ Visit At)|split;[reflexivity|split;[exact Bind|split;[exact Results|exact(conj Final Room)]]]]]]]]].
- change(follows_route(YpR++[seq_first;conditional_no])YhO s(Ysd(strlit "process_message"))route).
apply(fun R=>YjNm YpR[seq_first;conditional_no]_ _ _ _ _ _ Steps R).
exists sel,route;split;[rewrite(proj2 Ysu);reflexivity|split;[exact Left|]].
exists YMs,route;split;[reflexivity|split;[exact Down|split;reflexivity]].
- change(Ysd(strlit "process_message"))with YMs.
eapply reached_child;[apply reached_root|].
eapply(called_run _ _ _ _ Ycq ls rt);exists vs;auto.
Qed.
  Theorem YjNo {F}(en mid:state 64 F)msg frame:code en=Yi ->Ya en(strlit "msg")msg ->evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) ->exists o ls rt child t last,let p:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)in reached Ycq en root_open o/\Yx o=Yx en/\Ya o(strlit "msg")msg/\ QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls rt/\ evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\ reached Ycq en YaA p/\ evaluate(YaA,p)=(Some(panSem.Return(ValWord frame)),last) /\Yj mid=Yj last/\child=frame.
Proof.
intros C Msg Run.
destruct(Yhh _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycq en)Run)as(b&z&Path&At&_&E).
destruct(Ykq _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(YTq _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&t&last&A&L&Reach&Body&TailSite&Exec&End).
pose proof(YN _ _ C _ _ At)as Cb;pose proof(Yal _ _ _ _ _ _ _ _ _ Cb Ybqp L)as ->.
destruct(YfI v(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
assert(Ptr:Ya(set_var(strlit "child")(ValWord rv)(set_locals(locals b)t))(strlit "child")rv)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQs 12(strlit "child")_(proj2 child_return_checks)_ last _ rv Ptr Exec)as Value;injection Value as E1.
assert(Tick:clock b<>0)by(pose proof(Y2h _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]Yf3 ls sh)by(exists vs;auto).
pose proof(Yd2I en b msg Path Msg)as(Bm&_).
assert(Gl:Yx b=Yx en).
{ pose proof(Y9w _ _ _ _ _ Path)as Steps.
change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail](Seq YbR1 YbQz)en root_open b)in Steps.
destruct Steps as(x&u& [= <-] &Guard&x1&v& [= <-] &Skip&x2&w& [= <-] &Parent&x3&z0& [= <-] &Cont&_& <-).
inversion Guard;subst;match goal with E:evaluate(YbR1,_)=(None,_) |- _=>apply YbR5 in E;subst end.
unfold YbQz in Skip;inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbQy in Parent;inversion Parent;subst;unfold YbQx in Cont;inversion Cont;subst;reflexivity. }
exists b,ls,sh,rv,t,last;cbv zeta.
refine(conj At(conj Gl(conj Bm(conj Enter(conj Body(conj TailSite(conj Exec(conj _(eq_sym E1))))))))).
rewrite Data,End;reflexivity.
Qed.
End Qcxo.
Module Qcxp.
  Import Qcju Qcjw QyN Qmv Qab QdZ Qan Qai QkY QS7 QcbK Qbk QYy QZy QhA QcbE QcbF QaD Qas Qaz QUS Q0q Qgk Qaa QcK QXH QGS QJ QJm Qx9 Qcb8 Qdv.
Import QcJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qa4 Qb3 Qbk QaG Qah QQ QaH Qdg Qgk QAi Qac Qai Qij QJ QaU Qab Qaj QQt QcG QkY QfF QY QN QG Qae Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import Qcvf Qcxj QAD QcxT Qcxg Q4D Qclf QclD QLN QWG Qdg QclO QaE QcD Qay Qao QaEz QTx.
  Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition created_state(start:T)(bo arr pl rows n bs ws msg tx log buf dir:word 64)floor(fence first packet stop:word 64)owns child(s:T):=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start s/\ transfer_fields s msg tx fence child owns/\nonce_fee tx log fence s/\Yrb s bs pl rows n bo arr tx log buf msg fence first/\YF s child.
Lemma created_state_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child(s t:T):owns packet(w2n stop-w2n packet) ->owns fence(w2n first-w2n fence) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child s ->created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child t.
Proof.
intros Pack Region Room BsLog LogTx Ms Eq Dom Byte(Live&Fields&Fee& (world&kb&X&Old) &Active).
pose proof(proj1(proj1 Live))as Group.
pose proof Group as(hp&_&_&_&Ptr&Align&High&_).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
assert(PtrT:Yn t hp)by(unfold Yn;rewrite Gl;exact Ptr).
assert(HF:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|exact PtrT|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
split;[exact(child_cache_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t Pack Room Ms Eq Dom Byte Live)|].
split;[exact(fields_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t child Live Eq Dom Byte Fields)|].
split.
{ exact(Qclf.fee_rows_growth s t bs tx log msg fence first owns hp hp Group Region HF LogTx ltac:(now rewrite Gl)Fee). }
split;[|unfold YF;rewrite Gl;exact Active].
exists world,kb,X.
exact(YiSM s t hp hp bs pl rows n bo arr tx log buf msg fence first world kb X Ptr PtrT Align(conj(N.le_refl _)High)Dom Byte(fun g _=>f_equal(fun G=>FLOOKUP G g)Gl)BsLog LogTx(fun a _ _=>f_equal(fun m=>m a)Mem)Old).
Qed.
Theorem YjNp input ctxt s0 k cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s:T)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbW bs tx log bo arr floor ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->reached QG.entry_call start YaA p ->YAI start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->evaluate(preparation,p)=(None,s) ->cut<=clock s ->created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child s/\ (forall v q,Yay s v q ->Yay p v q) /\ (forall i,i+8<=176 ->Yl s msg i=Yl p msg i) /\ forall a,Yiv4 tx log owns a ->memory s a=memory p a.
Proof.
intros D start U P Nib SpPl PlBs Protect Geo BSKey KeyLog Room Span Root(Origin&Names& (Layout&Link&Handles&Linked&Msg&_) &Live&Fields& (Env&Empty&Zero&Place) &Fee&Bag)Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
assert(LogTx:w2n log+YP<=w2n tx)by lia.
pose proof(proj1 Layout)as Rec;pose proof(proj1(proj2 Layout))as Active.
assert(Region:owns fence(w2n first-w2n fence))by(apply Protect;left;right;split;reflexivity).
assert(Pack:owns packet(w2n stop-w2n packet))by(apply Protect;right;split;reflexivity).
assert(StateP:created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p)by exact(conj Live(conj Fields(conj Fee(conj Bag Active)))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dp&_&Bp&_).
destruct(Yaz YA preparation p)as(work&W).
destruct(YDx p s work(proj1 Mp)Run W)as[(Same&_)|(depth&finish&v&j&_&Entry&Body&_&Same&_&_&To)].
- split;[exact(created_state_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p s Pack Region Room BsLog LogTx Mp Same Dp Bp StateP)|].
split;[intros a q Z;exact(Ypm s p a q Z(eq_sym Same)(eq_sym Dp)(eq_sym Bp))|].
split;[intros i _;unfold Yl;now rewrite(f_equal fst Same:memory s=memory p)|intros a _;now rewrite(f_equal fst Same:memory s=memory p)].
- pose proof(reached_trans _ _ _ _ _ _(Yto p)To)as Depth.
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as Rd.
pose proof(path_mapped _ _ _ _ Mp Depth)as Md.
pose proof(YbH _ _ _ _ Depth)as Dom;pose proof(Qbk.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaP _ _ _ _ To)as Tm;rewrite Run,Body in Tm;cbn[snd]in Tm.
destruct(created_state_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child p depth Pack Region Room BsLog LogTx Mp Entry Dom Byte StateP)as(LiveD&FieldsD&FeeD&BagD&ActiveD).
pose proof(f_equal fst Entry:memory depth=memory p)as MemD.
pose proof(f_equal snd Entry:globals depth=globals p)as GlD.
destruct(YHk start depth(proj1 M)Rd)as(_&rec&Cur&Order).
destruct Layout as(_&_&rec1&Cur1&Gap).
assert(rec1=rec)by(rewrite GlD,Cur1 in Cur;now injection Cur).
subst rec1.
assert(Cap:w2n rec<=w2n(child+n2w 112)%w).
{ destruct Rec as(_&High&_);change(w2n child+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(SrcD:QAD.wrapper_packet_origin start cut Ya4 depth msg packet).
{ destruct Origin as(o&ol&ret0&V&E&R&C&N&Hp&J).
exists o,ol,ret0;exact(conj V(conj E(conj R(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ J Depth))))))). }
destruct(Qcxg.creation_depth_live input ctxt s0 k cut bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth finish false v child(w2n rec)D M U P Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)BsLog LogTx ltac:(lia)SrcD Rd Order Cap Rec Body ltac:(lia)Room Span Protect ActiveD ltac:(unfold Yl;rewrite MemD;exact Env)ltac:(unfold Yl;rewrite MemD;exact Empty)ltac:(unfold Yl;rewrite MemD;exact Zero) (YKr p depth msg ltac:(unfold Yl;now rewrite MemD)Place)BSKey KeyLog FeeD(proj1(proj1 FeeD))BagD LiveD FieldsD)as(Back& (LiveF&FieldsF) &FeeF&_&BagF&Cells&Band).
destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
assert(ActiveF:YF finish child).
{ unfold YF;rewrite(YbU _ _(@Yoh _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body);exact ActiveD. }
assert(DomS:memaddrs s=memaddrs finish)by(now rewrite Dp,Df).
assert(ByteS:be s=be finish)by(now rewrite Bp,Bf).
pose proof(f_equal fst Same:memory s=memory finish)as MemS.
split;[exact(created_state_same start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns child finish s Pack Region Room BsLog LogTx(YI _ _ _ _ Body Md)Same DomS ByteS(conj LiveF(conj FieldsF(conj FeeF(conj BagF ActiveF)))))|].
split.
{ intros a q Z;apply(fun Y=>Ypm depth p a q Y(eq_sym Entry)(eq_sym Dom)(eq_sym Byte));apply Back.
exact(Ypm s finish a q Z(eq_sym Same)(eq_sym DomS)(eq_sym ByteS)). }
split.
{ intros i I;transitivity(Yl finish msg i);[unfold Yl;now rewrite MemS|].
rewrite(Cells i I);unfold Yl;now rewrite MemD. }
intros a I;rewrite MemS,(Band a I);now rewrite MemD.
Qed.
End Qcxp.
Module Qcxq.
  Import QYy QZy QhA.
Import Q6w.
Import Q4C QaD Qas Qaz.
Import QUS Q0q Qgk QcK QXH QGS QJ QVV QJm Qx9 QSb Qdv.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qb3 QaH Qgk QAi QJ Qab QQt QcG QkY QfF QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap.
Import alignment.
Import QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad.
  Import Qcvg Qcxj Qcxl QdZ Qan Qgn.
  Definition YAJ(start:state 64 HostMemory.HostMemory)(lower:N) (bo arr pl rows n bs ws msg tx log buf:word 64) (floor:N) (fence first packet stop:word 64)(owns:word 64->N->Prop):=Ybe start pl/\w2n YG<=w2n pl/\w2n pl+64<=w2n bs/\ (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) /\ YbW bs tx log bo arr floor/\w2n bs+80<=w2n(YE bs) /\w2n(YE bs)+64<=w2n log/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ Yis start pl/\w2n(YE bs)+52<=w2n bo/\w2n(YE bs)+64<=w2n arr+128/\ w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n stop<=w2n Yy.
Lemma Y9M start lower sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base wide:YOF start lower sc c bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base -> (forall b len,base b len ->wide b len) ->YAJ start lower bo arr pl rows n bs ws msg tx log buf floor fence first packet stop wide.
Proof.
intros(Nib&SpPl&PlBs&Protect&Geo&BSKey&KeyLog&_&Room&Span&_&_&_&_&_&_&_&_&_&Digit&KeyBo&KeyArr&ArrBuf&BufTx&Limit)Inc.
exact(conj Nib(conj SpPl(conj PlBs(conj(fun b size I=>Inc _ _(Protect b size I))(conj Geo(conj BSKey(conj KeyLog(conj Room(conj Span(conj Digit(conj KeyBo(conj KeyArr(conj ArrBuf(conj BufTx Limit)))))))))))))).
Qed.
  End Qcxq.
Module Qcxr.
Import QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRY QcH5 QFu QaM QcZ Qd7 QfF Qdx Qab QQ QJ Qap Qby QN QT QbX QaH Qkm Qmv.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcH6 QkC.
Local Abbreviation clear:= (Yvl(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear YhoJ)).
Lemma YjNq {F} (en site:state 64 F):mapped en ->caller_path(Ypy(strlit "process_message"))YfG site creation_body en ->clock site+2<=clock en.
Proof.
intros M Path;set(mk:=Ypy(strlit "process_message"))in*.
destruct(YhoK mk YfG site en(strlit "snapshot")One(strlit "state_snapshot") []target_decl eq_refl Path)as(p&ls&rt&value&mid& (vs&Args&Look&Tick) &Snap&Step&DecPath).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in*.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _(reached_root _ _)Step)).
assert(DecStep:exists v,eval d target_exp=Some v/\One=shape_of v/\caller_path mk YfG site(Seq clear YhoJ)(set_var(strlit "target")v d)).
{ exact(YhoL _ _ _ _ _ _ _ _ eq_refl DecPath). }
destruct DecStep as(v&Read&Sh&SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(YfI v(eq_sym Sh)). }
destruct Word as(w& ->);set(caller:=set_var(strlit "target")(ValWord w)d)in*.
assert(Rc:reached creation_body en(Seq clear YhoJ)caller)by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(Qmv.Yxr _ _ mk YfG site _ _ caller Rc SeqPath eq_refl)as(z&Clear&Rest&Rz).
destruct(Y8p caller z _ _ Clear)as(pc&env&sh&v&fin& (argv&Actual&Lookup&Ck) &Execute&Shape& ->).
pose proof(Yas _ _ _ _(QkC.cut_path_reaches _ _ _ _ _ Rest))as Later.
pose proof(evaluate_clock _ _ _ _ Snap)as Q.
pose proof(evaluate_clock _ _ _ _ Execute)as R.
change(clock mid<=clock en-1)in Q.
change(clock fin<=clock mid-1)in R.
change(clock site<=clock fin)in Later.
change(clock mid<>0)in Ck.
lia.
Qed.
End Qcxr.
Module Qcxs.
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
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfZ Qas QZ QT QU QC1 Qdv QQp QcH6 Qb3w Qmv Qan Qah QaE QaM QQ QcZ Qd7 Qac Qai QbRY Qkm QJ QcTo QcU0 QlZ Qfb Qsv QDM QkY QY QN QG Qcp QWG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(Yvl(strlit "increment_nonce")[Var Local(strlit "target")])YfG).
Import QkF QiM QclJ Qae QaD Qas QZ QT QU QU2 Qdv QQp QcHP QcHE QcHO Qb3 Qan Qah QaE QQ QcHB Qac Qai QbRY QcHr QJ QaU Qab Q7P QcHN QDM QcHH QcG QPC QcHC QkY QkM Qb4Y QcHF QY Qau QG QdZ QaM Qd7 QcZ QcHs Qby QAD QcxZ.
Import Qof.
Theorem YjNr input ctxt s0 k lower(entry s:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->owns b size) ->YbW bs tx log bo arr floor ->wrapper_packet_origin start lower creation_body entry msg packet ->reached QG.entry_call start creation_body entry ->w2n msg+176<=w2n packet ->Ya entry(strlit "msg")msg ->YEr entry bs tx log msg fence first owns ->Yav entry ->caller_path(Ypy(strlit "process_message"))YfG s creation_body entry ->lower<=clock s ->let reg:=fun u=>YbK u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in reg entry ->YhR s msg fence.
Proof.
intros D start Map U P Nib Sponge Bl Arr Floor Included Bounds Origin Root Room Msg((Storage&Key) &Names&Env&Zero&Loc&Sender)Links Path Cut reg Init.
destruct Key as(target&previous&TargetCell&Gr&Operand).
destruct(Yhq1 entry bs tx msg fence first owns previous target Gr Operand Sender)as(YM8&sender&TargetTables&TargetQuery&SenderCell&SenderQuery).
set(protected:=fun b len=>owns b len \/YM8 b len).
assert(Protect:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len)by(intros b len H;left;apply Included;exact H).
set(fields:=fun a=>YT5 msg fence a \/YD msg 176 a).
set(seen:=fun a=>fields a \/ (w2n log+YP<=w2n a/\w2n a+8<=w2n packet/\ exists b len,owns b len/\YD b len a)).
pose proof TargetTables as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(FieldSpan:forall a,fields a ->w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[Field|Field];[exact(Yho0 entry msg fence a(proj1 Env)Field)|unfold YD in Field;lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|[Lo[Hi _]]];[pose proof(FieldSpan a W)|];unfold YbW in Bounds;lia).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|[Lo[Hi _]]];[pose proof(FieldSpan a W)|];unfold YbW in Bounds;lia).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YP)).
{ intros a[Fields|[Lo _]];[pose proof(FieldSpan a Fields)|];unfold YbW in Bounds;lia. }
assert(Saved:forall a,seen a ->exists b len,protected b len/\YD b len a).
{ intros a[Fields|(_&_&b&len&R&C)];[|exists b,len;exact(conj(or_introl R)C)].
exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YD;lia]. }
assert(BroadKey:Yho3 entry bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(Yen entry bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Nonce:YhoY entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as InnerPath.
destruct(Yl8(Yh guestFn_process_create_message)entry _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)InnerPath Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YRg u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(Yfr7 u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root InnerPath))(Arg key Key)Query _ Room _ AwaySeen Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as InnerPath.
pose proof(YaP _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key D U P Nib Sponge Bl Arr Floor _(reached_trans _ _ _ _ _ _ Root InnerPath)Ev ltac:(lia)Room(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier InnerPath))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(or_introl Rb)C). }
pose proof(path_mapped _ _ _ _ Map Root)as Me.
destruct(YhoM entry s msg tx fence Me Msg(proj1 Storage)Path)as(z&AtZ&Rest&Data&Dom&Byte&Named).
destruct(Qmv.Yxr creation_body entry _ YfG s _ after_mark z AtZ Rest eq_refl)as(marked&Execute&After&AtMark).
destruct(Qmv.Yxr creation_body entry _ YfG s _ YfG marked AtMark After eq_refl)as(charged&Inc&EndPath&_).
pose proof(Qb3w.YUE _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(path_mapped _ _ _ _ Me AtZ)as Mz.
assert(Packet:protected packet(w2n stop-w2n packet))by(apply Protect;right;auto).
assert(Rz:YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
{ pose proof(proj1 Init)as(h&a&b&c&Ptr&Al&Max&_).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
refine(YhJ entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Me(conj TargetTables(proj2 Init))Packet Room _ _ _).
- constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a0 _;now rewrite Mem].
- now rewrite Gl.
- now rewrite Gl. }
destruct(Yhp2 entry z marked bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected Protect Mz Rz BroadKey Data Dom Byte Named Execute)as(Cold&NamedKey&KeptKey&Rt&Keep).
destruct(YhoZ entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen marked s(fun st=>commit_rows st tx fence)ltac:(intros u v E Q;change(commit_rows(Yj v)tx fence);now rewrite E) (path_mapped _ _ _ _ Me AtMark) (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Cut(conj NamedKey(conj KeptKey(Cold Storage)))Rt Packet Room BeforeSeen Nonce Inc)as(Rows&Rs&K).
assert(Carry:forall a,seen a ->memory s a=memory entry a).
{ intros a W;rewrite(K _ W).
destruct(Saved a W)as(b&len&R&Fit);rewrite(Keep b len a R Fit).
now rewrite(f_equal fst Data:memory z=memory entry). }
destruct(proj1 Env)as(Fr&Gap&E8&E152).
refine(conj Fr(conj Gap(conj _ _))).
- unfold Yl;rewrite(Carry(msg+n2w 8)%w ltac:(unfold seen,fields,YT5;tauto));exact E8.
- unfold Yl;rewrite(Carry(fence+n2w 152)%w ltac:(unfold seen,fields,YT5;tauto));exact E152.
Qed.
End Qcxs.
Module Qcxt.
    Import QYy QZy QhA.
Import Q6w.
Import Q4C Qas.
Import QUS Q0q Qgk QbL QcK QXH QGS QJ QVV QJm Qx9 QSb QAD.
Import QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qah QQ QaH Qgk QAi Qac Qai QJ Qab QQt QcG QkY QbL QfF QY QN QG Qby QAD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w Q0G Qap.
Import alignment.
Import QT8 Qcvf Q4D QSb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qx9 QSR Q5T QY1 Q5l Qxd Qcvk Qclf Qclz Q22 QcwB Qcm0.
Import QcwC.
Import Qcvg QcwD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcwF QcwG Qi4 QcQ0 QfI QLN QSR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa2 Qlp.
Import Qat QYX.
Import Qcwp Qcwq Qcwr QcxO QcxP QcvR QT8 QcwD QaX QZg QmH Qhv QkV Qbw QaI QRe.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QAD QcxQ QZg QcZ.
    Import Qcxm QcxL Qcwp QcxP QmO QlO Qat Qcxn QaM Qqg Qcxj Qcxl QT8 Qcxq.
Local Opaque evaluate Yi guestAst.
  Import Qcxr Qcxs Qr2 QAD QbL.
  Theorem YjNs input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ymw start(lower+1) ->Yfe start(lower+1) ->Yhq start(lower+1) ->Yg4A start lower.
Proof.
intros D start U0 P0 Systems Txs Rest w msg Rw TimeW Mw.
destruct(Ycd _ _ _ U0 P0)as(U&P).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YjNc start w msg M Rw Mw)as(site&sc&els&e&u&lsd&rtd&val&mid&c&In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc&Path).
pose proof(YjNq c w(path_mapped _ _ _ _ M Rc)Path)as Early.
assert(ToC:reached site sc QcZ.creation_body c).
{ exact(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Steps) (reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Pick)DC))). }
pose proof(Yas _ _ _ _ ToC)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (reached_trans _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
pose proof(YM6 input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as Facts.
destruct(YLd input ctxt s0 k sc lower D U P Systems Txs Rest Rsc ltac:(lia))as(Reserve&Links&FeeSite).
pose proof Facts as(e1&b1&bo1&arr1&pl1&rows1&n1&bs1&ws1&_&_&_&_&_&_&_&_&_& (env&Indexed) &_).
assert(Indexed1:YD0 start sc env(lower+1)).
{ destruct Indexed as((pr&md&R1&R2&R3&R4&R5&R6) &pre&mid0&fst0&bs0&pl0&rows0&n0&bo0&arr0&ws0&cells0& (A1&A2&A3&A4&A5)).
assert(Lo:lower+1<=clock env)by lia.
split;[exists pr,md;exact(conj R1(conj R2(conj R3(conj R4(conj Lo R6)))))|].
exists pre,mid0,fst0,bs0,pl0,rows0,n0,bo0,arr0,ws0,cells0;exact(conj A1(conj A2(conj A3(conj Lo A5)))). }
subst e.
destruct(YjNg input ctxt s0 k lower sc u c mid els lsd rtd val msg D U P(fun m0 Hm=>YR0 input ctxt s0 k lower D U P Rest sc m0 Rsc ltac:(lia)Hm) (Y5B input ctxt s0 k(lower+1) (lower+1)sc env D U P Systems Txs Indexed1(N.le_refl _))Facts Reserve Links(FeeSite(ex_intro _ env Indexed1))Rsc Enter Steps Pick Mu EnterD RunD ltac:(lia)DC SameC Mc)as(bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base&Entry&WarmC&ReadsC).
pose proof Entry as(Nib&SpPl&PlBs&Protect&Geo&BSKey&KeyLog&Src&Room&Span&_&Seed&Ln&FeeC&Bag&Before&Reg&_&_).
assert(Origin:QAD.wrapper_packet_origin start lower QcZ.creation_body c msg packet).
{ destruct Src as(site0&ls0&ret0&Re&Ent&Eq&Time&Rem).
exists site0,ls0,ret0;refine(conj Re(conj Ent(conj Eq(conj _ Rem))));lia. }
pose proof Geo as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
left;exists fence.
exact(YjNr input ctxt s0 k lower c w bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop base D M U0 P0 Nib SpPl ltac:(lia)ltac:(lia)ltac:(lia)Protect Geo Origin Rc Room Mc Seed Ln Path TimeW Reg).
Qed.
End Qcxt.
Module Qcxu.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QG Qai Qag QJ Qaf QT QN Qah Qaw QQ QaH QY Qab Qak Qac QaI QU Qan Qaz Qbz QaB Qgr QmN Qb8 QbY Qd5 Qa6 Qcd QdK Qe8 Qh5 QqO QXX QUX QoN QIu QT6 QkP Qqw QTd QcH4 QxA QJc QuY QGz QcIC Q2h QcID Q9n QH7 QcII QMn QcD6 QbYN QcCt QaE Qa5 QIT QcIP QkV QcFx Qev Qg7 Q2g.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YjNt {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcT sc ->lower<=clock sc -> (exists bo arr pl rows n bs c protected,YQi start sc bo arr pl rows n bs c protected/\w2n bs<=w2n arr+128/\ (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n bo/\w2n bo+88<=w2n arr) /\ (forall buf,FLOOKUP(globals sc)Ybm=Some(ValWord buf) ->w2n arr+128<=w2n buf)) /\ (forall msg,Ya sc(strlit "m")msg ->YbO sc msg 152/\YbO sc msg 160).
Lemma YjNu {F}(start:state 64 F)lower:YjNt start lower ->YhkM start lower.
Proof.
intros Pk sc At Time;destruct(Pk sc At Time)as((bo&arr&pl&rows&n&bs&c&prot&Cat&BsA&JB&_) &Lk).
split;[|exact Lk].
exists bo,arr,pl,rows,n,bs,c,prot;split;[exact Cat|split;[exact BsA|]].
intros log J;destruct(JB log J);lia.
Qed.
Theorem YjNv input ctxt s0 k lower(eligible:word 64->Prop): (forall cell,w2n YG<=w2n cell ->eligible cell) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhrI eligible start(lower+1) ->YjNt start(lower+1).
Proof.
intros Eligible D start U P Res sc Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yhql input ctxt s0 k sc(lower+1)D U P Site Time)as(b&sys&bo&arr&pl&rows&n&bs&ws&Rb&Tb&Rsys&Tsys&Gsys&Msys&Ws&Pl&Sw&Low&Cat).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
pose proof(Yeiu input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Receipt.
pose proof(Yeix input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Seed.
destruct(Y9u input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as(BsBase&Tables&KeyBo).
pose proof(Yhnw input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Vectors.
destruct Vectors as(rcs0&count0&logs&logdata&stable&data& (_&_&_&Fields) &_).
destruct(Fields 64(n2w 0)ltac:(right;right;right;right;right;left;reflexivity))as(_&_&Zero).
pose proof(YewP input ctxt s0 k sys(lower+1)b b bs pl rows n bo arr ws D Root Tsys U P Rb eq_refl Cat)as Rows.
pose proof Receipt as(pub&rcs&count&_&_&_&BsBo&BoR&RA&_).
pose proof Cat as(_&_&_&hp&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyEnd&_).
assert(BoLo:88<=w2n bo)by(change sourceBase with 2701131776 in BsBase;lia).
assert(BoArr:w2n bo<=w2n arr)by lia.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Gb:YgP b bo arr pl rows n bs ws b).
{ split;[exact(path_mapped _ _ _ _ M Rb)|split;[split|split]].
- exact(YPv b bo arr pl rows n bs ws _ Cat Zero).
- intros c ->;exact Cat.
- reflexivity.
- exact Rows. }
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low(Eligible ws Sw))as(SysJ&BodyGap&Spans).
destruct(Yh8Z start sc M Site)as(en&mid&Ren&Fresh&Path).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(YYp start b(lower+1)M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yas _ _ _ _ ToB)as Tbb.
destruct(YYO input ctxt s0 k(lower+1)D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
destruct(Entry(be+n2w 32)%w hpE Hp Room)as(Mfirst&BoB).
assert(Ehp:hpE=bo).
{ pose proof(proj1(proj1(proj2 Gb)))as(h0&key0&owner0&tab0&_&_&_&_& (N&_) &_).
rewrite BoB in N;injection N as E;exact E. }
subst hpE.
pose proof location_keys_checked as(CSk&CJ&CBs&CNib&CWs).
pose proof(proj2(Yaf _ _ CBs _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "bs")YdE YpB=true)ToB))as KBs.
pose proof Cat as((BsG0&_) &_).
assert(XBs:w2n bs+72<=w2n(be+n2w 32)%w).
{ apply(proj2(proj2(proj2(proj2(proj2 Loc)))));rewrite<-KBs;exact BsG0. }
assert(Bs88:88<=w2n bs)by(change sourceBase with 2701131776 in BsBase;lia).
pose proof(proj1(proj2 Tables))as BeforeKey.
assert(KeyBound:w2n(YE bs)+52<=w2n bo).
{ destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) & (index&h&key&log&owner&tab&_&Key&_&_&_&KeyEnd2&LogEnd&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-;rewrite Sk in Key;injection Key as<-;lia. }
assert(KeyX:w2n(YE bs)+52<=w2n(be+n2w 32)%w).
{ destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Sk).
rewrite Gsys in Bs0,Sk.
pose proof Cat as((BsG&_) &_).
rewrite BsG in Bs0;injection Bs0 as<-.
rewrite(proj2(Yaf _ _ CSk _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key sk_key YdE YpB=true)ToB))in Sk.
pose proof(proj1(proj2(proj2(proj2 Loc)))_ Sk);lia. }
assert(K88:88<=w2n(YE bs))by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
destruct beacon_call_shape as(Sb&Ab).
destruct history_call_is_system as(hargs&Ah).
assert(BeaconJ:forall bret,evaluate(YjF,b)=(None,bret) ->lower+1<=clock bret -> (YgP b bo arr pl rows n bs ws b/\YkX b bs bo/\memory b(be+n2w 32)%w=memory b(be+n2w 32)%w) ->YgP b bo arr pl rows n bs ws bret/\YkX bret bs bo/\memory bret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros bret Run0 T0 J0.
assert(CallAt:reached YaM b YjF b)by(rewrite Sb;eapply reached_child;[apply reached_root|apply seq_left_run]).
rewrite Ab in Run0,CallAt.
exact(Y6I input ctxt s0 k b b bret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low(reached_trans _ _ _ _ _ _ Rb CallAt)(YN _ _(proj1 M)_ _ Rb)Run0 T0(proj1(SysJ be BeAtB))before(YN _ _(proj1 M)_ _ Rbefore)(reached_trans _ _ _ _ _ _ ToB CallAt)Loc K88 KBo24 KeyX J0). }
assert(HistJ:forall h hret,reached YlK b Yja h ->evaluate(Ygk,h)=(None,hret) ->lower+1<=clock hret -> (YgP b bo arr pl rows n bs ws h/\YkX h bs bo/\memory h(be+n2w 32)%w=memory b(be+n2w 32)%w) ->YgP b bo arr pl rows n bs ws hret/\YkX hret bs bo/\memory hret(be+n2w 32)%w=memory b(be+n2w 32)%w).
{ intros h hret Rh Run0 T0 J0.
assert(CallAt:reached Yja h Ygk h).
{ change(reached(Seq Ygk Yhd)h Ygk h);eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rb Rh)CallAt)as Rs.
rewrite Ah in Run0,Rs.
exact(Y6I input ctxt s0 k b h hret b _(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D U P Rb Pl BoLo KeyBo ltac:(lia)Room Low Rs(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rb Rh))Run0 T0(proj2(SysJ be BeAtB)h hargs Rh Ah)before(YN _ _(proj1 M)_ _ Rbefore)ltac:(rewrite<-Ah;exact(reached_trans _ _ _ _ _ _ ToB(reached_trans _ _ _ _ _ _ Rh CallAt)))Loc K88 KBo24 KeyX J0). }
assert(JointAt:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->lower+1<=clock init ->YgP b bo arr pl rows n bs ws init/\YkX init bs bo/\memory init(be+n2w 32)%w=memory b(be+n2w 32)%w)by(intros init R Ti;exact(Yhr1 input ctxt s0 k b b init(lower+1)bo arr pl rows n bs ws(be+n2w 32)%w D M B U P BoLo ltac:(lia)Room XBs Rb eq_refl(conj Gb(conj(Yewe b bs bo BsBase Tables)eq_refl))BeaconJ HistJ R Ti)).
assert(Init:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP b bo arr pl rows n bs ws init)by(intros init R;exact(proj1(JointAt init R(Yewb start en init(lower+1)M Ren ltac:(lia)R)))).
assert(InitC:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->YgP b bo arr pl rows n bs ws init/\YkX init bs bo)by(intros init R;pose proof(JointAt init R(Yewb start en init(lower+1)M Ren ltac:(lia)R))as(G0&H0&_);exact(conj G0 H0)).
assert(KW:Yhqm start(lower+1+1)).
{ intros b' init be' Rb' R Ti Beb.
pose proof(YeT start b' b(proj1 M)Rb' Rb)as ->.
rewrite BeAtB in Beb;injection Beb as<-.
exact(proj2(proj2(JointAt init R ltac:(lia)))). }
assert(StateAt:forall x,reached QG.entry_call start Yae x ->lower+1<=clock x ->YgP b bo arr pl rows n bs ws x/\YkX x bs bo).
{ intros x Rx Tx.
exact(Yewd start b x(lower+1)bo arr pl rows n bs ws M B U P InitC(fun u v rv Ru Ev Tv C=>proj1(BodyGap u v rv Ru Ev Tv(proj1 C)(proj2 C)))Rx Tx). }
assert(Body:forall u v rv,reached QG.entry_call start Yae u ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->lower+1<=clock v ->YgP b bo arr pl rows n bs ws u ->YgP b bo arr pl rows n bs ws v).
{ intros u v rv Ru Ev Tv _;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj1(proj1(BodyGap u v rv Ru Ev Tv Gu Hu))). }
assert(RetAt:Yewl start(lower+1+1)).
{ intros u v rv be2 Ru Ev Tv Hbe;pose proof(evaluate_clock _ _ _ _ Ev)as Tuv.
destruct(StateAt u Ru ltac:(lia))as(Gu&Hu);exact(proj2(BodyGap u v rv Ru Ev ltac:(lia)Gu Hu)be2 Hbe). }
assert(EnvRows:forall pre,reached QG.entry_call start Yae pre ->lower+1+1<=clock pre ->YlW bo arr pl rows n bs(fun c=>c=ws)pre ->YkX pre bs bo)by(intros pre Rp Tp _;exact(proj2(StateAt pre Rp ltac:(lia)))).
pose proof(Yhqq input ctxt s0 k b(lower+1)bs pl rows n bo arr ws D U P RetAt KW Init(fun u v r Ru Ev Tv Gu=>Body u v r Ru Ev ltac:(lia)Gu)(fun iter T0 R0=>proj1(Spans iter T0 R0))(path_mapped _ _ _ _ M Rb)Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr KeyEnd EnvRows)as Warm.
destruct(guarded_invocation_site_closed input ctxt s0 k b b(lower+1)bs pl rows n bo arr ws D U P Rb Tb Pl(path_mapped _ _ _ _ M Rb)Cat Receipt Seed Low BoLo BoArr Sponge BsBo KeyEnd Init Body Spans Warm sc Site Time)as(Wc&JB&Lk).
destruct(StateAt en Ren ltac:(lia))as(Gen&_).
pose proof Gen as(Men&Ien&_).
assert(Local1:reached Yae en YcT sc)by(eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|exact(cut_path_reaches _ _ _ _ _ Path)]).
split;[|exact Lk].
exists bo,arr,pl,rows,n,bs,ws,bo;split;[exact Wc|split;[lia|split]].
- intros log Js;exact(YhlO en sc bo arr pl rows n bs(fun c=>c=ws)ws log(proj1 Men)Ien eq_refl Local1 Js).
- intros buf Bk.
destruct(proj2 Ien ws eq_refl)as(_&_& (h0&log0&b0&items&r0&_&_&Bn&_&Above&_) &_).
rewrite(proj2(Yaf _ _(proj1 builder_key_checks)_ _ _ _(proj1 Men)(eq_refl:keeps_key Ybm Yht Yae=true)Local1))in Bk.
unfold Ybm in Bk;rewrite Bn in Bk.
injection Bk as<-;exact Above.
Qed.
Theorem YjNw input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yhq start(lower+1) ->YjNt start(lower+1).
Proof.
intros D start U P Res.
refine(YjNv input ctxt s0 k lower(fun ws=>w2n YG<=w2n ws) (fun _ H=>H)D U P _).
intros b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw.
destruct(Res b bo arr pl rows n bs ws Rb Tb Pl Cat Low Sw)as(SysJ&Rest).
split;[|exact Rest].
intros be E;split;[|exact(SysJ be E)].
intros ls rv z sys Entry Root Guard Rows Word Run Cut.
pose proof(YhS9 input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E)as Room.
pose proof(YgPg Yk2 sys input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)as Band.
exact(Yhgv input ctxt s0 k b sys z(lower+1)bs pl rows n bo arr ws(be+n2w 32)%w rv D Rb Pl Entry Root U P Cut Run Cat Sw Low Band Room(fun j=>Yhgc Yk2 sys j input ctxt s0 k b(lower+1)bo arr pl rows n bs ws be D U P Rb Tb Cat E Entry Root)).
Qed.
End Qcxu.
Module Qcxv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QBz QZ QgE QJ QG Qaj QN QT QfF QbX QU QaX QY QcZ QcT1 Qd7 QaH QcK Qav Qr8 Qof.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YjNx {F}(start:state 64 F)lower:=forall(w o t p:state 64 F)lw ls rt child msg,lower+1<=clock p ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->Ya o(strlit "msg")msg ->Ya w(strlit "msg")msg ->Ya(set_locals lw(dec_clock w))(strlit "msg")msg ->Yx o=Yx(set_locals lw(dec_clock w)) ->reached YfG w Ycq(set_locals lw(dec_clock w)) ->reached Ycq(set_locals lw(dec_clock w))YaA p ->reached QG.entry_call start YfG w ->exists env,YhR p msg env/\Yl p child 112=panSem.Word msg.
Definition message_mark(q:prog 64):bool:=bool_decide(List.length(ep_subs q)=List.length(ep_subs Ycq)) &&bool_decide(ep_callees q=ep_callees Ycq).
Definition finish_family:=Eval vm_compute in Nat.iter 14(fun l=>List.nodup mlstring_eq_dec(l++List.flat_map(fun f=>ep_callees(Ypj f))l))(List.nodup mlstring_eq_dec(ep_callees Yjy)).
Definition YjNy(f:funname):bool:=existsb(fun g=>bool_decide(f=g))finish_family.
Lemma YjNz {F}(e:state 64 F)u:panSem.code e=Yi ->reached Yjy e Ycq u ->False.
Proof.
intros C At.
pose proof(YaR message_mark YjNy ltac:(vm_compute;reflexivity)Yjy e Ycq u C ltac:(vm_compute;reflexivity)At)as Y.
vm_compute in Y;discriminate Y.
Qed.
Lemma YjO0 {F}(w en o:state 64 F)msg:panSem.code w=Yi ->reached YfG w Ycq en ->reached Ycq en root_open o ->Ya w(strlit "msg")msg ->exists lw,reached YfG w Ycq(set_locals lw(dec_clock w)) /\Ya(set_locals lw(dec_clock w))(strlit "msg")msg/\ reached Ycq(set_locals lw(dec_clock w))root_open o.
Proof.
intros C At Open Name;pose proof At as At0;unfold YfG in At0.
destruct(YiP2 _ _ _ _ _ _ _ _ At0)as[Eq|(b&lw&rt&Enter& [In|(val&z&Ev&_&_&In)])].
{ exfalso;assert(X:message_mark Ycq=message_mark YfG)by(rewrite Eq;reflexivity);vm_compute in X;discriminate X. }
2:{ exfalso;refine(YjNz _ en _ In).
cbn[set_var set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Ev);exact C. }
assert(Lk:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Ycq,One)))by(vm_compute;reflexivity).
destruct(YdG w(strlit "process_message")_ b lw rt _ _ _ 0%nat(strlit "msg")(Var Local(strlit "msg"))C Enter Lk eq_refl eq_refl)as(x& -> &V&K).
cbn[eval lookup_kvar]in V;unfold Ya in Name;rewrite Name in V;injection V as<-.
exists lw;split;[|split;[exact K|exact(reached_trans _ _ _ _ _ _ In Open)]].
exact(reached_child _ _ _ _ _ _(reached_root _ _)(bound_run _ _ _ _ _ _ _ _ _ Enter)).
Qed.
End Qcxv.
Module Qcxw.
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
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import QbES QbBM QbBJ QbBL Q8R QbR5 QZE Q8x QbBr QbBs QbBu QbBz QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QAa Q4J Q17 Q8y QoT QPW QPP QQh QVW Qsx Qhj Qem QG2 QHj Qvr BBJump BBSwap BBPc BBCopy QyS Qb5y Q9X Q9y Qb5z Qb60 Qjc Q2V QRp RunInvCont QLM QLT QLE QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA Qwt QCF Quj QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR QBR QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QRY QSu Qum QJ0 LinDom LinRel QbRO QRk Q7l QbRy Qadj QaMp QCJ QzL Qar1 Qx4 QP2 QhD QUo QIY Q4G QEx Q8G QdH QpE QP5 Q0m QCu MessageFields Qwz Q4b QR7 QmD QQi Qkz Qa9G QF7 Qa3C QbFQ QSF Qae2 Qnj Qy0 QV0 QPT Qgr QmN Q1E QbCq QbCu QbCt QfW QbCl QbD0 QbD6 Qarr Qee QbDl QbDp QXc QmZ QE1 QtL QiF QYL Qadc QwK Qgp QbCT QbDO Qfp Qkh Qbu Qil QiK Qar5 QjF QBh Qj5 Qpy QMs QbAR QoL QR6 Qvj QAR QaCv Qg2 Qaci QKr ReachReturning Q1c QK4 QAw ReachKey QAJ QbSU QCO QbSV Qbp QaP QbCQ QbCP Qcs QbCW QbCd BBCall QbCS QbY QbM Qt5 QiP Qhl Qow QOD Qkb FrameIterationWork QUk QgM QeG Qww QKL QNI Qb1H QcD7 QbQv Q6p Qad7 QaN5 Q0u QAi QQt QRa Qch QbKo QS7 QbF Qa2 QJZ QaG Qof QbLt Qwr QCB Qb1K Qb1N Qb1M Qb1c Qh5 QfS QlO QbP1 Qb3z Qha Qas5 Qatg Quw QCf Qw2 QnC QbJX QHK QJ7 Qb1v Qb1y Qb1r Qef QF4 QFt Qkm QJf Qf9 QbKB QbKT QbKI QbKK QbEv QbFE QXd QpI Q0l Qb1Z Qb12 Qcu QbDC Qa3 QgI Qf0 Ql5 QKD QdO Qr5 Qb3D QZM Q7E QeI QH5 QbJ9 Qagw QkH QbKk Qlc QaCs QiB Qjp QhI QaMx QZJ Qc1 QarB QbKm Q9K QcK QtK QEM QbIs QhA QtS Qbk ProtectedGlobal Qa9 Qmv QgV QJs QfO QaR Qas Qht QcDi QaX Qqb Qr7 QiN SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy Qaj QvR QkO Qbr QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qdx Qk2 QEr Q8O QyN Qan QeQ QiZ Qdc QaM Qdg QkY Qai QzZ QfF QBz QaH QbX Qap Qgk QmA Qbe QaZ Qac Qd7 QcM QhJ Q85 QbO Qc2 QaD QVk Qaw Qah Qaz QT Qag Qa6 QaE QQ Qaf QJ QY QN QG Qad Qdv QcG Qb3 QaQ QBo QfK QeA QbNT QaT Qat Qby Qae Qaa QZ QU Qab QxM Q9N QcDy QcF2 Q2g QcDO QcDH QbQw QbQu QbLI Qlq QkM QcSn QcDE QcF3 Qr2 QcE8.
Import Qcxv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
Definition YjO1(child msg a:word 64):=a=(child+n2w 112)%w \/a=(child+n2w 168)%w \/a=(child+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
  Definition YjO2(head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(u:S0):= (Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u(fun _ _=>False) /\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,YjO1 child msg a ->memory u a=memory head a) /\ Yv3 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child/\storage_before u tx fence/\Ydl u tx.
Lemma YjO3 head(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (x y:S0):mapped x ->owns(n2w 88)(w2n bs+80-88) ->w2n written<=w2n second ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns x ->YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns y.
Proof.
intros Mx Pre Ord Eq Dm Bm Jx.
assert(Eo:(fun(b:word 64)(len:N)=>owns b len \/False)=owns).
{ apply functional_extensionality_dep;intro b;apply functional_extensionality_dep;intro len;apply propositional_extensionality;tauto. }
assert(Rx:Y7 x bs tx msg fence first(fun b len=>owns b len \/(fun(_:word 64)(_:N)=>False)b len)).
{ cbv beta;rewrite Eo;exact(proj1(proj1(proj1(proj2(proj1 Jx))))). }
exact(proj1(@Yhit _(fun _ _=>False)head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun _ _=>False)bs pl rows n bo arr tx log buf fence first Mx Pre Ord Eq Dm Bm(conj Jx Rx))).
Qed.
Record delegation_context(start depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial:word 64):Prop:={
dc_head:reached QG.entry_call start Yg9 head;dc_st:reached QG.entry_call start Yev st;dc_st_head:reached Yev st Yg9 head;dc_depth:reached QG.entry_call start Ya4 depth;dc_after:Yx depth=Yx after;dc_layout:opened_child_layout after child;dc_depth_head:reached Ya4 depth Yg9 head;dc_code:panSem.code entry=Yi;dc_entry_head:reached YcL entry Yg9 head;dc_ws:w2n wsF+640<=w2n bs;dc_nib:w2n nib+64<=w2n bs;dc_sponge:w2n YG<=w2n bs;dc_bs:w2n bs<=w2n Yy;dc_keys:forall p u,reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)Yiu=Some(ValWord wsF) /\FLOOKUP(globals u)YaF=Some(ValWord nib);dc_active:forall q u,reached Yg9 head q u ->YF u child;dc_regions:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len;dc_sub:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len;dc_packet:w2n msg+176<=w2n packet;dc_frame:YH child;dc_arr:w2n bs<=w2n arr+128;dc_floor:w2n arr+128<=floor;dc_written:w2n bs<=w2n written;dc_order:w2n written+88<=w2n second;dc_key_lo:w2n bs+80<=w2n(YE bs);dc_key_hi:w2n(YE bs)+64<=w2n tx;dc_key_arr:w2n(YE bs)+64<=w2n arr+128;dc_key_written:w2n(YE bs)+64<=w2n written;dc_log_lo:w2n bs+80<=w2n log;dc_log_hi:w2n log+YP<=w2n tx;dc_log_arr:w2n log+YP<=w2n arr+128;dc_log_written:w2n log+YP<=w2n written;dc_journal:forall q u,reached Yg9 head q u ->YbC u log;dc_has_written:Ya head(strlit "written")written;dc_has_second:Ya head(strlit "set_for")second;dc_fence:w2n fence<=w2n written;dc_initial:Yn head initial;dc_initial_cap:w2n initial<=w2n Yy;dc_outside:forall c,YjO1 child msg c ->w2n c+8<=w2n written \/w2n Yy<=w2n c;dc_joint:YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns head}.
Theorem YjO4 input ctxt s0 k prep depth entry gate head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YhkM start(lower+1) ->Yg4A start(lower+1) ->YjNx start(lower+1) ->reached QG.entry_call start preparation prep ->lower+1+1<=clock prep ->reached preparation prep Ya4 depth ->Yx depth=Yx prep ->reached Ya4 depth YcL entry ->lreach YcL entry YkE gate ->lreach YkE gate Yg9 head ->Yx head=Yx gate ->(forall k0,k0=strlit "written" \/k0=strlit "set_for" ->FLOOKUP(locals head)k0=FLOOKUP(locals gate)k0) ->exists st child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\ delegation_context start depth prep entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial.
Proof.
intros D start U P Pk CreateEnv Opened At Time2 Step Same Visit Pre Ghead SameH LocH.
assert(Time:lower+1<=clock prep)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yaa _ _ _ D)as Base0.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(reached_trans _ _ _ _ _ _ At Step)as Ren.
pose proof(path_mapped _ _ _ _ M Ren)as Men.
pose proof(path_mapped _ _ _ _ Men Visit)as Mc.
pose proof(eq_trans(Yg04 depth entry(proj1 Men)Visit)Same)as SameE.
assert(Warm:Yg49 start(lower+1)).
{ intros sc Rc Ts;destruct(YhkN _ _ Pk sc Rc Ts)as(a1&a2&a3&a4&a5&a6&a7&a8&X&_);exists a1,a2,a3,a4,a5,a6,a7,a8;exact X. }
destruct(Yg41 start prep(proj1 M)At)as(o&ls&rt&child&t&msg&Ro&Enter&Run&Eq&Name).
assert(T:lower<=clock t)by(rewrite Eq in Time;change(lower+1<=clock t)in Time;lia).
pose proof(YY6 _ _ _ Run)as Tick;change(clock t<clock o-1)in Tick.
assert(To:lower+1<=clock o)by lia.
destruct(Y3K input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&Lay0).
assert(Lay:opened_child_layout prep child)by(rewrite Eq;exact Lay0).
assert(Cases:Yg40 start(lower+1)).
{ refine(Yg4C start(lower+1)M Base0 U P Warm _).
intros caller m0 Rc T0 N0;exact(CreateEnv caller m0 Rc T0 N0). }
assert(Nonempty:forall env,~YhR o msg env).
{ intros env Empty.
destruct(Yd2H input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T msg env Name Empty)as(Link&_&_&Env&Zero).
pose proof Same as SameT;rewrite Eq in SameT;change(Yx depth=Yx t)in SameT.
pose proof Lay0 as(Fr0&Ev0&_).
assert(Active:YF depth child)by(unfold YF;rewrite(f_equal snd SameT:globals depth=globals t);exact Ev0).
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Men);apply(Ycr depth child _ Men Fr0);[lia|reflexivity|lia|reflexivity]).
assert(V0:Yl depth child 112=panSem.Word msg)by(unfold Yl;rewrite(f_equal fst SameT:memory depth=memory t);exact Link).
destruct(YfAW depth entry child msg Men Active Cells V0 Visit)as(te&cnt&E&C&Pos).
unfold Yl in E,C,Env,Zero;rewrite(f_equal fst SameT:memory depth=memory t),Env in E;injection E as<-.
rewrite(f_equal fst SameT:memory depth=memory t),Zero in C;injection C as<-;contradiction. }
destruct(Yg3z input ctxt s0 k o msg(lower+1)D U P Ro To Name)as[(env&Empty)|(en&w&Path&Data& [Creation|Call])].
{ exfalso;exact(Nonempty env Empty). }
{ destruct Creation as(Rw&Mw&Pw).
pose proof(proj1(path_mapped _ _ _ _ M Rw))as Cw.
destruct(YjO0 w en o msg Cw Pw Path Mw)as(lw&Ew&Mn&Eo).
assert(Rtc:rt=One).
{ destruct Enter as(vs&_&Look&_).
assert(Fo:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
rewrite(proj1(path_mapped _ _ _ _ M Ro))in Look;unfold lookup_code in Look;rewrite Fo in Look.
destruct(_&&_)%bool in Look;[injection Look as _ E2;exact(eq_sym E2)|discriminate Look]. }
assert(Ep:reached Ycq(set_locals lw(dec_clock w))YaA prep).
{ rewrite Eq;refine(reached_child _ _ _ _ _ _ Eo _).
exact(continuation_run(strlit "child")One _ _ YaA o Yf3 ls rt(ValWord child)t Enter Run eq_refl(eq_sym Rtc)). }
destruct(Opened w o t prep lw ls rt child msg Time2 Ro Enter Run Eq Name Mw Mn Data Ew Ep Rw)as(env& (_&_&Env&Zero) &Link).
pose proof Lay0 as(Fr0&Ev0&_).
pose proof Same as SameT;rewrite Eq in SameT;change(Yx depth=Yx t)in SameT.
assert(Active:YF depth child)by(unfold YF;rewrite(f_equal snd SameT:globals depth=globals t);exact Ev0).
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Men);apply(Ycr depth child _ Men Fr0);[lia|reflexivity|lia|reflexivity]).
destruct(YfAW depth entry child msg Men Active Cells ltac:(unfold Yl in*;rewrite(f_equal fst Same:memory depth=memory prep);exact Link)Visit)as(te&cnt&E&C&Pos).
exfalso;unfold Yl in E,C,Env,Zero;rewrite(f_equal fst Same:memory depth=memory prep)in E,C.
rewrite Env in E;injection E as<-;rewrite Zero in C;injection C as<-;contradiction. }
destruct Call as(sc&e&Rc&Mc0&CE&Me&G&Route&Pw).
assert(Rtw:rt=One).
{ destruct Enter as(vs&_&Look&_).
assert(Fo:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
rewrite(proj1(path_mapped _ _ _ _ M Ro))in Look;unfold lookup_code in Look;rewrite Fo in Look.
destruct(_&&_)%bool in Look;[injection Look as _ E2;exact(eq_sym E2)|discriminate Look]. }
assert(WP:reached(Ysd(strlit "process_message"))w YaA prep).
{ rewrite Eq;refine(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Pw Path)_).
exact(continuation_run(strlit "child")One _ _ YaA o Yf3 ls rt(ValWord child)t Enter Run eq_refl(eq_sym Rtw)). }
destruct(Yhhs input ctxt s0 k o ls rt t child msg prep e sc w lower D U P(YhkN _ _ Pk)(YhkO _ _ Pk)Ro Name Eq Enter Run Rc Mc0 G Route(eq_sym Data)CE WP Time)as(_&Fr&_&Root&L152&L160&Act&K112).
pose proof(YhkS input ctxt s0 k o ls rt t child msg prep e sc w lower D U P Pk Ro Name Eq Enter Run Rc Mc0 G Route(eq_sym Data)CE WP Time)as ScanF.
destruct Root as(b1&b2&b3&b4&b5&b6&b7&b8&b9&b10&b11&a1&a2&_&_&Links).
destruct ScanF as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&Sc&Ix&B88&Pk1&Cover&Opk&BsA&ArrF&Jp&StP&RdP&JbP).
assert(Plinks:Yv3 prep bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child).
{ split;[|split;[exact Links|exact(conj L152 L160)]].
exact(Yen prep bs tx msg fence first owns _ Cover(proj1 Sc)). }
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
pose proof(YiOA input ctxt s0 k prep depth entry lower D U P Cases At ltac:(lia)Step Same Visit)as Key0.
pose proof(reached_trans _ _ _ _ _ _ Ren Visit)as Rentry.
destruct(Yhha input ctxt s0 k entry gate D Rentry Pre Key0)as(written&second&Base&Order&Pair&W&Sf&H&Fg).
pose proof(path_mapped _ _ _ _ Mc(Y8 _ _ _ _ Pre))as Mg.
pose proof(path_mapped _ _ _ _ Mg(Y8 _ _ _ _ Ghead))as Mh.
assert(DomC:memaddrs entry=memaddrs prep)by(rewrite(proj2 Mc),(proj2 Mp);reflexivity).
assert(BeC:be entry=be prep)by exact(reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Step Visit)).
pose proof(Yz2 prep entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mp(f_equal fst SameE)(f_equal snd SameE)DomC BeC Own(conj Sc Ix))as ScanC.
assert(Pentry:Yv3 entry bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child)by exact(YfpU prep entry _ _ _ _ _ _ _ _ _ _ _ _ _ Fr(f_equal snd SameE)DomC BeC(fun a _ _=>f_equal(fun m=>m a)(f_equal fst SameE))Plinks).
pose proof Pair as(top&aa&bb&Ht&Alh&Limh&_).
pose proof(Yhhh entry gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child written top Pentry Fg H Ht Alh Limh Fr)as Pgate.
destruct(YfpH entry gate bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first written top owns Mc(proj1 ScanC)(proj2 ScanC)B88 H Fg Ht Alh Limh)as(Directory&Sep&Lookup&IndexCover).
pose proof(YfpM written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns gate top Base Pair Ht Directory Lookup IndexCover)as InitialLayout.
pose proof(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Directory)as Sg.
assert(SiteE:reached YcL entry Yg9 head)by exact(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Pre)(Y8 _ _ _ _ Ghead)).
assert(Rhead:reached QG.entry_call start Yg9 head)by exact(reached_trans _ _ _ _ _ _ Rentry SiteE).
assert(ActC:FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child))by(rewrite(f_equal snd SameE:globals entry=globals prep);exact Act).
assert(Outside:forall a,YjO1 child msg a ->w2n a+8<=w2n written \/w2n Yy<=w2n a).
{ pose proof(proj1 Pentry)as(hpR&_&_&_&HR&_&_&_&_&_&MsgR&TopR&_).
assert(Ew:hpR=written)by exact(Yne _ _ _ HR H);subst hpR.
pose proof(proj1 Fr)as Lw;change(w2n Yy<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
intros a[->|[->|[->|[->| ->]]]].
1-3:right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
all:left;rewrite Yq by(pose proof(w2n_lt written);lia);lia. }
destruct(YfvA input ctxt s0 k entry D Rentry)as(st&bsF&wsF&Vst&FromSt&Room&Sp&Keys).
assert(Pre0:owns(n2w 88)(w2n bs+80-88))by exact(Cover _ _(Ylb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
pose proof(proj1(proj1 ScanC))as(hc9&os9&fs9&wr9&Hc9&Alc9&Limc9&BsTx9&TxF9&FM9&MF9&FH9&Gbs9&Gts9&_&_&_&_&_&Bounds9).
pose proof(Yne _ hc9 written Hc9 H)as Ehc9;subst hc9.
assert(EbF:bsF=bs)by(pose proof(proj1(Keys _ _ FromSt))as K0;rewrite Gbs9 in K0;injection K0 as E0;exact(eq_sym E0)).
subst bsF.
destruct(YyF input ctxt s0 k st YcL entry bs tx D Vst FromSt Gbs9 Gts9 BsTx9)as(log0&KL9&LT9&Jst9).
assert(KeepJ:forall key p0 u0,Y90 key ->reached Yev st p0 u0 ->FLOOKUP(globals u0)key=FLOOKUP(globals st)key).
{ intros key0 p0 u0[Stable All]R0;exact(proj2(Yaf _ _ All _ _ _ _(YN _ _(proj1 M)_ _ Vst)Stable R0)). }
destruct journal_globals_fixed as(JournalK&CapacityK).
assert(Jcall:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal snd SameE:globals entry=globals prep);exact Jp).
pose proof(KeepJ _ _ _ JournalK FromSt)as Kc9;rewrite Jcall,Jst9 in Kc9;injection Kc9 as E09;subst log0.
assert(BsH:w2n bs<=w2n Yy)by lia.
pose proof(Yk3 bs BsH)as KLo.
destruct(Yyj start st M Base0 Vst)as(buf09&actual9&stop09& (Gj9&_&Cap9&_) &_).
assert(OwnKb:owns(YE bs)64).
{ apply Cover;unfold YS,Yai,YdP,YbE,journal_output_regions,YLt,YcuX;left;left;right;right;right;left;left;left;split;reflexivity. }
assert(OwnLog:owns log YP).
{ apply Cover;unfold YS,Yai,YdP,YbE,journal_output_regions,YLt,YcuX;left;left;right;right;right;left;right;split;reflexivity. }
destruct(Bounds9 _ _ OwnKb)as(_&_&KW).
destruct(Bounds9 _ _ OwnLog)as(_&_&JWl).
destruct(Ycvj input ctxt s0 k st D Vst)as(bs0&nib&Gb&Gn&RoomN).
pose proof(path_mapped _ _ _ _ M Vst)as Mst.
assert(Bs0:bs0=bs)by(pose proof(proj1(Keys Yev st ltac:(constructor)))as Kb;rewrite Gb in Kb;injection Kb as E0;exact E0).
subst bs0.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
assert(NibK:forall p0 u,reached Yev st p0 u ->FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ intros p0 u R0;rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Mst)Stable R0));exact Gn. }
assert(Scall:storage_before entry tx fence).
{ apply(YFx prep entry tx fence StP DomC);[rewrite(f_equal snd SameE:globals entry=globals prep);reflexivity|intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst SameE))]. }
assert(Sgate:storage_before gate tx fence).
{ apply(YFx entry gate tx fence Scall(proj1(proj2 Fg))).
- pose proof(proj1 Sg)as(hH&_&_&_&_&_&_&_&_&_&_&_&_&GtsH&_);rewrite GtsH,Gts9;reflexivity.
- intros cS LoS HiS;apply(proj2(proj2(proj2(proj2 Fg))));left;lia. }
assert(Rgate:Ydl gate tx).
{ pose proof Fg as(_&DomH&BeH& (hp0&top0&Hp0&Ht0&Le0) &KeepH).
pose proof(Yne _ hp0 written Hp0 H)as E0;subst hp0.
apply(YHz entry gate tx written top0(YhkL prep entry tx RdP(f_equal fst SameE)(f_equal snd SameE)DomC BeC)H Ht0 Le0 DomH BeH ltac:(lia)).
intros a Ha;apply KeepH;left;exact Ha. }
assert(Jgate:YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns gate).
{ split;[split;[exact InitialLayout|split;[exact(conj Sg Sep)|split;[exact Pair|]]]|exact(conj Pgate(conj Sgate Rgate))].
intros a _;exact(eq_sym(f_equal(fun m=>m a)(f_equal fst SameH))). }
assert(DomH:memaddrs head=memaddrs gate)by(rewrite(proj2 Mh),(proj2 Mg);reflexivity).
pose proof(reached_byte_order _ _ _ _(Y8 _ _ _ _ Ghead))as BeH.
exists st,child,written,second,bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,stop,msg,fence,first,owns,wsF,nib,top.
split;[exact W|split;[exact Sf|constructor]].
all:try assumption.
- exact(reached_trans _ _ _ _ _ _ FromSt SiteE).
- exact(reached_trans _ _ _ _ _ _ Visit SiteE).
- exact(proj1 Mc).
- intros p0 u0 R0;exact(conj(proj1(Keys p0 u0 R0))(conj(proj2(Keys p0 u0 R0))(NibK p0 u0 R0))).
- intros q u Rq;pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ entry _ _(proj1 Mc)delegation_keeps_active(reached_trans _ _ _ _ _ _ SiteE Rq)))as G0.
unfold YF;rewrite G0;exact ActC.
- intros b0 len[A|(-> & ->)];[exact(Cover b0 len A)|exact Opk].
- lia.
- lia.
- lia.
- lia.
- intros q u R0;pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ FromSt SiteE)R0)as Full.
unfold YbC;rewrite(KeepJ _ _ _ JournalK Full),(KeepJ _ _ _ CapacityK Full);split;auto.
- unfold Ya in*;rewrite(LocH _(or_introl eq_refl));exact W.
- unfold Ya in*;rewrite(LocH _(or_intror eq_refl));exact Sf.
- lia.
- unfold Yn in*;rewrite(f_equal snd SameH:globals head=globals gate);exact Ht.
- exact(YjO3 head child written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns gate head Mg Pre0 ltac:(lia)SameH DomH BeH Jgate).
Qed.
End Qcxw.
Module Qcxx.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QJ Qaq Qbo Qaj QN SiteTracker Qf0 QaV.
Open Scope N_scope.
Import QQ Qac QY Qbk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj Qac QQ QG QJ Qaq QY.
Open Scope N_scope.
Import Qf5 Qbf Qdb QN QT Qbo QaV QcK Qbk.
Import QpI Qb4B SiteTracker Qdx Qab Qaj.
Local Opaque evaluate Yi guestAst.
Import QCS.
Local Opaque evaluate Yi guestAst.
  Lemma YjO5 {F} n p(s:state 64 F)q u:mapped s ->arithmetic_read_only(arithmetic_reader n)p=true ->child_run p s q u ->exists m,arithmetic_read_only(arithmetic_reader m)q=true/\Yx u=Yx s.
Proof.
intros Ms Ok Edge.
assert(Bd:forall f xs b ls rt,QJ.entry_call s f xs b ls rt ->arithmetic_reader n f=true ->exists m,arithmetic_read_only(arithmetic_reader m)b=true).
{ intros f xs b ls rt(vs&_&Look&_)Rd;rewrite(proj1 Ms)in Look;destruct n as[|n];[discriminate Rd|];cbn[arithmetic_reader]in Rd.
unfold lookup_code in Look;destruct(FLOOKUP Yi f)as[[ps[b0 sh]]|];[|discriminate Rd].
destruct(_&&_)%bool in Look;[injection Look as<- _ _;exists n;exact Rd|discriminate Look]. }
assert(Dn:forall f xs b ls rt o t,QJ.entry_call s f xs b ls rt ->arithmetic_reader n f=true ->evaluate(b,set_locals ls(dec_clock s))=(o,t) ->Yx t=Yx s).
{ intros f xs b ls rt o t(vs&_&Look&_)Rd E;rewrite(proj1 Ms)in Look.
exact(Yb3 n f Rd _ _ _ _ Look(set_locals ls(dec_clock s))t o(proj1 Ms)E). }
destruct Edge;cbn[arithmetic_read_only]in Ok;repeat rewrite andb_true_iff in Ok.
- exists n;split;[exact Ok|reflexivity].
- exists n;split;[exact(proj1 Ok)|reflexivity].
- exists n;split;[exact(proj2 Ok)|exact(YdJ _(Yb3 n)p(proj1 Ok)_ _ _(proj1 Ms)H)].
- exists n;split;[destruct(negb _);tauto|reflexivity].
- assert(R:arithmetic_reader n f=true)by(destruct kind as[[[[[|]nm]|][h|]]|];try discriminate;exact Ok).
destruct(Bd _ _ _ _ _ H R)as(m&K);exists m;exact(conj K eq_refl).
- destruct(Bd _ _ _ _ _ H(proj1 Ok))as(m&K);exists m;exact(conj K eq_refl).
- exists n;split;[exact Ok|reflexivity].
- exists n;split;[exact Ok|exact(YdJ _(Yb3 n)p Ok(dec_clock s)_ _(proj1 Ms)H2)].
- exfalso;destruct dst as[[[|]nm]|];discriminate Ok.
- exists n;split;[exact(proj2 Ok)|exact(Dn _ _ _ _ _ _ _ H(proj1 Ok)H0)].
Qed.
Theorem reader_site {F} n p(s:state 64 F)q u:mapped s ->arithmetic_read_only(arithmetic_reader n)p=true ->reached p s q u ->Yx u=Yx s.
Proof.
intros Ms Ok At.
assert(G:exists m,arithmetic_read_only(arithmetic_reader m)q=true/\Yx u=Yx s).
{ induction At as[|a x q u At IH Edge];[exists n;exact(conj Ok eq_refl)|].
destruct IH as(m&Om&E).
destruct(YjO5 m a x q u(path_mapped _ _ _ _ Ms At)Om Edge)as(j&Oj&E2);exists j;exact(conj Oj(eq_trans E2 E)). }
destruct G as(_&_&E);exact E.
Qed.
Lemma YjO6 {F} p(s:state 64 F)q u:mapped s ->YmL p=true ->reached p s q u ->Yx u=Yx s.
Proof.
intros Ms Ok;exact(reader_site 0 p s q u Ms Ok).
Qed.
Section Tree.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(cut:N)(phrase:prog 64->bool)(leaf:funname->bool).
Hypothesis M:mapped start.
Hypothesis Same:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Atom:forall a u r z,phrase a=true ->reached root start a u ->evaluate(a,u)=(r,z) ->YaX r ->cut<=clock z ->P u ->P z.
Hypothesis Terminal:forall a f xs u b ls rt r z,leaf f=true ->reached root start a u ->YJ a f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(r,z) ->Yah r ->cut<=clock z ->P call ->P z.
Definition YjO7 q u:=exists a v,phrase a=true/\reached root start a v/\cut<=clock v/\P v/\reached a v q u.
Definition YgG2 q u:=exists a v f xs b ls rt,leaf f=true/\reached root start a v/\YJ a f xs/\ QJ.entry_call v f xs b ls rt/\let call:=set_locals ls(dec_clock v)in cut<=clock call/\P call/\reached b call q u.
Lemma same_site p s q u:mapped s ->reached p s q u ->Yx u=Yx s ->P s ->P u.
Proof.
intros Ms At E Ps;pose proof(path_mapped _ _ _ _ Ms At)as Mu.
refine(Same s u Ms E _(reached_byte_order _ _ _ _ At)Ps);rewrite(proj2 Mu),(proj2 Ms);reflexivity.
Qed.
Lemma YjO8 fuel p s q u:reached root start p s ->Yfm(fun a=>phrase a||YmL a)(phrase_tree_check phrase leaf fuel)p=true ->P s ->reached p s q u ->cut<=clock u -> (lreach p s q u/\Yfm(fun a=>phrase a||YmL a)(phrase_tree_check phrase leaf fuel)q=true/\P u) \/YiOw p s P cut(fun a=>phrase a||YmL a)q u \/YiOx p s P cut(phrase_tree_check phrase leaf fuel)q u.
Proof.
intros Outer Check Ps At Cut;pose proof(path_mapped _ _ _ _ M Outer)as Ms.
refine(YiOy p s P cut(fun a=>phrase a||YmL a)(phrase_tree_check phrase leaf fuel)Ms Same _ _ q u Check Ps At Cut).
- intros a x o t Hit Lex E Fl Ct Px;pose proof(Y8 _ _ _ _ Lex)as Ra;apply orb_true_iff in Hit as[H|H].
+exact(Atom a x o t H(reached_trans _ _ _ _ _ _ Outer Ra)E Fl Ct Px).
+pose proof(path_mapped _ _ _ _ Ms Ra)as Mx;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x t Mx(YdJ no_reads Yh3 a H x t o(proj1 Mx)E)D B Px).
- intros a f xs x b ls rt o t Hit Lex Here Enter call E Fl Ct Px.
exact(Yep6 root start P cut phrase leaf M Same Atom Terminal fuel a f xs x b ls rt o t Hit(reached_trans _ _ _ _ _ _ Outer(Y8 _ _ _ _ Lex))Here Enter E Fl Ct Px).
Qed.
Theorem YjO9 fuel p s q u:reached root start p s ->Yfm(fun a=>phrase a||YmL a)(phrase_tree_check phrase leaf fuel)p=true ->P s ->reached p s q u ->cut<=clock u ->P u \/YjO7 q u \/YgG2 q u.
Proof.
revert p s;induction fuel as[|n IH];intros p s Outer Check Ps At Cut;pose proof(path_mapped _ _ _ _ M Outer)as Ms.
all:destruct(YjO8 _ p s q u Outer Check Ps At Cut)as[(_&_&Pu)|[(a&v&Hit&Lex&Cv&Pv&In)|(a&v&f&xs&b&ls&rt&Hit&Lex&Here&Enter&Cv&Pv&In)]].
all:try solve[left;exact Pu].
1,3:pose proof(Y8 _ _ _ _ Lex)as Ra;apply orb_true_iff in Hit as[Hit|Pure]; [right;left;exists a,v;split;[exact Hit|split;[exact(reached_trans _ _ _ _ _ _ Outer Ra)|auto]] |left;pose proof(path_mapped _ _ _ _ Ms Ra)as Mv;exact(same_site a v q u Mv In(YjO6 a v q u Mv Pure In)Pv)].
all:pose proof(Y8 _ _ _ _ Lex)as Ra;pose proof(Ybz _ _ _ _ _ _ _ _ _ Ra Here Enter)as Rb;pose proof(path_mapped _ _ _ _ Ms Rb)as Mb;cbn[phrase_tree_check]in Hit;destruct(leaf f)eqn:Lf in Hit; [right;right;exists a,v,f,xs,b,ls,rt;split;[exact Lf|split;[exact(reached_trans _ _ _ _ _ _ Outer Ra)|split;[exact Here|split;[exact Enter|split;[exact Cv|split;[exact Pv|exact In]]]]]]|].
all:pose proof Enter as(vs&Args&Look&Tick);rewrite(proj1(path_mapped _ _ _ _ Ms Ra))in Look;unfold lookup_code in Look.
all:destruct(arithmetic_reader 8 f)eqn:Rd in Hit;[left|].
1,3:cbn[arithmetic_reader]in Rd;destruct(FLOOKUP Yi f)as[[ps[b0 sh]]|];[|discriminate Rd];destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look];exact(same_site b0 _ q u Mb In(reader_site 7 b0 _ q u Mb Rd In)Pv).
- discriminate Hit.
- destruct(FLOOKUP Yi f)as[[ps[b0 sh]]|];[|discriminate Hit].
destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
exact(IH b0 _(reached_trans _ _ _ _ _ _ Outer Rb)Hit Pv In Cut).
Qed.
End Tree.
End Qcxx.
Module Qcxy.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import words.
Import panSem panProps.
Import finite_map.
Import Qf0 Qac QQ QG Qaf QJ Qaq QY Qf5 QN QT Qbo QaV QpI Qb4B SiteTracker Qdx Qab Qaj QcK Qb1b QCS Qcxx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YjOA(q:prog 64):bool:=match q with While _ _=>false|_=>true end.
Section Tick.
Variable site:prog 64->bool.
Definition YjOB(c:prog 64):bool:=forallb(fun x=>negb(site x))(List.tl(ep_subs c)).
Hypothesis Table:forallb(fun e=>YjOB(fst(snd(snd e))))(functions guestAst)=true.
Hypothesis Loops:forall g b,site(While g b)=false.
Lemma YjOC f ps body sh:FLOOKUP Yi f=Some(ps,(body,sh)) ->YjOB body=true.
Proof.
assert(X:forall fs,forallb(fun e:funname*(list(varname*shape)*(prog 64*shape))=>YjOB(fst(snd(snd e))))fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(body,sh)) ->YjOB body=true).
{ intros fs All D;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate];injection D as ->.
apply ALOOKUP_In in H;apply List.in_rev in H;exact(proj1(forallb_forall _ _)All _ H). }
exact(X _ Table).
Qed.
Lemma YjOD {F} c(v:state 64 F)q u:ep_lchild c v q u ->YjOB c=true ->YjOB q=true/\site q=false.
Proof.
intros Edge Ok.
assert(Sub:forall x,In x(List.tl(ep_subs c)) ->site x=false).
{ intros x In;apply Bool.negb_true_iff;exact(proj1(forallb_forall _ _)Ok x In). }
assert(Use:(forall x,In x(ep_subs q) ->In x(List.tl(ep_subs c))) ->YjOB q=true/\site q=false).
{ intro All;split;[|exact(Sub _(All _(Ydqn _)))].
apply forallb_forall;intros x In;apply Bool.negb_true_iff,Sub,All.
destruct q;cbn[ep_subs List.tl]in In|-*;right;exact In. }
destruct Edge;try(apply Use;intros y In;cbn[ep_subs List.tl];try(apply in_or_app;auto);auto;fail).
- apply Use;intros y In;cbn[ep_subs List.tl];apply in_or_app;destruct(negb _);auto.
- split;[exact Ok|apply Loops].
Qed.
Lemma YjOE {F} p(s:state 64 F)q u:panSem.code s=Yi ->YjOB p=true ->reached p s q u ->YjOB q=true.
Proof.
intros C Ok At;induction At as[|c v q u At IH Edge];[exact Ok|].
destruct(Ydqm _ _ _ _ Edge)as[Lex|(f&xs&ls&rt&Here&Enter&_)];[exact(proj1(YjOD _ _ _ _ Lex IH))|].
destruct Enter as(vs&_&Look&_);unfold lookup_code in Look;rewrite(YN _ _ C _ _ At)in Look.
destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:D;[|discriminate Look].
destruct(_&&_)%bool in Look;[injection Look as<- _ _;exact(YjOC _ _ _ _ D)|discriminate Look].
Qed.
Theorem YjOF {F} p(s:state 64 F)q u:panSem.code s=Yi ->YjOB p=true ->reached p s q u ->site q=true -> (q=p/\u=s) \/exists c v f xs ls rt,reached p s c v/\YJ c f xs/\QJ.entry_call v f xs q ls rt/\u=set_locals ls(dec_clock v) /\clock v=clock u+1.
Proof.
intros C Ok At Want;destruct At as[|c v q u At Edge];[left;auto|right].
destruct(Ydqm _ _ _ _ Edge)as[Lex|(f&xs&ls&rt&Here&Enter&Eq)].
{ pose proof(proj2(YjOD _ _ _ _ Lex(YjOE _ _ _ _ C Ok At)))as No;rewrite Want in No;discriminate No. }
exists c,v,f,xs,ls,rt;split;[exact At|split;[exact Here|split;[exact Enter|split;[exact Eq|]]]].
destruct Enter as(vs&_&_&Alive);rewrite Eq;cbn[set_locals dec_clock set_clock clock];lia.
Qed.
Lemma YjOG {F} p(s:state 64 F)q u:panSem.code s=Yi ->YjOB p=true ->site p=false ->reached p s q u ->site q=true ->clock u+1<=clock s.
Proof.
intros C Ok Np At Want;destruct(YjOF p s q u C Ok At Want)as[(-> &_)|(c&v&f&xs&ls&rt&Rv&_&_&_&T)].
- rewrite Want in Np;discriminate Np.
- pose proof(YefX _ _ _ _ Rv);lia.
Qed.
Section Trees.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(cut:N)(phrase:prog 64->bool)(leaf:funname->bool).
Hypothesis M:mapped start.
Hypothesis Same:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Atom:forall a u r z,phrase a=true ->reached root start a u ->evaluate(a,u)=(r,z) ->YaX r ->cut<=clock z ->P u ->P z.
Hypothesis Terminal:forall a f xs u b ls rt r z,leaf f=true ->reached root start a u ->YJ a f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(r,z) ->Yah r ->cut<=clock z ->P call ->P z.
Theorem YjOH fuel q u:YjOB root=true ->Yfm(fun a=>phrase a||YmL a)(phrase_tree_check phrase leaf fuel)root=true ->P start ->reached root start q u ->cut<=clock u+1 ->site q=true ->P u \/YjO7 root start P cut phrase q u \/YgG2 root start P cut leaf q u.
Proof.
intros Free Check Ps At Cut Want.
destruct(YjOF root start q u(proj1 M)Free At Want)as[(_& ->)|(c&v&f&xs&ls&rt&Rv&Here&Enter&Eq&Tick)];[left;exact Ps|].
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
pose proof(Ybz _ _ _ _ _ _ _ _ _(reached_root c v)Here Enter)as Step;rewrite<-Eq in Step.
destruct(YjO9 root start P cut phrase leaf M Same Atom Terminal fuel root start c v(reached_root _ _)Check Ps Rv ltac:(lia))as[Pv|[(a&x&Hit&Ra&Cx&Px&In)|(a&x&g&ys&b&l1&r1&Hit&Ra&Hg&Eg&Cx&Px&In)]].
- left;exact(Same v u Mv ltac:(rewrite Eq;reflexivity)ltac:(rewrite Eq;reflexivity)ltac:(rewrite Eq;reflexivity)Pv).
- right;left;exists a,x;exact(conj Hit(conj Ra(conj Cx(conj Px(reached_trans _ _ _ _ _ _ In Step))))).
- right;right;exists a,x,g,ys,b,l1,r1;exact(conj Hit(conj Ra(conj Hg(conj Eg(conj Cx(conj Px(reached_trans _ _ _ _ _ _ In Step))))))).
Qed.
End Trees.
Section Lexical.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)(cut:N)(phrase:prog 64->bool)(callee:funname->bool).
Hypothesis M:mapped en.
Hypothesis Same:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Atom:forall a s o t,phrase a=true ->lreach root en a s ->evaluate(a,s)=(o,t) ->YaX o ->cut<=clock t ->P s ->P t.
Hypothesis Calls:forall a f xs u b ls rt o t,callee f=true ->lreach root en a u ->YJ a f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->cut<=clock t ->P call ->P t.
Definition YjOI q u:=exists a v,phrase a=true/\lreach root en a v/\cut<=clock v/\P v/\reached a v q u.
Definition YjOJ q u:=exists a v f xs b ls rt,callee f=true/\lreach root en a v/\YJ a f xs/\ QJ.entry_call v f xs b ls rt/\let call:=set_locals ls(dec_clock v)in cut<=clock v/\P call/\reached b call q u.
Theorem YjOK q u:YjOB root=true ->Yfm phrase callee root=true ->P en ->reached root en q u ->cut<=clock u+1 ->site q=true -> (q=root/\u=en) \/YjOI q u \/YjOJ q u.
Proof.
intros Free Check Pe At Cut Want.
destruct(YjOF root en q u(proj1 M)Free At Want)as[Eq|(c&v&f&xs&ls&rt&Rv&Here&Enter&Eq&Tick)];[left;exact Eq|right].
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
pose proof(Ybz _ _ _ _ _ _ _ _ _(reached_root c v)Here Enter)as Step.
destruct(YiOy root en P cut phrase callee M Same Atom Calls c v Check Pe Rv ltac:(lia))as[(Lex&Ok&Pv)|[(a&x&Hit&Ra&Cx&Px&In)|(a&x&g&ys&b&l1&r1&Hit&Ra&Hg&Eg&Cx&Px&In)]].
- destruct(phrase c)eqn:Hit.
{ left;exists c,v;split;[exact Hit|split;[exact Lex|split;[lia|split;[exact Pv|rewrite Eq;exact Step]]]]. }
right;exists c,v,f,xs,q,ls,rt;split.
+destruct c;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[Yfm]in Ok;rewrite Hit in Ok.
*lazymatch type of Ok with(match ?k with _=>_ end)=true=>destruct k as[[dst[h|]]|]end;try discriminate;apply andb_true_iff in Ok;exact(proj2 Ok).
*apply andb_true_iff in Ok;exact(proj1 Ok).
+split;[exact Lex|split;[exact Here|split;[exact Enter|split;[lia|split;[exact(Same v(set_locals ls(dec_clock v))Mv eq_refl eq_refl eq_refl Pv)|rewrite Eq;apply reached_root]]]]].
- left;exists a,x;rewrite Eq;exact(conj Hit(conj Ra(conj Cx(conj Px(reached_trans _ _ _ _ _ _ In Step))))).
- right;exists a,x,g,ys,b,l1,r1;rewrite Eq;split;[exact Hit|split;[exact Ra|split;[exact Hg|split;[exact Eg|split;[|split;[exact Px|exact(reached_trans _ _ _ _ _ _ In Step)]]]]]].
cbn[set_locals dec_clock set_clock clock]in Cx;lia.
Qed.
End Lexical.
End Tick.
End Qcxy.
Module QSs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import words.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import panSem.
Import extra.
Import asm.
Import list.
Import alist.
Import Base.
Import panProps.
Import finite_map alist.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import pan_commonProps.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import HostMemory.
Import Ast HostMemory.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import QAi QQt QRa QbKo QS7 QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR LinRel LinDom QBR QzE QJ0 QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1N Qb1M Qb1c Qh5 QlO Qb3z Qas5 Qatg QCf QbJX QJ7 Qb1v Qb1y Qb1r QF4 QFt Qkm QJf Qf9 QbKB QbKT QbKI QbKK QbEv QbFE QoT Q0l Qb1Z QAw Qww QHK Qb12 Qgr QmN QbCq QbCu QbCt QbD3 QbD6 Qee QbDC QkY QgI QYL QiF Qef Qnj Qha Qkb QiP QdO Qr5 Qb3D Qae2 QgM Qwt QdH Qf0 QpE QV0 QEx QR7 Qwz Q1E QfW Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QbFV QPT Qaeg Qarr QbCl QbD0 QbDl Qw2 QbDp QXc Q4G QP5 QnC QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu QfF Qg2 Qil QiK Qar5 QjF QBh Qj5 Q85 QbY QcM QfS QhJ QcH Qc2 QbO Qa2 Qpy QMs QKr Q1c QaP Qa3 QK4 QCO QmZ MessageFields QIY QbM QSF QbF Qbp Qaz Qhl QR6 QH5 Q9z Qagw QbKk Qgk QaCs QhI QiB Qlc QaMx Qah QZJ QarB QbKm Q9K QaT Qau QtK QEM QcDe QbIs QXd QKD Q7E QhA QpI ProtectedGlobal Qat Qa9 Qmv QcDk QbMK QgV QcG QJs QfO QaR QaD Qas Qb3 Qht QcDi QaZp QaX Qqb Qr7 QiN Qap QeG QaH FrameIterationWork RunInvCont SiteEm Qwj PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 Qc0 SiteTracker Qjy Qaj QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qvq Qdx Qk2 QbX QEr Q8O Qaq QyN QG QeQ QiZ Qai Qdc QT QU QaM QQ Qac Qab Qaf QJ QY Qak Qad QN Qby Qca QVk QxM Q9N QcE8 QcT1 Qcxw QcEF QcEE QcEf Q9s QbK1 QcDh QcDg QcDu Qr8 QbJf QcK Qav Q81 Qcxy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S0:=(state 64 HostMemory.HostMemory).
  Definition YjOL(q:prog 64):N:=match q with Seq(panLang.Call _ _(panLang.Load _(Op _[_;panLang.Const c])::_))_=>w2n c|_=>0 end.
Definition Yj2(q g:prog 64):bool:=bool_decide(List.length(ep_subs q)=List.length(ep_subs g)) &&bool_decide(ep_callees q=ep_callees g) &&(YjOL q=?YjOL g).
Definition YjOM:=[Yh guestFn_record_pre_state_read;Yh guestFn_get_account_optional;Yh guestFn_get_pre_state_account_optional;Yh guestFn_get_code;Yh guestFn_jset;Yh guestFn_destroy_storage;Yh guestFn_modify_state_commit;Yh guestFn_get_account;Yh guestFn_warm_address].
Definition Yz6(q:prog 64):bool:=YjOA q&&existsb(Yj2 q)YjOM.
  Definition YjON(q:prog 64):bool:=existsb(fun x=>match x with panLang.Store _(Var _ _)=>true|_=>false end)(ep_subs q).
Definition setter_body(q:prog 64):bool:=YjOA q&&(Yj2 q(Yh guestFn_set_code) ||(Yj2 q(Yh guestFn_increment_nonce) &&negb(YjON q))).
Definition wide_body(q:prog 64):bool:=Yz6 q||setter_body q.
Lemma YjOO:forallb(fun e=>YjOB Yz6(fst(snd(snd e))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfJU:forallb(fun e=>YjOB wide_body(fst(snd(snd e))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjOP g b:Yz6(While g b)=false.
Proof. reflexivity. Qed.
Lemma YjOQ g b:wide_body(While g b)=false.
Proof. reflexivity. Qed.
Definition call_step(l:list funname):=List.nodup mlstring_eq_dec(l++List.flat_map(fun f=>ep_callees(Ypj f))l).
Definition YjOR:=Eval vm_compute in Nat.iter 14 call_step(strlit "recover_authority"::ep_callees(Yh guestFn_warm_address)).
Definition YjOS(f:funname):bool:=existsb(fun g=>bool_decide(f=g))YjOR.
Lemma YjOT:forallb(YaD wide_body YjOS)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjOU {F} f(s:state 64 F)xs b ls rt q u:YjOS f=true ->panSem.code s=Yi ->QJ.entry_call s f xs b ls rt ->reached b(set_locals ls(dec_clock s))q u ->wide_body q=false.
Proof.
intros Ok C Enter At.
exact(YaR wide_body YjOS YjOT b(set_locals ls(dec_clock s))q u C(YeI wide_body YjOS YjOT s f xs b ls rt C Enter Ok)At).
Qed.
Definition YBP(p:prog 64):list(prog 64):=match p with|Seq a b|If _ a b=>[a;b]|Dec _ _ _ a|DecCall _ _ _ _ a=>[a]|While _ a=>[p;a]|panLang.Call(Some(_,Some(_,(_,a))))_ _=>[a]|_=>[]end.
Lemma YjOV {F} (e:state 64 F)q u:panSem.code e=Yi ->reached(Yh guestFn_warm_address)e q u ->wide_body q=true ->q=Yh guestFn_warm_address/\u=e.
Proof.
intros C At Want;destruct(reached_first_step _ _ _ _ At)as[Eq|(p&s&Edge&In)];[exact Eq|exfalso].
assert(Heads:forallb(excludes_site wide_body YjOS)(YBP(Yh guestFn_warm_address))=true)by(vm_compute;reflexivity).
assert(Calls:forallb YjOS(ep_callees(Yh guestFn_warm_address))=true)by(vm_compute;reflexivity).
assert(Cs:panSem.code s=Yi)by exact(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
assert(X:excludes_site wide_body YjOS p=true).
{ destruct(Ydqm _ _ _ _ Edge)as[Lex|(f&xs&ls&rt&Here&Enter&_)].
- apply(proj1(forallb_forall _ _)Heads);destruct Lex;cbn[YBP List.In];auto;destruct(negb _);auto.
- refine(YeI wide_body YjOS YjOT e f xs p ls rt C Enter _).
apply(proj1(forallb_forall _ _)Calls);exact(Ydqq _ _ _ _(Ydqn _)Here). }
rewrite(YaR wide_body YjOS YjOT p s q u Cs X In)in Want;discriminate Want.
Qed.
Definition YjOW(key:word 64)(head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(u:S0):= ((Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns u(fun b len=>b=key/\len=24) /\ (registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbA u msg) /\ Yjf u written second/\forall a,YjO1 child msg a ->memory u a=memory head a) /\ Yv3 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child/\storage_before u tx fence/\Ydl u tx) /\ Y7 u bs tx msg fence first(Yk7 owns key).
Definition key_words(key:word 64):=w2n key+20<=dimword 64/\forall a,YcI key 20 a ->YD key 24 a.
Definition YjOX:=[Y4p;YFl;YflH;Yng;YflI;Seq YTm Y9B;Y9B;YflJ;Assign Local(strlit "authority")(Var Local(strlit "rec"));panLang.Skip;YflC;YTm;Seq(If YflB Yjr panLang.Skip)YflC;If YflB Yjr panLang.Skip].
Lemma YjOY q r:List.In r YjOX ->q=r ->wide_body q=true ->False.
Proof.
assert(X:forallb(fun q=>negb(wide_body q))YjOX=true)by(vm_compute;reflexivity).
intros I ->Want;pose proof(proj1(forallb_forall _ _)X r I)as Y;cbv beta in Y;rewrite Want in Y;discriminate Y.
Qed.
Lemma YjOZ {F} root(en:state 64 F)g p q s w:reached root en(If g p q)s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->reached root en p s.
Proof.
intros At V Nz;refine(reached_child _ _ _ _ _ _ At _);pose proof(QJ.branch_run g p q s w V)as Br.
destruct(bool_decide(w=n2w 0))eqn:Z in Br;[apply bool_decide_spec in Z;contradiction|exact Br].
Qed.
Lemma guard_word {F}(m:state 64 F)w:eval m YflB=Some(ValWord w) ->exists key,Ya m(strlit "authority")key.
Proof.
unfold YflB;cbn[eval lookup_kvar];intro V;unfold Ya.
destruct(FLOOKUP(locals m)(strlit "authority"))as[[[key]| |]|];try discriminate V;exists key;reflexivity.
Qed.
Theorem selection_sites input ctxt s0 k(depth after entry st head:S0)(child written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop)(wsF nib initial:word 64)(cut:N)(s:S0)q u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->delegation_context start depth after entry st head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns wsF nib initial ->lreach Yg9 head Y4p s ->YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s ->reached Y4p s q u ->cut<=clock u+1 ->wide_body q=true -> (exists mid ls rt,reached Yg9 head YTm mid/\QJ.entry_call mid(strlit "warm_address")[Var Local(strlit "rec")](Yh guestFn_warm_address)ls rt/\ YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns mid/\q=Yh guestFn_warm_address/\u=set_locals ls(dec_clock mid)) \/ (exists env key,reached Yg9 head(Yh guestFn_validate_authorization_checks)env/\Ya env(strlit "authority")key/\key_words key/\ YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns env/\Y7 env bs tx msg fence first(Yk7 owns key) /\ reached(Yh guestFn_validate_authorization_checks)env q u) \/ (exists m key,lreach Yg9 head Yjr m/\Ya m(strlit "authority")key/\key_words key/\ YjOW key head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns m/\reached Yjr m q u).
Proof.
intros D start U P Ctx Lex Js At Cut Want.
pose proof Ctx as Ctx0;destruct Ctx0 as[dc_head0 dc_st0 dc_st_head0 dc_depth0 dc_after0 dc_layout0 dc_depth_head0 dc_code0 dc_entry_head0 dc_ws0 dc_nib0 dc_sponge0 dc_bs0 dc_keys0 dc_active0 dc_regions0 dc_sub0 dc_packet0 dc_frame0 dc_arr0 dc_floor0 dc_written0 dc_order0 dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_key_written0 dc_log_lo0 dc_log_hi0 dc_log_arr0 dc_log_written0 dc_journal0 dc_has_written0 dc_has_second0 dc_fence0 dc_initial0 dc_initial_cap0 dc_outside0 dc_joint0].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Y8 _ _ _ _ Lex)as Rsite.
pose proof(reached_trans _ _ _ _ _ _ dc_head0 Rsite)as Rs0.
pose proof(path_mapped _ _ _ _ M Rs0)as Ms.
pose proof(path_mapped _ _ _ _ M dc_head0)as Mh.
assert(OwnB:owns bs 80)by(apply dc_regions0;left;left;left;auto).
assert(OwnT:owns tx 72)by(apply dc_regions0;left;right;auto).
assert(OwnF:owns fence(w2n first-w2n fence))by exact(dc_regions0 fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl))).
assert(Pre:owns(n2w 88)(w2n bs+80-88))by exact(dc_regions0 _ _(Ylb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
assert(OwnK:owns(YE bs)64).
{ apply dc_regions0;unfold YS,Yai,YdP,YbE,journal_output_regions,YLt,YcuX;left;left;right;right;right;left;left;left;split;reflexivity. }
assert(Ord:w2n written<=w2n second)by lia.
destruct selection_shapes as(_&_&_&_&Shape&_).
assert(Rtest:reached Yg9 head YFl s).
{ pose proof Rsite as R1;rewrite Shape in R1;exact(reached_child _ _ _ _ _ _ R1(QJ.seq_left_run _ _ _)). }
rewrite Shape in At;destruct(YiOz _ _ _ _ _ At)as[Eq|[Test|(m&Sel&Rest)]].
{ exfalso;apply(YjOY q Y4p);[unfold YjOX;cbn[List.In];tauto|rewrite Shape;exact Eq|exact Want]. }
-   destruct selection_ast as(A&B&C&Dd&E&G).
rewrite A in Test;destruct(YiP0 _ _ _ _ _ _ Test)as[Eq|(w1&V1& [(Nz1&T1)|(_&T1)])].
{ exfalso;apply(YjOY q YFl);[unfold YjOX;cbn[List.In];tauto|rewrite A;exact Eq|exact Want]. }
2:{ exfalso;exact(YjOY q panLang.Skip ltac:(unfold YjOX;cbn[List.In];tauto)(YiP5 _ _ _ T1)Want). }
assert(R1:reached Yg9 head YflH s)by(rewrite A in Rtest;exact(YjOZ _ _ _ _ _ _ _ Rtest V1 Nz1)).
rewrite B in T1;destruct(YiP0 _ _ _ _ _ _ T1)as[Eq|(w2&V2& [(Nz2&T2)|(_&T2)])].
{ exfalso;apply(YjOY q YflH);[unfold YjOX;cbn[List.In];tauto|rewrite B;exact Eq|exact Want]. }
2:{ exfalso;exact(YjOY q panLang.Skip ltac:(unfold YjOX;cbn[List.In];tauto)(YiP5 _ _ _ T2)Want). }
assert(R2:reached Yg9 head Yng s)by(rewrite B in R1;exact(YjOZ _ _ _ _ _ _ _ R1 V2 Nz2)).
rewrite C in T2;destruct(YiP2 _ _ _ _ _ _ _ _ T2)as[Eq|(b&ls&rt&Enr&T3)].
{ exfalso;apply(YjOY q Yng);[unfold YjOX;cbn[List.In];tauto|rewrite C;exact Eq|exact Want]. }
destruct T3 as[T3|(val&z&Ev&Sh1&Sh2&T3)].
{ rewrite(YjOU(strlit "recover_authority")s _ _ _ _ q u ltac:(vm_compute;reflexivity)(proj1 Ms)Enr T3)in Want;discriminate Want. }
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Ylz,One)))by(vm_compute;reflexivity).
pose proof Enr as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(HereR:YJ Yng(strlit "recover_authority")[Yt4])by(rewrite C;split;reflexivity).
pose proof(Ybz _ _ _ _ _ _ _ _ _ R2 HereR Enr)as Rrec.
pose proof(path_mapped _ _ _ _ Mh Rrec)as Mrec.
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in*.
pose proof(YI _ _ _ _ Ev Mrec)as Mz.
assert(Jz:YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns z).
{ exact(Yhj2 input ctxt s0 k head s z child[Yt4]Ylz ls rt _ written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bs pl rows n bo arr tx log buf fence first st bs wsF D(reached_trans _ _ _ _ _ _ dc_head0 Rrec)(reached_trans _ _ _ _ _ _ dc_st_head0 Rrec)dc_ws0 dc_sponge0(fun p0 u0 R=>conj(proj1(dc_keys0 p0 u0 R))(proj1(proj2(dc_keys0 p0 u0 R))))Enr Ev I dc_frame0 OwnF Pre dc_arr0 dc_floor0 dc_written0 Ord(YjO3 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s(set_locals ls(dec_clock s))Ms Pre Ord eq_refl eq_refl eq_refl Js)). }
pose proof(YjO3 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns z mid Mz Pre Ord eq_refl eq_refl eq_refl Jz)as Jmid.
assert(R3:reached Yg9 head YflI mid).
{ rewrite C in R2;exact(reached_child _ _ _ _ _ _ R2(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enr Ev Sh1 Sh2)). }
rewrite Dd in T3;destruct(YiP0 _ _ _ _ _ _ T3)as[Eq|(w3&V3& [(Nz3&T4)|(_&T4)])].
{ exfalso;apply(YjOY q YflI);[unfold YjOX;cbn[List.In];tauto|rewrite Dd;exact Eq|exact Want]. }
2:{ exfalso;exact(YjOY q panLang.Skip ltac:(unfold YjOX;cbn[List.In];tauto)(YiP5 _ _ _ T4)Want). }
assert(R4:reached Yg9 head(Seq YTm Y9B)mid)by(rewrite Dd in R3;exact(YjOZ _ _ _ _ _ _ _ R3 V3 Nz3)).
pose proof(reached_child _ _ _ _ _ _ R4(QJ.seq_left_run _ _ _))as R5.
pose proof(path_mapped _ _ _ _ Mh R5)as Mm.
destruct(YiOz _ _ _ _ _ T4)as[Eq|[T5|(check&Warm&T5)]].
{ exfalso;apply(YjOY q(Seq YTm Y9B));[unfold YjOX;cbn[List.In];tauto|exact Eq|exact Want]. }
{ unfold YTm in T5;destruct(YiP3 _ _ _ _ _ _ T5)as[Eq|(bw&lsw&rtw&Enw&T6)].
{ exfalso;apply(YjOY q YTm);[unfold YjOX;cbn[List.In];tauto|exact Eq|exact Want]. }
pose proof(entry_body _ _ _ _ _ _(proj1 Mm)Enw)as Idb;change(bw=Yh guestFn_warm_address)in Idb;subst bw.
destruct(YjOV(set_locals lsw(dec_clock mid))q u(proj1 Mm)T6 Want)as(Eq&Eu).
left;exists mid,lsw,rtw;exact(conj R5(conj Enw(conj Jmid(conj Eq Eu)))). }
  assert(NzV:val<>ValWord(n2w 0)).
{ intros ->.
assert(V0:eval mid(YflF YflI)=Some(ValWord(n2w 0))).
{ rewrite rec_guard;cbn[eval lookup_kvar];unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;vm_compute;reflexivity. }
rewrite V0 in V3;injection V3 as Ew;exact(Nz3(eq_sym Ew)). }
destruct(call_none _ _ mid check Warm)as(bw&lsw&rtw&vw&zw&Enw&Bodyw&Echeck).
destruct(Yhj1 input ctxt s0 k head s z zw child val bw lsw rtw(Some(panSem.Return vw))Ylz ls rt written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bs pl rows n bo arr tx log buf fence first st bs wsF D(reached_trans _ _ _ _ _ _ dc_head0 R2)(reached_trans _ _ _ _ _ _ dc_st_head0 R2)dc_ws0 dc_sponge0(fun p0 u0 R=>conj(proj1(dc_keys0 p0 u0 R))(proj1(proj2(dc_keys0 p0 u0 R))))dc_frame0 OwnB OwnT OwnF Pre dc_arr0 dc_floor0 dc_written0 Ord Enr Ev NzV(dc_active0 _ _ R3)Enw Bodyw Logic.I Js)as(key&Ek&Jw&KRw&Words).
assert(Hereq:YJ YTm(strlit "warm_address")[Var Local(strlit "rec")])by(split;reflexivity).
pose proof(Ybz _ _ _ _ _ _ _ _ _ R5 Hereq Enw)as Rwarm.
pose proof(YI _ _ _ _ Bodyw(path_mapped _ _ _ _ Mh Rwarm))as Mzw.
assert(Same0:forall x0 y0,mapped x0 ->Yx y0=Yx x0 ->memaddrs y0=memaddrs x0 ->be y0=be x0 ->YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns x0/\Y7 x0 bs tx msg fence first(Yk7 owns key) ->YjO2 head child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns y0/\Y7 y0 bs tx msg fence first(Yk7 owns key)).
{ intros x0 y0 Mx Eq Dm Bm;exact(@Yhit _(fun _ _=>False)head x0 y0 child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns(fun b len=>b=key/\len=24)bs pl rows n bo arr tx log buf fence first Mx Pre Ord Eq Dm Bm). }
destruct(Same0 zw check Mzw ltac:(rewrite Echeck;reflexivity)ltac:(rewrite Echeck;reflexivity)ltac:(rewrite Echeck;reflexivity)(conj Jw KRw))as(Jc&KRc).
pose proof(reached_child _ _ _ _ _ _ R4(QJ.seq_right_run _ _ _ _ Warm))as R6.
pose proof(path_mapped _ _ _ _ Mh R6)as Mck.
assert(Fit:key_words key).
{ split;[|exact Words].
pose proof KRc as(hk&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds key 24(or_intror(conj eq_refl eq_refl)))as(_&_&Kb);pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia. }
rewrite E in T5;destruct(YiP2 _ _ _ _ _ _ _ _ T5)as[Eq|(bv&ll&shape&Env& [T6|(vv&y&Evv&_&_&T6)])].
{ exfalso;apply(YjOY q Y9B);[unfold YjOX;cbn[List.In];tauto|rewrite E;exact Eq|exact Want]. }
2:{ exfalso;rewrite G in T6;destruct(YiP0 _ _ _ _ _ _ T6)as[Eq|(w4&_& [(_&T7)|(_&T7)])].
- apply(YjOY q YflJ);[unfold YjOX;cbn[List.In];tauto|rewrite G;exact Eq|exact Want].
- exact(YjOY q(Assign Local(strlit "authority")(Var Local(strlit "rec")))ltac:(unfold YjOX;cbn[List.In];tauto)(YiP4 _ _ _ _ _ _ T7)Want).
- exact(YjOY q panLang.Skip ltac:(unfold YjOX;cbn[List.In];tauto)(YiP5 _ _ _ T7)Want). }
assert(Fv:FLOOKUP Yi(strlit "validate_authorization_checks")=Some([(strlit "auth",One);(strlit "authority",One)],(Yh guestFn_validate_authorization_checks,One)))by(vm_compute;reflexivity).
destruct(YdG check(strlit "validate_authorization_checks")_ bv ll shape _ _ _ 1%nat(strlit "authority")(Var Local(strlit "rec"))(proj1 Mck)Env Fv eq_refl eq_refl)as(aw& -> &Va&Ka).
assert(Keep:FLOOKUP(locals check)(strlit "rec")=Some(ValWord key)).
{ assert(K0:FLOOKUP(locals check)(strlit "rec")=FLOOKUP(locals mid)(strlit "rec"))by exact(YeO(strlit "rec")(YTm,mid)eq_refl _ _ Warm(or_introl eq_refl)).
rewrite K0;unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;now rewrite Ek. }
cbn[eval lookup_kvar]in Va;rewrite Keep in Va;injection Va as<-.
assert(HereV:YJ Y9B(strlit "validate_authorization_checks")[Yt4;Var Local(strlit "rec")])by(rewrite E;split;reflexivity).
pose proof(Ybz _ _ _ _ _ _ _ _ _ R6 HereV Env)as Rv.
destruct(Same0 check(set_locals ll(dec_clock check))Mck eq_refl eq_refl eq_refl(conj Jc KRc))as(Jv&KRv).
right;left;exists(set_locals ll(dec_clock check)),key;exact(conj Rv(conj Ka(conj Fit(conj Jv(conj KRv T6))))).
-   destruct(YiOz _ _ _ _ _ Rest)as[Eq|[T1|(w&_&T1)]].
{ exfalso;apply(YjOY q(Seq(If YflB Yjr panLang.Skip)YflC));[unfold YjOX;cbn[List.In];tauto|exact Eq|exact Want]. }
2:{ exfalso;refine(YjOY q YflC ltac:(unfold YjOX;cbn[List.In];tauto)_ Want);exact(YiP4 _ _ _ _ _ _ T1). }
destruct(YiP0 _ _ _ _ _ _ T1)as[Eq|(w1&V1& [(Nz1&T2)|(_&T2)])].
{ exfalso;apply(YjOY q(If YflB Yjr panLang.Skip));[unfold YjOX;cbn[List.In];tauto|exact Eq|exact Want]. }
2:{ exfalso;exact(YjOY q panLang.Skip ltac:(unfold YjOX;cbn[List.In];tauto)(YiP5 _ _ _ T2)Want). }
pose proof(YjOG wide_body YfJU YjOQ Yjr m q u(eq_trans(evaluate_code_invariant _ _ _ _ Sel)(proj1 Ms))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)T2 Want)as Cm.
destruct(guard_word m w1 V1)as(key&K).
pose proof(YhiK m key K)as Gv.
assert(Nz:key<>n2w 0).
{ intros ->;rewrite V1 in Gv;injection Gv as Ew;apply Nz1;rewrite Ew;vm_compute;reflexivity. }
pose proof(YhiJ head s(proj1 Mh)Lex)as Zero.
pose proof Js as((LayS&RestS) &PLs).
pose proof(Yhia written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s m key Ms LayS Zero Sel K Nz)as LayK.
destruct(Yhjn input ctxt s0 k head s m depth after child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns bs pl rows n bo arr tx log buf fence first st bs wsF nib key cut D(reached_trans _ _ _ _ _ _ dc_head0 Rtest)dc_st0(reached_trans _ _ _ _ _ _ dc_st_head0 Rtest)dc_depth0 dc_after0 dc_layout0(reached_trans _ _ _ _ _ _ dc_depth_head0 Rtest)U P dc_ws0 dc_nib0 dc_sponge0 dc_bs0 dc_keys0(fun q0 u0 R=>dc_active0 q0 u0(reached_trans _ _ _ _ _ _ Rtest R))dc_sub0 dc_frame0 OwnB OwnT OwnF Pre dc_arr0 dc_floor0 dc_written0 Ord OwnK dc_key_lo0 dc_key_hi0 dc_key_arr0 dc_key_written0 Zero Sel ltac:(lia)K Nz(conj(conj LayK RestS)PLs))as(Jm&KRm&Fit&Words).
assert(LexB:lreach Yg9 head Yjr m).
{ pose proof Lex as P0;rewrite Shape in P0.
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ P0(l_seqr _ _ _ _ Sel))(l_seql _ _ _))as IfAt.
refine(lrs _ _ _ _ _ _ IfAt _);pose proof(l_branch YflB Yjr panLang.Skip m w1 V1)as Br.
destruct(bool_decide(w1=n2w 0))eqn:Z in Br;[apply bool_decide_spec in Z;contradiction|exact Br]. }
right;right;exists m,key;exact(conj LexB(conj K(conj(conj Fit Words)(conj(conj Jm KRm)T2)))).
Qed.
End QSs.
Module Qcxz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import words.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import panSem.
Import extra.
Import asm.
Import list.
Import alist.
Import Base.
Import panProps.
Import finite_map alist.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import pan_commonProps.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import HostMemory.
Import Ast HostMemory.
Import SourceAllocation.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import QAi QQt QRa QbKo QS7 QLM QJZ QLT QLE Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA QCF QAR QCl QCy QDk QOb QOo QOF QNV QOp QOL QxR LinRel LinDom QBR QJ0 QFE QKJ QLB RmdEffect ShaEffect QPe QOR QDq Qke QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QCJ QRY Qwr QCB Qb1K Qb1M Qh5 QlO Qb3z Qas5 Qatg QCf QbJX QJ7 Qb1v Qb1y Qb1r QF4 QFt Qkm QJf QbKB QbKT QbKI QbKK QbEv QbFE QoT Q0l Qb1Z QAw Qww QHK Qb12 Qgr QmN QbCq QbCu QbCt QbD3 QbD6 Qee QbDC QkY QgI QYL QiF Qef Qnj Qha Qkb QiP QdO Qr5 Qb3D Qae2 QgM Qwt QdH Qf0 QpE QV0 QEx QR7 Qwz Q1E QfW Ql5 Q4b QmD QQi Q0m QbFQ QPP QQh Qow Quj QCu Qcs QVW Qkz Qa9G QF7 Qa3C QPT Qarr QbCl QbD0 QbDl QbDp QXc Q4G QP5 QnC QE1 QtL Qadc QwK Qvj Qgp QbCT QbDO QbCW Qfp Qkh Qbu QfF Qg2 Qil QiK Qar5 QjF QBh Qj5 QbY QfS Qa2 Qpy QMs QKr Q1c QaP Qa3 QK4 QCO QmZ MessageFields QIY QbM QSF QbF Qbp QbAR QoL Qhl QR6 Qgk QaCs QhI QiB Qlc QaMx QZJ QarB Q9K QaT QtK QEM QbIs QhA QpI ProtectedGlobal Qat Qa9 Qmv QcDk QbMK QgV QcG QJs Qas QcDi QaZp QaX Qqb Qr7 QiN Qap QeG QaH FrameIterationWork RunInvCont SiteEm PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3 Qdx Qk2 QbX QEr Q8O QeQ QiZ Qdc QT QaM Qab QJ QN Qby QVk QCS QSs QyN Qdg QcK Qb1b QJl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YjOa {F}root(en:state 64 F)q u:reached root en q u ->In q(ep_subs root) \/clock u+1<=clock en.
Proof.
induction 1 as[|p s q u At IH Edge];[left;apply Ydqn|].
pose proof(child_clock p s q u Edge)as Down.
destruct IH as[In|Tick];[|right;lia].
destruct(Ydqm _ _ _ _ Edge)as[Lex|(f&xs&ls&rt&Here&Enter&Eq)].
- left;exact(Ydqo root p q In(Ydqp p s q u Lex)).
- right;destruct Enter as(vs&_&_&Alive).
assert(D:clock u+1<=clock s).
{ rewrite Eq;cbn[set_locals dec_clock set_clock clock];lia. }
pose proof(Qb1b.YefX _ _ _ _ At);lia.
Qed.
Example sites_are_called:forallb(fun p=>negb(wide_body p||Yj2 p YiK))(ep_subs YcL)=true.
Proof. vm_compute;reflexivity. Qed.
Example delegation_is_called:forallb(fun p=>negb(Yj2 p YcL))(ep_subs Ya4)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjOb {F}(entry:state 64 F)q u:reached YcL entry q u ->wide_body q=true ->clock u+1<=clock entry.
Proof.
intros At Want;destruct(YjOa _ _ _ _ At)as[In|Tick];[exfalso|exact Tick].
pose proof(proj1(forallb_forall _ _)sites_are_called q In)as X;cbv beta in X;rewrite Want in X;discriminate X.
Qed.
Lemma YjOc {F}(prep depth entry:state 64 F):reached preparation prep Ya4 depth ->reached Ya4 depth YcL entry ->clock entry+1<=clock prep.
Proof.
intros Step At;pose proof(Qb1b.YefX _ _ _ _ Step)as D.
destruct(YjOa _ _ _ _ At)as[In|Tick];[exfalso|lia].
pose proof(proj1(forallb_forall _ _)delegation_is_called _ In)as X;vm_compute in X;discriminate X.
Qed.
Theorem YjOd {F}(prep depth entry:state 64 F)q u:reached preparation prep Ya4 depth ->reached Ya4 depth YcL entry ->reached YcL entry q u ->wide_body q=true ->clock u+1+1<=clock prep.
Proof. intros A B C W;pose proof(YjOc _ _ _ A B);pose proof(YjOb _ _ _ C W);lia. Qed.
End Qcxz.
Module Qcy0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import panSem.
Import finite_map alist.
Import asm.
Import Parameters.
Import lemmas.
Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import alignment.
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
Import Q9N QcDy QIT Qb3m QVk QbES QbBM QbBJ QbBL Q8R QbR5 QZE Q8x QbBr QbBs QbBu QbBz QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qna Qng Qn2 QnN QAa Q4J Q17 Q8y QoT QPW QPP QQh QVW Qsx Qhj Qem QG2 QHj BBJump BBSwap BBPc BBCopy QyS Qb5y Q9X Q9y Qb5z Qb60 Qjc Q2V QRp RunInvCont QLM QLT QLE QtK QEM QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq QMA Qwt QCF Quj QCl QCy QDk QOb QOo Qxu QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QTA QjJ QRY QSu Qum SiteEm PlacedSites HandlerFam3 Qvw CoreSites2 QvR QpM QsI QxC Qq3 CoreSites3 Qs9 Qk2 Qf9 QJ0 LinDom LinRel QFt QbRO QRk Q7l QbRy Qadj QaMp QCJ QzL Qar1 Qx4 QP2 QF4 QhD QUo QIY Q4G QEx Q8G QdH Qf0 QpE QP5 Q0m QkO QCu MessageFields Qwz Q4b QR7 QmD QQi Qkz Qa9G QF7 Qa3C QbFQ QSF Qae2 Qnj Qy0 QV0 Ql5 QPT Qgr QmN Qot Q1E QbCq QbCu QbCt QfW QbCl QbD0 Qqf QbD6 Qjy Qarr Qee Qe0 QbDl Qqb QbDp QXc QnC QmZ QiN QE1 QtL Quw QiF QYL Qadc QwK Qgp QbCT QbDO Qfp Qkh Qbu Qzr Qil QiK Qar5 QjF QBh Qj5 QhI QfS Qpy QMs QR6 Qvj QaE Q8O QgV QiZ QAR QaCv Qg2 Qaci QKr ReachReturning Q1c QK4 QgI QAw ReachKey Qlc QEr QaMx QAJ QbSU QCO QbSV Qbp QaP QbCQ QbCP Qcs QbCW QbCd BBCall QbCS Qdc QbY QbM QZ6 Qt5 QiP Qhl Qow QOD Qha Qef Qkb FrameIterationWork QUk QgM Qr7 QeG Qww Qa3 QHK Qof Q9x QKL QNI QiB QgE Qb1H QcD7 Qad7 QaN5 Q0u QaI QzZ QBz QAi QQt QRa Qaw QcG QbKo QkY Qas QhN Qgk QaM QaH QfF Qah Qai ProtectedGlobal QhA QS7 QZJ Qdx QcK QpI SiteTracker Qa9 QG QJ Qaf QY QT QN QdO Qb5 QaD Qb3 QaQ QfO Qht QbIj QyN Qa5 Qap Qmv Qbb Qbk QtS QbF QaT Qat Qby Qae QU Qab Qd7 QaX Qa2 Qa7 Qg6 Qad Qaj Qbe QQ QbB QbX QqE Qkf Qvl Qag QJZ Qac QxM QER Qj1 QcDC QcDv QcDz Qcxu Qev.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YjOe(log bo arr tx:word 64):=w2n log+YP<=w2n bo/\w2n bo+88<=w2n arr/\w2n arr+128<=w2n tx.
Definition YjOf {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log buf ws dir floor(packet stop fence first:word 64)owns,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA s msg/\88<=w2n bs/\w2n msg+176<=w2n packet/\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\ owns packet(w2n stop-w2n packet) /\w2n bs<=w2n arr+128/\w2n arr+128<=floor/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\storage_before s tx fence/\Ydl s tx/\YjOe log bo arr tx.
Theorem YjOg {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcT sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YQi start sc bo arr pl rows n bs c protected ->reached YcT sc YhO e ->Yx e=Yx sc ->follows_route Y2B YhO e(Ysd(strlit "process_message"))w ->Yx o=Yx w ->reached QG.entry_call start root_open o ->w2n bs<=w2n arr+128 -> (forall log,FLOOKUP(globals sc)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n bo/\w2n bo+88<=w2n arr) -> (forall buf,FLOOKUP(globals sc)Ybm=Some(ValWord buf) ->w2n arr+128<=w2n buf) ->YjOf o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out Ro BsA JB Above0.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&Jsc&Bsc&BufTx&ArrF&_&Prior&Seed&Install&mv&first&Named&Warm&_).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as(Tables&Cold&StB);pose proof Tables as(top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_).
assert(Reg:Yqk sc msg).
{ apply(Ybed start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YNg start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y38 sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:panSem.code e=Yi)by exact(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(YpR++[seq_first;conditional_no])YhO e(Ysd(strlit "process_message"))w)in Route.
destruct(YHH _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YV7 e mid r C Pre)as(_& ->).
pose proof(YedU _ _ _ Tail)as ->.
destruct(YN5 e mid Yd9 top fp sp C Ptr Ord Pre)as(New&OrdNew&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
set(stop:=Yac top(n2w 96))in*.
assert(Keys:forall k,In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals o)k=FLOOKUP(globals sc)k).
{ intros k I;rewrite Go,<-Ge;exact(YCm k(proj1(forallb_forall _ _)wrapper_catalog_globals k I)e mid Yd9 top fp sp C Ptr Ord Pre). }
assert(Frame:table_heap_frame sc o top stop).
{ constructor.
- exact H.
- unfold Yn;rewrite Go;exact(proj1 New).
- exact(proj1(proj2(proj2(proj2(proj2(proj2 OrdNew)))))).
- change(w2n top<=w2n stop<=scratchStart);pose proof(proj1(proj2 OrdNew));lia.
- apply Keys;cbn;auto.
- apply Keys;cbn;auto.
- rewrite(YbH _ _ _ _ Ro),(YbH _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- intros a Hi;rewrite Mo,Keep by exact Hi;exact(f_equal(fun m=>m a)Me). }
pose proof(YenC sc o top stop bs pl rows n bo arr tx log buf c dir floor fence first msg _(path_mapped _ _ _ _ M Rc)Tables Prior Frame Grow Keys)as(Runtime&_).
assert(Own:Yai(YOr(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr)top stop top(w2n stop-w2n top))by(right;auto).
destruct(Seed o top stop msg first _ Warm Frame(fun k I=>Keys k(or_intror(or_intror I)))Runtime Own)as(Scan&Index&_).
pose proof Runtime as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Low:88<=w2n bs)by(exact(proj1(Bounds bs 80 ltac:(left;left;left;left;left;split;reflexivity)))).
assert(Jo:FLOOKUP(globals o)(strlit "journal")=Some(ValWord log)).
{ rewrite Go,(YCm _ journal_alloc_key e mid Yd9 top fp sp C Ptr Ord Pre),Ge;exact Jsc. }
assert(So:storage_before o tx fence).
{ apply(YFx sc o tx fence StB).
- rewrite(YbH _ _ _ _ Ro),(YbH _ _ _ _ Rc);reflexivity.
- apply Keys;cbn;auto.
- intros a Lo Hi;rewrite Mo,Keep by lia;exact(f_equal(fun m=>m a)Me). }
assert(Rsc:Ydl sc tx)by exact(Yhif sc bs tx fence top Cold H ltac:(lia)).
assert(Ro2:Ydl o tx).
{ apply(YHz sc o tx top stop Rsc H).
- unfold Yn;rewrite Go;exact(proj1 New).
- pose proof(proj1(proj2 OrdNew));lia.
- rewrite(YbH _ _ _ _ Ro),(YbH _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- lia.
- intros a Hi;rewrite Mo,Keep by lia;exact(f_equal(fun m=>m a)Me). }
exists bs,pl,rows,n,bo,arr,tx,log,buf,c,dir,floor,top,stop,fence,first;eexists;split;[exact Scan|split;[exact Index|split;[exact Low|split;[lia|split;[|split;[exact Own|split;[exact BsA|exact(conj ArrF(conj Jo(conj So(conj Ro2(conj(proj1(JB log Jsc))(conj(proj2(JB log Jsc))(N.le_trans _ _ _(Above0 buf Bsc)(N.le_trans _ _ _(N.le_add_r _ 64)BufTx))))))))]]]]]]].
intros b len Reg0;left;left;exact Reg0.
Qed.
Theorem YjOh input ctxt s0 k o ls rt t child lower msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Ya o(strlit "msg")msg ->YjOf o msg ->YjOf(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))msg.
Proof.
intros D start U P Ro Enter Run Time Name(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&Scan&Sep&Low&Room&Regions&Packet&BsA&ArrF&Jo&So&Ro2&JBo).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ro)as Mo.
pose proof(proj1 Scan)as(h&os&fs&warm&Ptr&A&Cap&BsTx0&TxF0&FM0&Msg&Bound&_).
assert(Fit:w2n msg+176<=scratchStart)by(change(w2n h<=scratchStart)in Cap;lia).
destruct(YRZ input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Name Fit)as(_&Keep).
pose proof(Yao _ _ opening_heap_table(Yf3,set_locals ls(dec_clock o))(proj1 Mo)opening_heap_check _ t Run)as Heap.
assert(Ht:Yn t h)by(unfold Yn;rewrite Heap;exact Ptr).
assert(Names:Yfgz o t).
{ intros key I;pose proof(proj1(forallb_forall _ _)YeEe key I)as Q;apply andb_true_iff in Q as[C B].
exact(Yao key _ C(Yf3,set_locals ls(dec_clock o))(proj1 Mo)B _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(prep:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)).
destruct(YIH o prep bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns h h Mo Scan Sep ltac:(apply Regions;right;auto)Ptr Ht A ltac:(lia)Names Dom Byte ltac:(intros a Old _;apply Keep;change(w2n h<=scratchStart)in Cap;lia))as(S&I).
pose proof(Yao _ _ opening_journal_table(Yf3,set_locals ls(dec_clock o))(proj1 Mo)opening_journal_check _ t Run)as Jt.
assert(Jp:FLOOKUP(globals prep)(strlit "journal")=Some(ValWord log))by(change(FLOOKUP(globals t)(strlit "journal")=Some(ValWord log));rewrite Jt;exact Jo).
assert(Sp:storage_before prep tx fence).
{ apply(YFx o prep tx fence So).
- exact Dom.
- change(FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals o)(strlit "ts"));apply Names;cbn;auto.
- intros a Lo Hi;apply Keep;change(w2n h<=scratchStart)in Cap;lia. }
assert(Rp:Ydl prep tx).
{ apply(YHz o prep tx h h Ro2 Ptr Ht(N.le_refl _)Dom Byte);[lia|].
intros a Ha;apply Keep;change(w2n h<=scratchStart)in Cap;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,stop,fence,first,owns.
exact(conj S(conj I(conj Low(conj Room(conj Regions(conj Packet(conj BsA(conj ArrF(conj Jp(conj Sp(conj Rp JBo))))))))))).
Qed.
Theorem YjOi input ctxt s0 k o ls rt(t:state 64 HostMemory.HostMemory)child msg p e sc w lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YjNt start(lower+1) ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yf3 ls rt ->evaluate(Yf3,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->reached QG.entry_call start YcT sc ->Ya sc(strlit "m")msg ->Yx e=Yx sc ->follows_route Y2B YhO e(Ysd(strlit "process_message"))w ->Yx w=Yx o ->reached YcT sc YhO e ->reached(Ysd(strlit "process_message"))w YaA p ->lower+1<=clock p ->YjOf p msg.
Proof.
intros D start U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Tt:clock p=clock t)by(rewrite Ep;reflexivity).
assert(T:lower<=clock t)by lia.
pose proof(Yas _ _ _ _ WP);pose proof(YPO _ _ _ _ _ Route);pose proof(Yas _ _ _ _ CE).
assert(Early:lower+1<=clock sc)by lia.
destruct(proj1(Warm sc Rc Early))as(bo&arr&pl&rows&n&bs&c&prot&Cat&BsA&JB&Above0).
pose proof(YjOg start sc e w o msg(lower+1)bo arr pl rows n bs c prot M(Yaa _ _ _ D)U P Rc Early Mc Cat CE Gc Route(eq_sym Gw)Ro BsA JB Above0)as Scan.
pose proof(YjOh input ctxt s0 k o ls rt t child lower msg D U P Ro Enter Run T Name Scan)as ScanP.
rewrite<-Ep in ScanP.
exact ScanP.
Qed.
End Qcy0.
