From Candidate Require Import ProofBatch0131 ProofBatch0086 ProofBatch0077 ProofBatch0055 ProofBatch0047 ProofBatch0125 ProofBatch0002 ProofBatch0056 ProofBatch0067 ProofBatch0085 ProofBatch0057 ProofBatch0095 ProofBatch0054 ProofBatch0000 ProofBatch0034 ProofBatch0007 ProofBatch0045 ProofBatch0001 ProofBatch0063 ProofBatch0062 ProofBatch0035 ProofBatch0084 ProofBatch0066 ProofBatch0024 ProofBatch0039 ProofBatch0130 ProofBatch0013 ProofBatch0003 ProofBatch0120 ProofBatch0076 ProofBatch0040 ProofBatch0011 ProofBatch0028 ProofBatch0021 ProofBatch0093 ProofBatch0090 ProofBatch0080 ProofBatch0126 ProofBatch0082 ProofBatch0128 ProofBatch0089 ProofBatch0127 ProofBatch0121 ProofBatch0036 ProofBatch0124 ProofBatch0100 ProofBatch0058 ProofBatch0069 ProofBatch0122 ProofBatch0092 ProofBatch0081 ProofBatch0014 ProofBatch0023 ProofBatch0114 ProofBatch0022 ProofBatch0083 ProofBatch0123 ProofBatch0091 ProofBatch0104 ProofBatch0129 ProofBatch0118 ProofBatch0087 ProofBatch0053 ProofBatch0073 ProofBatch0065 ProofBatch0103 ProofBatch0079 ProofBatch0070 ProofBatch0072 ProofBatch0068 ProofBatch0051 ProofBatch0029 ProofBatch0018 ProofBatch0006 ProofBatch0012 ProofBatch0119 ProofBatch0074 ProofBatch0075 ProofBatch0025 ProofBatch0078 ProofBatch0032 ProofBatch0009 ProofBatch0019 ProofBatch0046 ProofBatch0004 ProofBatch0105 ProofBatch0108 ProofBatch0088 ProofBatch0101 ProofBatch0102 ProofBatch0026 ProofBatch0064 ProofBatch0059 ProofBatch0044 ProofBatch0097 ProofBatch0010 ProofBatch0043 ProofBatch0106 ProofBatch0098 ProofBatch0071 ProofBatch0094 ProofBatch0116 ProofBatch0037 ProofBatch0008 ProofBatch0020 ProofBatch0096 ProofBatch0111 ProofBatch0052 ProofBatch0109 ProofBatch0110 ProofBatch0099 ProofBatch0005 ProofBatch0038 ProofBatch0041 ProofBatch0115 ProofBatch0113 ProofBatch0112.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list extra.
From Galette.cakeml.semantics.ffi Require ffi.
Module QcdE.
Import Qccw QV9 Qdv Qba Qaz Qzq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qas QU Qan Qap QaV QbF Qbu Qai Qct QJ Qab QY QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qlj QkD QcZr QcG Qcp.
Import QaD Qb3 QdZ QkY Qan QT Qccx Qccs QbTN.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya9 s ev rec.
Theorem YikC input ctxt s0 k lower h root stack tail l aa ak fb z r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Yg0 start fb h ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (fb=Yh guestFn_op_balance \/fb=Yh guestFn_op_extcodehash \/fb=Yh guestFn_op_extcodesize) ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->evaluate(fb,h)=(r,z) ->Yah r ->lower<=clock z ->Ready h ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Bounds Order Early(out&Init&In)Room Sub Kind Bh Run Good Time Rh.
pose proof(QY.reached_trans _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Core:forall en t v a b,reached fb h(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),t) ->Ready en ->Ready t).
{ intros en t v a b Site.
refine(Yik2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia)ltac:(lia)ltac:(lia)_ Room Sub).
exists out;exact(conj Init(QY.reached_trans _ _ _ _ _ _ In Site)). }
destruct Kind as[->|[->| ->]].
- exact(Yijw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room input ctxt s0 k _ YBD Yka false h z r lower root stack tail l _ aa ak D op_balance_shape(proj1 account_tails_checked)YzL Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- exact(Yijw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room input ctxt s0 k _ QiD.hash_tail Yka false h z r lower root stack tail l _ aa ak D op_extcodehash_shape(proj2 account_tails_checked)YzL Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- refine(Yijw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns ev rec Own Room input ctxt s0 k _ size_tail YAy true h z r lower root stack tail l _ aa ak D op_extcodesize_shape(proj1 size_checks) (proj2 size_checks)Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time _).
intros en t v a b Site.
refine(Yik1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early _ Room Sub).
exists out;exact(conj Init(QY.reached_trans _ _ _ _ _ _ In Site)).
Qed.
End Account.
End QcdE.
Module QcdF.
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
Import Qlu Qas Qab QfJ.
Open Scope N_scope.
Import Q8r QsP QAm Qml QbZ Qat Qau.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma ordinary_cache_motion(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet frames:88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n msg+176<=w2n packet ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->process_cache_exit start s bs arr tx msg fence first packet ->Yfz s t bs tx msg fence first ->Yq8 s t ->Yf9 bs pl rows n bo arr tx log buf msg fence first t frames ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Low BA AT MP Ws(world&item&owns&bytes&Fence&_&Owned&Size&Work&_&Live&Gap&Old&Group)Pass Motion((w&next&Loc&Place&New&NewGroup) &Journal&_).
pose proof Live as(_&_&_&_&_&Name&_).
pose proof New as(_&_&_&_&_&Name' &_).
rewrite Ws,Name in Name';injection Name' as<-.
split.
{ exists world,next;exact(conj Loc(conj Place(conj New(conj(Journal _ _ New)NewGroup)))). }
pose proof Group as(hp&_&_&_&H&_&_&_&TF&FM&MF&FH&_&_&_&_&_&_&_&Bounds).
specialize(Motion hp world item next H Live New).
destruct(Pass _ Group)as(more&T&Incl).
pose proof(Yi6 t bs tx msg fence first _ _ T NewGroup)as Joined.
exists world,next,(fun b k=>more b k \/YnU world next bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b k),bytes.
refine(conj(or_introl(Incl _ _ Fence)) (conj _(conj(or_introl(Incl _ _ Owned)) (conj Size(conj Work(conj Place(conj New(conj _(conj _ Joined))))))))).
- intros b len Seg;exact(proj2(proj2(Loc b len Seg))).
- intros b len Seg.
assert(C:forall c k,YV item c k ->YU bs(w2n arr+128-w2n bs)c k).
{ intros c k Sg;specialize(Gap c k Sg);unfold YU;lia. }
pose proof(Motion bs(w2n arr+128-w2n bs)Low ltac:(lia)ltac:(lia)C b len Seg)as Apart.
unfold YU in Apart;lia.
- intros b len Seg Upper;split;[|right;right;right;exact Seg].
destruct(Bounds _ _ Owned)as(Plo&_&Phi).
assert(C:forall c k,YV item c k ->YU packet 96 c k).
{ intros c k Sg;destruct(Gap c k Sg)as[Early|Late].
- right;lia.
- pose proof(proj1(Old c k Sg Late))as Sep;unfold YU in*;lia. }
pose proof(Motion packet 96 Plo ltac:(lia)ltac:(lia)C b len Seg)as Apart.
unfold YU in*;lia.
Qed.
End QcdF.
Module QcdG.
Import QcbM QcVg Qgv QcVe Qm4 QkK Qccg Qcch Qcci Qft Qccj Q5b Qhb Qp2 Qcck QfJ Qccn Qlp Qcco QjV Qdl Qccy QbD QfK Qba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QeJ Qas Qdv Qb1 QdM QaF FrameIterationWork Qa3 QbJ QaG QaP QaH Qbu QhV Qb4 QoY QJ Qab Qaj Qcd6 Qlj QhK QgQ Qk4 QcG QN Qat QG Qa2 Qcp.
Import Qaz.
Import BBCopy QbD.
Import Qcd8 Qlp QfJ QoX Qdl QjV Qim Qi4 QaD QaR Qac QQ Qap Qp7 QcdE Qzq QdZ Qan QkD Qp6 QcdD Qai Qb3 QcbL QhO QdN Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD QeJ Qas Qdv Qan QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai Qb4 QJ Qaj Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qim Qi4 QcG QaR QN QG Qa2 Qaz Qcp.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp Qac QT QnK Qoi QoJ Qq6 QiV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcdB Qp5 QcbL QG Qap Qaz Qab QcK.
Import SourceSemantics.
Import QcdF QgA QeY QbZ QbJ Qb1 Qx9 QcbK QcUt QcUo QcSB QcUi QcVM QcVL QoX Qhr Qag Qk4 Q8r Qn6 Qlu Qpn QdM Qbu Qlp QcPo.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition ordinary_storage_entry(start head pre:S)bs pl rows n bo arr tx log buf dir msg fence first(owns:word 64->N->Prop) (Live:S->Prop):=YhM start head bs pl rows n bo arr tx log buf msg fence first Live pre/\ Yim bs pl rows n bo arr tx log buf msg fence first pre/\ Yjv head msg owns/\ exists sel,YfH dir(w2n arr+128) (w2n tx)sel pre/\ Yga sel pre/\forall p len,sel p len ->owns p len.
Theorem ordinary_storage_dispatch input ctxt s0 k lower(head pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log -> (forall p len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->Qbp.driver_prefix head pre ->Yam Yap pre=true ->lower+1<=clock pre ->Yj a=Yj pre ->Ycs a -> ((w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)Ypd) -> (List.In(w2n op)Ypd ->Y7 b bs tx msg fence first owns ->Yav b ->YiVE a b bs pl rows n bo arr tx log buf msg fence first) -> (w2n op=85 ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yxx lower a ev rec) -> (w2n op=255 ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yt9 a ev rec) ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in ordinary_storage_entry start head pre bs pl rows n bo arr tx log buf dir msg fence first owns G ->G a ->G b.
Proof.
intros D start M Site U P Out Nib Sp Pl Bounds Gap Base Room Prefix On Cut Eq Stack Kind Launch Writes Fields Fetch E Time G(Heads&Storage&Query&sel&ReadSel&Clear&Pick)Live.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre(eq_sym Eq)Live)as Pre.
pose proof Heads as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&Order0) & (Targets&_) &Journal).
destruct(YaK _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
pose proof(Journal Prefix Pre a Eq)as(Tables&Sponge&Bl&End&Warm&Core&Caller&Jname&Jcap).
pose proof Warm as(e&r&aa&ak&_&_&_&Links).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(YfR pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Ygt start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yib pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(proj1(proj1 Pre))as Rt.
assert(Target:YiQ bs tx msg fence first pre ev).
{ destruct(classic(YtC pre ev rec tail))as[Saved|Fresh].
- exact(Yuz pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuM head pre bs tx msg fence first ev owns Query Rt(YuQ head bs msg pre ev rec tail Targets Chain Fresh)). }
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
assert(BufA:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Eq).
pose proof(YcS pre ev rec X)as Small.
pose proof(proj2(Ygt start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaC a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yhj pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(Order:Yaj bs tx).
{ pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&SizeM&First&_).
split;[apply Yk3|];lia. }
assert(Handler:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->Y0t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower).
{ intros wide Incl.
destruct Kind as[Byte|Start].
2:{ assert(Cases:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/ (w2n op=244 \/w2n op=250)).
{ unfold Ypd in Start;cbn[List.In]in Start;intuition congruence. }
destruct Cases as[Paid|[Paid|Quiet]].
{ pose proof(Yijl(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D Site Fetch E Xa Fr Space(proj2 Links)U P BufA(Yfh bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old Ca Nest Res(Yta pre a bs tx msg fence first ev Eq Log) (YzZ pre a msg Eq Pack)(YDa pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl)as Handler.
unfold Y0t.
destruct Paid as[Q|Q];rewrite Q in Handler|- *;cbn[Yii6];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_create")=Yh(Yax 240))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_create2")=Yh(Yax 245))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(Yijm(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D Site Fetch E Xa Fr Space(proj2 Links)U P BufA(Yfh bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old Ca Nest Res(Yta pre a bs tx msg fence first ev Eq Log) (YzZ pre a msg Eq Pack)(YDa pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl)as Handler.
unfold Y0t.
destruct Paid as[Q|Q];rewrite Q in Handler|- *;cbn[Yii6];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_call")=Yh(Yax 241))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_callcode")=Yh(Yax 242))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
{ pose proof(Yijn(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D Site Fetch E Xa Fr Space(proj2 Links)U P BufA Quiet Time Bl Gap End Old Ca Nest Res(Yta pre a bs tx msg fence first ev Eq Log) (YzZ pre a msg Eq Pack)(YDa pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl)as Handler.
unfold Y0t.
destruct Quiet as[Q|Q];rewrite Q in Handler|- *;cbn[Yii6];cbv zeta.
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_delegatecall")=Yh(Yax 244))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg).
- intros ls rt res z Enter At Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_staticcall")=Yh(Yax 250))by(vm_compute;reflexivity).
rewrite Name in At,Run;exact(Handler _ z res At eq_refl Run Good Reg). }
}
destruct Byte as[IsSload|[IsStore|IsDestruct]].
- assert(Fetch84:eval a Yar=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
unfold Y0t;rewrite IsSload;cbn[Yii6];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(Ya2 a(w2w op)))).
assert(Name:Ypj(strlit "op_sload")=Yh guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(Yijs input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak ws dir floor packet stop wide sel D Site Fetch84 E Xa Fr Space(proj2 Links)U P Time BufA Old Caller(Yfh bs tx msg fence first pre a ev Eq Target)Gap Bounds Room(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) (YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)call z res At eq_refl Run Good Reg)as(St&Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )].
- assert(Fetch85:eval a Yar=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
unfold Y0t;rewrite IsStore;cbn[Yii6];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(Ya2 a(w2w op)))).
assert(Name:Ypj(strlit "op_sstore")=Yh guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(Yijp input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak((ev,rec)::tail)ws dir floor packet stop wide sel D Site Fetch85 E Xa Fr Space(proj2 Links)U P Caller(Yfh bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl call z res At eq_refl Run Good Reg)as(Rz&St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(Fetch255:eval a Yar=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
unfold Y0t;rewrite IsDestruct;cbn[Yii6];cbv zeta.
intros ls rt res z Enter At Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(Ya2 a(w2w op)))).
assert(Name:Ypj(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in At,Run.
destruct(Yijo input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D Site Fetch255 E Xa Fr Space(proj2 Links)U P Caller(Yfh bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old Ca Nest Res(Yta pre a bs tx msg fence first ev Eq Log) (YzZ pre a msg Eq Pack)(YDa pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge Out Nib Sp Pl call z res At eq_refl Run Good Reg)as(Rz&St).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)Yf2).
{ destruct Kind as[[->|[->| ->]]|Start];try(cbn;tauto).
destruct Start as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];cbn;tauto. }
assert(Transfer:forall wide:word 64->N->Prop,(forall p len,owns p len ->wide p len) ->Y7 a bs tx msg fence first wide ->YbK b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yav b).
{ intros wide Incl T0.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower Ma Writer(Handler wide Incl))as Leaf.
exact(proj1(YiGp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a b op lower Fetch Ma(Incl _ _(Base _ _(or_intror(conj eq_refl eq_refl))))Room Leaf E Time(conj(conj(conj T0(proj2(proj1 Live)))Caller)Stack))). }
assert(Move:Yfz a b bs tx msg fence first).
{ intros Q T0;pose proof(Yi6 a bs tx msg fence first owns Q(proj1(proj1 Live))T0)as Both.
eexists;split;[exact(proj1(proj1(Transfer _(fun _ _ H=>or_introl H)Both)))|intros;now right]. }
destruct(Transfer owns(fun _ _ H=>H)(proj1(proj1 Live)))as(Reg&Linked).
split;[exact Reg|].
destruct Kind as[Byte|Start].
2:{ exact(ordinary_pin_return start a b bs pl rows n bo arr tx log buf msg fence first packet(Launch Start(proj1 Reg)Linked)Move(proj1(proj2 Live))(proj2(proj2 Live))). }
assert(Post:Yf9 bs pl rows n bo arr tx log buf msg fence first b((ev,rec)::tail) /\Yq8 a b).
{ destruct Byte as[IsRead|[Store|Destruct]].
- assert(ActiveAt:forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->YiTw start head bs pl rows n bo arr tx log buf msg fence first G x ->forall z,Yj z=Yj x ->Ym3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z).
{ intros x Past _ _((Lx& (_&_&_&J) &_) &_)z F.
destruct(J Past Lx z F)as(_&_&_&_&Act&_);exact Act. }
pose proof(YiMN input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YiTw start head bs pl rows n bo arr tx log buf msg fence first G)D U P ActiveAt(YiTx start head bs pl rows n bo arr tx log buf msg fence first G lower))as Step.
destruct(Step pre Prefix On ltac:(lia) (conj(conj Pre(conj Heads Storage))(conj Keys Targets))a b op Eq Site Fetch E Time Move ltac:(rewrite IsRead;cbn;intuition discriminate)root stack ev rec tail l Nest Chain AllRes Xa Buf IsRead)as(_&Obs&Keep).
unfold w2w in Fetch;rewrite IsRead in Fetch.
exact(YiTd input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Fetch E Move Nest Xa Res Old(YiTn a b root stack ev rec tail l Nest Xa Obs Keep)).
- specialize(Writes Store ev rec Entry Fr Space).
unfold w2w in Fetch;rewrite Store in Fetch.
destruct(YiUc input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Core Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old)as(_&Obs&Keep).
exact(YiUb input ctxt s0 k lower head pre a b ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site Eq Sponge Bl End Query Rt Chain Keys Targets Warm BufA Jname Pack Owned Caller Time Writes Fetch E Move Nest Xa Res Old(YiTn a b root stack ev rec tail l Nest Xa Obs Keep)).
- unfold w2w in Fetch;rewrite Destruct in Fetch.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
pose proof T as(hp&_&_&_&Ptr&_).
destruct(YiVC input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp D U P Site Fetch E Time Layout(proj2(proj2(proj2 Links))) (Yfh bs tx msg fence first pre a ev Eq Target)Jname(Fields Destruct ev rec Entry Fr Space)Bl End Ca Nest Xa Ptr BufA Res(Yta pre a bs tx msg fence first ev Eq Log) (YEJ pre a Eq Order0)(YzZ pre a msg Eq Pack) (YDa pre a bs tx msg fence first Eq Owned)Move Old)as(_&Post&Motion).
exact(conj Post Motion). }
pose proof Bounds as(_&LB&BA&AT&_).
change(2701132496<=w2n bs)in Sponge.
exact(ordinary_cache_motion start a b bs pl rows n bo arr tx log buf msg fence first packet((ev,rec)::tail)ltac:(lia)ltac:(lia)AT Room(Yao _ _(proj1 ws_pointer_after_init)(Yz,a)(proj1 Ma)eq_refl _ _ E) (proj2(proj2 Live))Move(proj2 Post)(proj1 Post)).
Qed.
End QcdG.
Module QcdH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe Qab QN Qau Qat.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD.
Import QnY Qa4 ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qap Qa4 ProtectedGlobal QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QAm Qas QT Qdv QUD QzU QQ QJ QcWo QcSl Qb9T QcG QN Qau Qcp.
Open Scope N_scope.
Import alignment.
Import Qb9S Qb50 Qup QZM.
Local Example restore_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")9)(Yh guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.
  Definition cache_journal_clear(s:S) (bs arr tx log:word 64) :=forall world item,Yay s world item ->Ycm s world bs ->forall b len,YV item b len ->w2n arr+128<=w2n b ->w2n tx<w2n b+len ->YGC s tx log b len.
Theorem restore_process_cache(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:mapped s ->Yav s ->YbW bs tx log bo arr floor ->YsC s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YUH(w2n tx)prior ->cache_journal_clear s bs arr tx log ->evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->process_cache_exit start s bs arr tx msg fence first packet ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run(world&item&owns&bytes&Region&MsgGap&Owned&End&Work&Place&Cache&Gap&Apart&Tables).
pose proof(YbU(strlit "ws")_(YbM(strlit "ws")9)_ restore_ws s t _(proj1 M)Run)as Ws.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Y6t s t _ Run)as(last&W&_& ->).
destruct(YNj s last bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds(YXP s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)as(_&_& (_&_&_&Grow) &Reserve&Pass).
pose proof(Reserve owns Tables)as New.
pose proof New as(top&_&_&_&Ht&At&Ct&_).
pose proof Cache as(hp&Ptr&A&Cap&Low&Ready).
pose proof Tables as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
pose proof(Yne s h hp H Ptr)as Eq;subst h.
destruct(Grow(w2n hp)(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Cap))))as(h1&P1&Le&_).
pose proof(Yne last h1 top P1 Ht)as E1;subst h1.
assert(Below:forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->YD b len a ->memory last a=memory s a).
{ intros b len a L Size Before C.
refine(proj2(Pass b len(fun _=>False)L Size _(QcSl.journal_before_transaction s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Links Before))a C).
intros ht Ph;rewrite(Yne s ht hp Ph Ptr);lia. }
pose proof Ready as(_& (_&Slot) &_&Room&_).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Low88:88<=w2n world)by(unfold sourceBase in Low;lia).
apply(process_exit_frame start last(empty_locals last)bs arr tx msg fence first packet eq_refl).
exists world,item,owns,bytes.
do 5(split;[assumption|]).
split.
- exists lo,hi;split;[exact Min|].
apply(Yr7 s last world bs lo hi(Yo item)Forest Eq Room).
intros a L U;apply(Below world(w2n bs-w2n world));unfold YD;lia.
- split;[|exact(conj Gap(conj Apart New))].
exists top;refine(conj Ht(conj At(conj Ct(conj Low _)))).
refine(Yjd s last hp top world item Ready Le Ws Dom Byte _).
intros b len a Reg Cell.
destruct(Yl7 s hp world item Low Ready b len Reg)as(L&Size&Fit).
destruct(N.le_gt_cases(w2n b+len)(w2n tx))as[Early|Late].
+exact(Below b len a L Size Early Cell).
+destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg)as[Bad|Up];[lia|].
pose proof(proj2(Apart b len Seg Up))as O.
pose proof(Yf2b s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(fun _=>False)Live Tables O(Clear world item Cache Place b len Seg Up Late)ltac:(intros;contradiction)ltac:(intros;contradiction))as Track.
refine(proj2(Pass b len(fun _=>False)L Size _ Track)a Cell).
intros ht Ph;rewrite(Yne s ht hp Ph Ptr);lia.
Qed.
End QcdH.
Module QcdI.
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
Import Qas QzU Qa3 Qbp QaP Qab Qn6 Qat QgQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst.
Import QfJ QcdH QH0.
  Lemma YikD(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first frames:Yf9 bs pl rows n bo arr tx log buf msg fence first s frames ->cache_journal_clear s bs arr tx log/\ exists address,Yks s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Proof.
intros(_&_&_&address&lo&prior&Le&Live&Floor&Gap).
split.
- intros world item Cache Place b len Seg Up Late cnt i hp r E Lt T H Ready No c k Part.
destruct Live as(count&inner&Name&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist&_).
rewrite Name in E;injection E as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
+exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
+exfalso;apply No;exists 32;split;[cbn;auto|congruence].
+destruct(N.le_gt_cases(w2n b+len)lo)as[Low|High].
*left;pose proof(Floor _ Reg);pose proof(Ymk s hp r c k Ready Part);lia.
*apply(Gap hp r H Ready Reg b len c k);[|exact Part].
right;split;[lia|exists world,item;auto].
- exists address,prior;split;[exact Live|].
intros p R;exact(N.le_trans _ _ _ Le(Floor p R)).
Qed.
End QcdI.
Module QcdJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qab QT QN QaA Qak QcL Qgk.
Open Scope N_scope.
Import Parameters.
Import QG QzZ.
Import lemmas.
Local Opaque evaluate Yi.
Import Qdz Qdi Qaq QcK.
Lemma YikE {F}(s t:state 64 F)(P:state 64 F->Prop)lower:code s=Yi -> (forall x y,Yj y=Yj x ->P x ->P y) -> (forall q args x body ls rt v z,reached Qdz.epilogue_call s q x ->YJ q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->lower<=clock z ->Yj call=Yj s ->P call ->P z) ->evaluate(Qdz.epilogue_call,s)=(None,t) ->lower<=clock t ->P s ->P t.
Proof.
intros C Move Restore Run Cut Ps.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Hit:reached Qdz.epilogue_call s(Yh guestFn_frame_epilogue)en).
{ eapply reached_child;[apply reached_root|apply called_run with(rt:=rt)].
exists vs;exact(conj Args(conj L(YkD _ _ _ _ Run))). }
cbv[Yh guestFn_frame_epilogue body]in Body,Hit.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(YdO _ _ _ _ _(fun x y v H=>YiM p eq_refl x y _ H)Body)as(mid&Choose&End);pose proof(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ en))as IfSite end.
assert(Final:Yj(set_locals(locals s)z)=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-;reflexivity. }
apply(Move mid _ Final).
assert(Pen:P en)by exact(Move s en eq_refl Ps).
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of IfSite with reached _ _(If ?g ?a ?b)_=>destruct(eval en g)as[[[w]| |]|]eqn:G in Choose;try discriminate Choose;pose proof(branch_run g a b en w G)as Arm end.
destruct(negb _)in Choose,Arm.
- pose proof(reached_child _ _ _ _ _ _ IfSite Arm)as Site.
destruct(YbP _ _ _ _ _ Choose Logic.I)as(vs2&p&locals2&shape2&value&out&Args2&Lookup&E&_& ->).
apply(Move out(set_locals(locals en)out)eq_refl).
refine(Restore _ _ en p locals2 shape2 value out Site(conj eq_refl eq_refl)_ E _ eq_refl(Move en(set_locals locals2(dec_clock en))eq_refl Pen)).
+exists vs2;exact(conj Args2(conj Lookup(YkD _ _ _ _ Choose))).
+pose proof(evaluate_clock _ _ _ _ End)as ClockEnd;cbn[set_locals clock]in Cut,ClockEnd|-*;lia.
- rewrite evaluate_eqn in Choose;injection Choose as<-;exact Pen.
Qed.
Import QfJ QcdI Qtx Qe9 QcdH QzU Qcp QfL Qas.
Import HostMemory.
Lemma YikF(s x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first frames dir:Yj x=Yj s ->Yav s ->YAP s dir(w2n tx) ->Yf9 bs pl rows n bo arr tx log buf msg fence first s frames ->Yav x/\YAP x dir(w2n tx) /\cache_journal_clear x bs arr tx log/\ exists address,Yks x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Proof.
intros Same Links Limit Head.
split;[exact(Ycc s x Same Links)|].
split;[exact(Yti s x dir(w2n tx)Same Limit)|].
apply(YikD x bs pl rows n bo arr tx log buf msg fence first frames).
exact(Yf0 bs pl rows n bo arr tx log buf msg fence first s x frames Same Head).
Qed.
End QcdJ.
Module QcdK.
Import Qh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qag Qb6g Qlx QbQ QaG QQ QaH Qay Qab Qlj QtD Qb6c QcG Qm2 QN Qao Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 Qab Qap Qao Qay QgQ.
Import HostMemory.
Import QcbK QAm Qx9 Qhr QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma cache_root_finish(s t:S):mapped s ->evaluate(YoO,s)=(None,t) ->G s ->G t.
Proof.
intros M Run(Reg&Cold&Cache).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)YoO=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yao k(fun _=>false)_(YoO,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YO6 _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split.
- apply(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Heap(Keys(strlit "ws")eq_refl)Cold Cache).
Qed.
Theorem ordinary_cache_active(s t:S)rv:mapped s ->G s ->(~YB2 s ->~YCI s ->Done t) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->Done t.
Proof.
intros M Initial Sites Run.
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Same.
destruct(Yaz YA driver s)as(k&Work).
destruct(classic(YB2 s))as[Stopped|More].
{ destruct(proj2(Yew3 s t rv k M Stopped Run Work))as[E|(ep&fin&E&Root&Back)].
- exact(proj2(proj2(Same s t E Initial))).
- assert(Me:mapped ep)by(change(mapped(Yj ep));now rewrite E).
exact(proj2(proj2(Same fin t Back(cache_root_finish ep fin Me Root(Same s ep E Initial))))). }
destruct(classic(YCI s))as[Ready|Other].
2:exact(Sites More Other).
refine(proj2(proj2(proj2(YewH s t rv k G M Ready Run Work Same _ _ Initial)))).
- intros x y Mx Root;exact(cache_root_finish x y Mx Root).
- intros en last err v Eq Arg Body(Re&Cold&Cache).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yj en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(Yj en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(Yvn en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+refine(YhJ en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(packet_cache_open start en last hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame(Yao _ _(proj1 ws_pointer_after_init) (YnY,en) (proj1 Me)eq_refl _ _ Body)Cold Cache).
Qed.
End Driver.
End QcdK.
Module QHU.
Import Base.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QJ QG.
Open Scope N_scope.
  Lemma YikG {F} p(s:state 64 F)q(u:state 64 F)t:child_run p s q u ->evaluate(q,u) = (Some panSem.TimeOut,t) ->fst(evaluate(p,s)) =Some panSem.TimeOut.
Proof.
intros Edge;destruct Edge;intro Timeout.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H,H0.
change(evaluate(p,set_locals(locals s|+ (x,val))s) = (Some panSem.TimeOut,t))in Timeout.
rewrite(proj2(bool_decide_spec _)eq_refl). rewrite Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H.
assert(Fix:fix_clock s(None,u) = (None,u))by(rewrite<- H;apply fix_clock_evaluate).
rewrite Fix,Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H.
cbn[ValWord]in*.
change(evaluate(if negb(bool_decide(w=n2w 0))then p else q,s) = (Some panSem.TimeOut,t))in Timeout.
destruct(negb(bool_decide(w=n2w 0)));rewrite Timeout;reflexivity.
- destruct H as(vs&Args&Lookup&Nonzero).
rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite Args,Lookup.
rewrite(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
rewrite Timeout. reflexivity.
- destruct H as(vs&Args&Lookup&Nonzero).
rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite Args,Lookup.
rewrite(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H.
cbn[ValWord].
destruct(negb(bool_decide(w=n2w 0)))eqn:Nonzero; [|apply negb_false_iff in Nonzero;apply bool_decide_spec in Nonzero;contradiction].
rewrite(proj2(N.eqb_neq _ _)H1),fix_clock_evaluate.
rewrite Timeout. reflexivity.
- rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite H.
cbn[ValWord].
destruct(negb(bool_decide(w=n2w 0)))eqn:Nonzero; [|apply negb_false_iff in Nonzero;apply bool_decide_spec in Nonzero;contradiction].
rewrite(proj2(N.eqb_neq _ _)H1),H2.
assert(Fix:fix_clock(dec_clock s) (r,u) = (r,u))by(rewrite<- H2;apply fix_clock_evaluate).
rewrite Fix. destruct H3 as[E|E];rewrite E;rewrite Timeout;reflexivity.
- destruct H as(vs&Args&Lookup&Nonzero).
rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite Args,Lookup.
rewrite(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
rewrite H0. rewrite H1,H2.
destruct(is_valid_value s Local key exn)eqn:Valid; [|discriminate].
rewrite(proj2(bool_decide_spec _)eq_refl), (proj2(bool_decide_spec _)eq_refl),Timeout. reflexivity.
- destruct H as(vs&Args&Lookup&Nonzero).
rewrite(evaluate_eqn _ _)at 1. cbn[evaluate_body]. rewrite Args,Lookup.
rewrite(proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
rewrite H0. rewrite(proj2(bool_decide_spec _)H1), (proj2(bool_decide_spec _)H2).
rewrite Timeout. reflexivity.
Qed.
Theorem YikH {F} root(start:state 64 F)p(s:state 64 F) :reached root start p s ->forall t,evaluate(p,s) = (Some panSem.TimeOut,t) ->fst(evaluate(root,start)) =Some panSem.TimeOut.
Proof.
intros Path;induction Path;intros t Timeout; [exact(f_equal fst Timeout)|].
pose proof(@YikG F p s q u t H Timeout)as ParentTimeout.
destruct(evaluate(p,s))as[r z]eqn:Parent;cbn in ParentTimeout.
subst r. eapply IHPath. reflexivity.
Qed.
Lemma YikI r out:YXZ r out ->r<>Some panSem.TimeOut.
Proof.
unfold YXZ. destruct r as[[| | | |value|tag value|event] |];simpl;intros Outcome Timeout;try contradiction;discriminate Timeout.
Qed.
End QHU.
Module QcdL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWs QT Qcm FrameIterationWork Qa3 QbS Qcj Qbp QaP QaH Qb7 QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qkz QgQ.
Import Qkd QHU.
Import QbqG Q6q QkJ QaF QbS Qam Qcm Qte Qbp.
Lemma YikJ {F}(head x b last:state 64 F)pc rv lower(Live:state 64 F->Prop):let a:=Ybp(YaZ(dec_clock x))pc in let z:=Yku(dec_clock x)b pc in evaluate(driver,head)=(Some(panSem.Return rv),last) ->lower<=clock last ->Qbp.driver_prefix head x ->live_history Live head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,z) ->evaluate(Yz,a)=(None,b) ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc -> (forall j,~YbS(dec_clock x)z j) ->YyB Live head a b lower.
Proof.
intros a z Driver Limit Past History On Step Call Pc NC.
assert(G:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold z,Yku.
do 3(rewrite Yh3J by discriminate).
rewrite(YfQX(strlit "go")Yz eq_refl _ _ _ Call Logic.I).
unfold a;cbn[Ybp YaZ set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Guard:eval z Yap=eval x Yap)by(unfold Yap;cbn[eval];now rewrite G).
destruct(Yfo _ On)as(w&Test&NZ&Cl).
assert(Path:reached driver head Yce z).
{ eapply reached_child;[exact(Yck head x Past)|apply(while_next_run _ _ _ w None z Test NZ Cl Step(or_introl eq_refl))]. }
rewrite Test in Guard.
assert(Pos:clock z<>0).
{ intro Zero.
assert(Timeout:evaluate(Yce,z)=(Some panSem.TimeOut,empty_locals z)).
{ unfold Yce;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
cbn[negb];rewrite Zero;reflexivity. }
pose proof(YikH _ _ _ _ Path _ Timeout)as No;rewrite Driver in No;discriminate. }
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ w Guard NZ Pos))as Next.
pose proof(YDr _ _ _ _ Next)as Bound.
destruct(evaluate(YR,dec_clock z))as[r t]eqn:It;rewrite Driver in Bound;cbn[snd]in Bound.
pose proof(evaluate_clock _ _ _ _ It)as Time;change(clock t<=clock z-1)in Time.
assert(Again:Yam Yap z=true).
{ unfold Yam;rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
rewrite(proj2(N.eqb_neq _ _)Pos);reflexivity. }
assert(High:lower<clock z)by lia.
exists x,pc;exact(conj Past(conj History(conj On(conj Step(conj Again(conj High(conj eq_refl(conj Pc NC)))))))).
Qed.
Lemma YikK {F}(Live:state 64 F->Prop)head a b lower:YyB Live head a b lower ->lower+1<=clock b.
Proof.
intros(x&pc&_&_&_&_&_&High&_);change(lower<clock b)in High;lia.
Qed.
End QcdL.
Module QcdM.
Import QcdL QcTc Qte QU QN.
Import QaF FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qag Qb6g QQ QaH Qb4 Qab Qlj Qb6c QcG QN Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp Qb7 QaP Qa3 QbS QaC Qaf Qab Qap QgQ.
Import HostMemory.
Import QcbK QAm Qx9 Qhr QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdK.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Definition ordinary_cache_sites(s:S) := (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Yd4 G s a lower ->G a -> (Ya b(strlit "go")(n2w 0) /\Done b) \/G b) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~(Ye6 a op/\Ycs a) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YyB G s a b lower ->Yd4 G s a lower ->G a ->G b).
Theorem ordinary_cache_return(s t:S)rv:mapped s ->G s ->(~YB2 s ->~YCI s ->ordinary_cache_sites s) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Done t.
Proof.
intros M Init Sites Run Time.
refine(ordinary_cache_active start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t rv M Init _ Run).
intros More Other0;destruct(Sites More Other0)as(Finish&Other).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
pose proof(process_exit_frame start)as FrameAny.
assert(Gf:forall x y,Yj y=Yj x ->Done x ->Done y)by(intros x y E;exact(FrameAny x y bs arr tx msg fence first packet E)).
apply(Yi1C G(fun x=>Done x)s t rv lower Lf Gf Init(proj2(proj2 Init)));[|exact Run|exact Time].
intros x y j(pre&Prefix&History&On0& ->)At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(Yfo _ On0)as(w&_&_&Pos);lia. }
destruct(YiR0 driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done0&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
- assert(Origin:Yd4 G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
destruct(Finish _ _ Site Done0 End Cut Origin(Lf _ _ Frame Before))as[(Stop&Z)|Next].
+split;[eapply(Gf fin);[reflexivity|exact Z]|].
intro On;destruct(Yfo _ On)as(w&Guard&Pos&_).
pose proof(YcJ(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+split;[eapply(Gf fin);[reflexivity|exact(proj2(proj2 Next))]|].
intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybp(YaZ(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YVI a out Body)as(op&Fetch).
assert(Origin:Yd4 G s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
pose proof(YikJ s pre out t pc rv lower G Run Time Prefix History On0 Iter Body Pc NC)as Edge.
assert(Next:G out).
{ destruct(classic(Ye6 a op/\Ycs a))as[(Test&ev&rec&Fr&Low&Gap&St)|No];[|exact(Other a out op Site Fetch No Body Cut Edge Origin La)].
destruct La as(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&ws0&Ptr&Al&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YH0 a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(F:table_heap_frame a out hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite K by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W]. }
split.
- refine(YhJ a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room F _ _);apply K;cbn;tauto.
- exact(packet_cache_open start a out hp hp bs pl rows n bo arr tx log buf msg fence first packet F(Yao _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 Ma)eq_refl _ _ Body)Cold Cache). }
split;[eapply(Gf out);[reflexivity|exact(proj2(proj2 Next))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Driver.
End QcdM.
Module QcdN.
Import QRV QcKv Qe5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaa Qab QN Qau Qat.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD.
Import Qag ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qap ProtectedGlobal Qag QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QAm Qas QT Qdv QUD QzU QQ QJ QcWo QcSl Qb9T QcG QN Qau Qcp.
Open Scope N_scope.
Import alignment.
Import Qb50 Qup QZM.
Import QcdH Qbmi QSj QsP Qhr.
Theorem restore_ordinary_cache_clear(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:mapped s ->Yav s ->YbW bs tx log bo arr floor ->YsC s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YUH(w2n tx)prior ->cache_journal_clear s bs arr tx log ->evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->process_cache_exit start s bs arr tx msg fence first packet ->Yow s bs pl rows n bo arr tx log buf msg fence first ->cache_journal_clear t bs arr tx log/\ (forall w q,Yay s w q ->Yay t w q) /\ Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit(world&item&Gaps&Place&Cache&Sep&Tables).
pose proof(restore_process_cache start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior M Links Bounds Live Floor Clear Run Exit)as New.
enough(Both:cache_journal_clear t bs arr tx log/\ (forall w q,Yay s w q ->Yay t w q) /\ Yow t bs pl rows n bo arr tx log buf msg fence first).
{ destruct Both as(C&W&Created);exact(conj C(conj W(conj Created New))). }
destruct New as(w&next&owns&bytes&_&_&_&_&_&Loc&Curr&_).
pose proof(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_state_restore,s) (proj1 M)eq_refl _ _ Run)as Ws.
pose proof Cache as(hp&Ptr&A&Cap&Low&Ready).
pose proof Curr as(_top&_&_&_&_&Key&_).
pose proof Ready as(Key0& (_&Slot) &_&Room&_).
assert(EqW:world=w)by(assert(EqWs:FLOOKUP(globals t)(strlit "ws")=Some(ValWord world))by(exact(eq_trans Ws Key0));rewrite Key in EqWs;now injection EqWs). subst world.
destruct(Y6t s t _ Run)as(last&W&_& ->).
destruct(YNj s last bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds(YXP s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)as(_&_&_&Reserve&Pass).
assert(Same:item=next).
{ apply(descriptor_same s(empty_locals last)w item next Cache Curr).
destruct Place as(lo&hi&Min&tab&_&_&_&_&Eq&Limit&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Below:w2n bs<=w2n tx)by(unfold YbW in Bounds;lia).
assert(Bound:w2n tx<=w2n hp).
{ destruct Tables as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
rewrite(Yne s hp h Ptr H);lia. }
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->Yl(empty_locals last)b i=Yl s b i).
{ intros b i L U;unfold Yl.
refine(proj2(Pass w(w2n bs-w2n w) (fun _=>False)_ _ _(QcSl.journal_before_transaction s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior w(w2n bs-w2n w)Live Floor Links ltac:(lia))) (b+n2w i)%w _).
- unfold sourceBase in Low;lia.
- lia.
- intros ht Ph;rewrite(Yne s ht hp Ph Ptr);lia.
- unfold YD;rewrite Yq by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i&I&Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst next.
split.
{ intros other row C _ b len Seg Up Late.
destruct(live_cache_unique _ w item other row Curr C)as(-> & ->).
intros count i h row0 J I Slot0 Hp Ready0 Ne.
exact(Yi2O s last bs pl rows n bo arr tx log buf address msg fence first _ b len(YXP s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)Tables(or_intror(or_intror Seg)) (Clear w item Cache Place b len Seg Up Late)Pass count i h row0 J I Slot0 Hp(Yv5(empty_locals last)last h row0 eq_refl Ready0)Ne). }
split.
{ intros other row C;destruct(live_cache_unique s w item other row Cache C)as[-> ->];exact Curr. }
apply(creation_cache_frame last(empty_locals last)bs pl rows n bo arr tx log buf msg fence first eq_refl).
exists w,item;exact(conj Gaps(conj Loc(conj Curr(conj Sep(Reserve _ Tables))))).
Qed.
Theorem restore_ordinary_cache(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:mapped s ->Yav s ->YbW bs tx log bo arr floor ->YsC s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YUH(w2n tx)prior ->cache_journal_clear s bs arr tx log ->evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->process_cache_exit start s bs arr tx msg fence first packet ->Yow s bs pl rows n bo arr tx log buf msg fence first ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit Cold.
exact(proj2(proj2(restore_ordinary_cache_clear start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior M Links Bounds Live Floor Clear Run Exit Cold))).
Qed.
End QcdN.
Module QcdO.
Import Qte QcdJ Qaq QU QN.
Import QaF FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qlx QQ QaH Qb4 Qab Qlj QcG Qm2 QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 Qab Qap QgQ.
Import HostMemory.
Import QcbK QAm Qx9 QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdK Qdz QsB QfD Qgl QKF QcdM.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Definition ordinary_cache_branches(s:S) := (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Yd4 G s a lower ->G a -> (forall q args x body ls rt v z,reached Qdz.epilogue_call a q x ->YJ q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->lower<=clock z ->Yj call=Yj a ->G call ->G z) /\ (forall ep,evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo a Ygx ep ->evaluate(Ygx,ep)=(None,b) ->G ep ->G b)) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~(Ye6 a op/\Ycs a) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YyB G s a b lower ->Yd4 G s a lower ->G a ->G b).
Lemma ordinary_cache_split(s:S):mapped s ->ordinary_cache_branches s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M(Branches&Other);split;[|exact Other].
intros a b At D E Cut Origin Ga.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Branches a b At D E Cut Origin Ga)as(Restore&Child).
destruct(YeuV a b D E)as(ep&_&Epi&Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_&Run)|(_&_&Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
pose proof(YikE a ep G lower(proj1 Ma) (live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)Restore Epi Time Ga)as Ge.
destruct Exit as[(_&Run)|(Kind&Path&Arm)].
- left;split;[exact(YbMy ep b Run)|].
exact(proj2(proj2(cache_root_finish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room ep b(YI _ _ _ _ Epi Ma)Run Ge))).
- right;exact(Child ep Epi Kind Path Arm Ge).
Qed.
End Driver.
End QcdO.
Module QcdP.
Import QN.
Import FrameIterationWork QJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QQ QaH Qab Qlj QcG QkS QN Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 Qab Qap QgQ.
Import HostMemory.
Import QcbK QAm Qx9 QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdK QcdM QaD Qas QT Qdv Qb3 QUD QzU QQ QJ Qe9 QcSm QcSj QcSk Qne QcG QkS QN Qadn Qcp.
Open Scope N_scope.
Import alignment.
Import QcdN QcdH QcdO QcWo.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Definition replay_data(call:S):=Yav call/\YAP call dir(w2n tx) /\cache_journal_clear call bs arr tx log/\ exists address,Yks call bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Theorem ordinary_replay_call(call z:S)v:mapped call -> (forall b k,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->YbW bs tx log bo arr floor ->evaluate(Yh guestFn_state_restore,call)=(Some(panSem.Return v),z) ->G call -> (FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->replay_data call) ->G z.
Proof.
intros Ms Base Bounds Ev Gc Replay.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdCx call z v Eq Ev)as ->.
exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call(empty_locals call)eq_refl Gc).
- pose proof(Replay Ne)as Direct.
destruct Direct as(Links&Limit&Clear&address&Live).
destruct Gc as(R&Cold&Cache).
split.
+pose proof(YiO7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns call z address Ms Links Bounds Live(proj2 R)Limit)as Separate0.
destruct(Y6t call z _ Ev)as(last&W&_& ->).
destruct(YiO5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns call(empty_locals last) (fun b len K=>Base b len(or_introl K))Separate0 call last eq_refl eq_refl W)as(addr&prior&Seed&Steps).
apply(YgR last(empty_locals last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
exact(YiNx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns call last addr prior Base Room Ms Links Bounds Seed W R Steps).
+destruct Live as(prior&Live&Floor).
exact(restore_ordinary_cache start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior Ms Links Bounds Live Floor Clear Ev Cache Cold).
Qed.
End Driver.
End QcdP.
Module QcdQ.
Import Qcp.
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
Import SourceSemantics Parameters.
Import asm.
Import Qbh3 QZ Qdv QBm Qaa Qap Qpl Qnc QN Qat Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QMm QcWr QcdP QFo QcdH QsP QcD Qe5 QzU Qas QQ Qby.
Lemma YikL(x y:T)bs pl rows n bo arr tx log buf dir msg fence first floor:mapped x ->YbW bs tx log bo arr floor ->Yav x ->Yow x bs pl rows n bo arr tx log buf msg fence first ->cache_journal_clear x bs arr tx log ->YiY1 bs pl rows n bo arr tx log buf dir msg fence first x ->YlR x y ->replay_data bo arr pl rows n bs msg tx log buf dir fence first y.
Proof.
intros M Bounds Links(world&item&_&Place&Cache&_&Tables)Clear Start Op.
destruct(YiY4 bs pl rows n bo arr tx log buf dir msg fence first x y floor M Bounds Start Op)as(Limit&End).
destruct Op as(G&D&B&W).
destruct Bounds as(Before&After&Bo&Arr&_).
destruct Start as(_&address&prior&Prev&Fit).
pose proof(YXP x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Prev)as Live.
pose proof Live as(rn&_&_&N&Cap&_&_& (h&_&_&_&H&Al&Max&_&TL&MF&Fst&Limit0&_) &_).
assert(Keep:forall a,w2n a+8<=w2n h ->memory y a=memory x a).
{ intros a A;apply W;change(w2n h<=scratchStart)in Max;lia. }
split.
- refine(YtH x y bs tx msg fence first _ h h Tables _ Links).
constructor;[exact H|unfold Yn;now rewrite G|exact Al|split;[lia|exact Max]|now rewrite G|now rewrite G|exact D|exact B|exact Keep].
- refine(conj Limit(conj _ End)).
assert(New:Yay y world item).
{ destruct Cache as(top&P&A&Top&Low&C).
exists top;refine(conj _(conj A(conj Top(conj Low _)))).
- unfold Yn;now rewrite G.
- refine(Yjd x y top top world item C(N.le_refl _)_ D B _);[now rewrite G|].
intros b len a R(_&Hi);apply W.
pose proof(proj2(proj2(Yl7 x top world item Low C b len R))).
change(w2n top<=scratchStart)in Top;lia. }
intros w row Cy _ b len Seg Up Late.
destruct(live_cache_unique y world item w row New Cy)as(-> & ->).
pose proof(Clear world item Cache Place b len Seg Up Late)as Sep.
intros count i hp r J I Slot Hp Ready NotTx.
rewrite G,N in J;injection J as<-.
unfold Yn in Hp;rewrite G,H in Hp;injection Hp as<-.
rewrite(YeYW x y log tx h i 0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Keep)in Slot.
refine(Sep rn i h r N I Slot H _ _).
+pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt y x h h _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)).
intros c k a Region(Lo&Hi);symmetry;apply Keep;pose proof(YSc y h r c k Ready Region);lia.
+intros(off&Io&S);apply NotTx;exists off;split;[exact Io|].
unfold Yl in S|-*;rewrite Keep;[exact S|].
rewrite Yq by(pose proof(w2n_lt h);cbn in Io;lia);cbn in Io;lia.
Qed.
End QcdQ.
Module QcdR.
Import QZ QcdJ QfJ QN.
Import FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qlx QQ QaH Qab Qlj QcG Qm2 QN Qae Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 Qab Qap QgQ.
Import HostMemory.
Import QcbK QAm Qx9 QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdK Qdz QcdM Qas QT Qdv QQ Qac QJ Qe9 QcSm QcSj QcSk Qne QcG QN Qak Qcp.
Open Scope N_scope.
Import alignment.
Import QcdN QcdH QcdO QcWo.
Import QRV Qhe Qe9 Qae QsP QcD QcdI QSj QAm QcWr.
Import ListNotations.
Lemma cache_clear_same(x y:S)bs arr tx log:Yj y=Yj x ->cache_journal_clear x bs arr tx log ->cache_journal_clear y bs arr tx log.
Proof.
intros E Old w row Live Place b len Seg Up Late count i hp r J I Slot Hp Ready NotTx.
assert(X:Ycm x w bs).
{ change(Ycm(Yj x)w bs);rewrite<-E;exact Place. }
pose proof(Ypm y x w row Live(f_equal(fun s=>(memory s,globals s)) (eq_sym E)) (f_equal(@memaddrs 64 _) (eq_sym E))(f_equal(@be 64 _) (eq_sym E)))as C.
assert(G:globals y=globals x)by exact(f_equal(@globals 64 _)E).
assert(M:memory y=memory x)by exact(f_equal(@memory 64 _)E).
unfold Yl in Slot,NotTx;unfold Yn in Hp;rewrite G in J,Hp;rewrite M in Slot,NotTx.
exact(Old w row C X b len Seg Up Late count i hp r J I Slot Hp(Yv5 y x hp r(eq_sym E)Ready)NotTx).
Qed.
Lemma epilogue_cache_clear(start a ep:S)bs pl rows n bo arr tx log buf dir msg fence first floor packet frames:mapped a ->Yav a ->YbW bs tx log bo arr floor ->Yf9 bs pl rows n bo arr tx log buf msg fence first a frames ->YAP a dir(w2n tx) ->Yow a bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start a bs arr tx msg fence first packet ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->cache_journal_clear ep bs arr tx log/\(forall w q,Yay a w q ->Yay ep w q).
Proof.
intros M Ca Bounds Head Limit Cold Exit Epi.
refine(YikE a ep(fun x=>cache_journal_clear x bs arr tx log/\ forall w q,Yay a w q ->Yay x w q)0(proj1 M)_ _ Epi(N.le_0_l _) (conj(proj1(YikD a bs pl rows n bo arr tx log buf msg fence first frames Head))(fun _ _ C=>C))).
{ intros x y E(C&Keep);split;[exact(cache_clear_same x y bs arr tx log E C)|].
intros w q L;exact(Ypm x y w q(Keep w q L) (f_equal(fun s=>(memory s,globals s))E) (f_equal(@memaddrs _ _)E) (f_equal(@be _ _)E)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same(Clear&Keep).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as ->.
destruct(YikF a call bs pl rows n bo arr tx log buf msg fence first frames dir Same Ca Limit Head)as(Links&_&_&address&prior&Live&Floor).
destruct(restore_ordinary_cache_clear start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior Mx Links Bounds Live Floor Clear Ev(process_exit_frame start a call bs arr tx msg fence first packet Same Exit) (creation_cache_frame a call bs pl rows n bo arr tx log buf msg fence first Same Cold))as(C&Transfer&_).
exact(conj C(fun w row L=>Transfer w row(Keep w row L))).
Qed.
End QcdR.
Module QcdS.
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
Import QfL Qas Qdv QzU QQ Qab QcSl Qb9T QN Qae Qcp.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QkD Qb5 Qup.
Import QbXh Qb2 Qb9U Qap QjO QZ QcXJ QcWr QJ ProtectedGlobal QU Qag Qev.
Import Qad Qaa.
Lemma YikM {F}(en sn mid:state 64 F)child bs pl rows n bo arr tx log buf dir msg fence first floor(owns:word 64->N->Prop):mapped en ->YbW bs tx log bo arr floor ->Yav en ->Ybi en child msg ->YH child ->YiY1 bs pl rows n bo arr tx log buf dir msg fence first en -> (forall b len,owns b len ->88<=w2n b/\24<=len) ->YfH dir(w2n arr+128) (w2n tx)owns en ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Yl sn child 160<>panSem.Word(n2w 0) ->evaluate(YcH,sn)=(None,mid) ->Yl mid child 160<>panSem.Word(n2w 0) /\ YfH dir(w2n arr+128) (w2n tx)owns mid/\Ybi mid child msg.
Proof.
intros M Bounds Links Child Fr(_&addr&prior&State&Floor)Sizes Read Eq K C NZ Run.
assert(Ms:mapped sn)by(change(mapped(Yj sn));now rewrite Eq).
destruct(YgNY sn mid child Ms K C NZ Run)as(e&last&Fe&W&Fl).
pose proof(eq_trans Fe Eq)as Frame.
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Frame).
pose proof(Ycc en e Frame Links)as Le.
pose proof(YLw en e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Frame State)as Live.
pose proof(YXP e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Live)as Old.
destruct(YNj e last bs pl rows n bo arr tx log buf addr msg fence first floor Me Le Bounds Old W)as(_&_&Protected&_&Pass).
split.
{ unfold Yl;rewrite(f_equal(@memory _ _)Fl:memory mid=memory last).
rewrite(proj1 Protected).
- rewrite(f_equal(@memory _ _)Fe:memory e=memory sn);exact NZ.
- change(w2n Yy)with scratchStart;destruct Fr as(L&Top&_).
rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
split.
2:{ exact(YoC last mid child msg(f_equal memory Fl) (Yf2h e last bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first child Old Protected Pass Fr(YoC en e child msg(f_equal memory Frame)Child))). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof Live as(_&_&_&_&_&_& (hp&_&_&_&H&_&Max&_&Tx&Fence&Msg&Fit&_) &_).
refine(YPz dir tx _ owns sn mid Ms(Yo8 _ _ _ _ en sn Eq Read)_ Dom Byte _ _ _).
- intros h Ptr.
assert(He:Yn e h)by(change(Yn(Yj e)h);now rewrite Fe).
unfold Yn in He,H;rewrite H in He;injection He as<-.
destruct(proj2(proj2(proj2 Protected)) (w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Max))))as(top&Stop&G&_).
exists top;split;[change(Yn(Yj mid)top);now rewrite Fl|exact G].
- refine(Yao(strlit "bal_accounts")Yht _(YcH,sn)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
- refine(Yao(Yag false)Yht _(YcH,sn)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
- intros b len O _ End p Cell;destruct(Sizes b len O)as(L&Size).
assert(Below:forall q,Yn e q ->w2n b+len<=w2n q).
{ intros q Q;unfold Yn in H,Q;rewrite H in Q;injection Q as<-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Le End)as Group.
exact(eq_trans(f_equal(fun x=>memory x p)Fl) (eq_trans(proj2(Pass b len(fun _=>False)L Size Below Group)p Cell)(f_equal(fun x=>memory x p)Fe))).
Qed.
End QcdS.
Module QcdT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QbRb QT Qap QaG QQ QJ Qaj QcG Qae Qby Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import Qag Qhr.
Theorem YikN {F}(en z:state 64 F)child hp err:mapped en ->YF en child ->YH child ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->table_heap_frame en z hp hp/\ FLOOKUP(globals z)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\ FLOOKUP(globals z)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") /\ FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals en)(strlit "ws").
Proof.
intros M Active Fr Ptr Al Max Run.
set(P:=fun x:state 64 F=>table_heap_frame en x hp hp/\ FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\ FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts")).
assert(Init:P en).
{ split;[constructor;auto;lia|auto]. }
assert(Heap:forall x,P x ->exists p,Yn x p/\aligned 3 p/\w2n p<=w2n Yy).
{ intros x(Frame&_);destruct Frame;exists hp;auto. }
assert(Transfer:forall x y p,mapped x ->table_heap_frame x y p p ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y).
{ intros x y p Mx[X Y Ay By B T D E Keep]A I([U V _ _ B0 T0 D0 E0 Prior] &A0&I0).
assert(Eq:p=hp)by(unfold Yn in X,V;rewrite X in V;now injection V).
subst p;split;[|exact(conj(eq_trans A A0)(eq_trans I I0))].
constructor;try assumption;try congruence.
intros a End;rewrite Keep,Prior by assumption;reflexivity. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq D E Px.
pose proof(f_equal fst Eq:memory y=memory x)as Mem;pose proof(f_equal snd Eq:globals y=globals x)as Gl.
pose proof Px as([_ Top _ _ _ _ _ _ _] &_).
apply(Transfer x y hp Mx);[constructor;[exact Top|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact E|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Px]. }
destruct(Yg7I P child Fr Move Heap Transfer en z err M(conj Init Active)Run)as(Frame&A&I).
exact(conj Frame(conj A(conj I(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_create_finish,en)(proj1 M)eq_refl _ _ Run)))).
Qed.
End QcdT.
Module QcdU.
Import Qae QAm Qap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcK Q2V QPs Qcs FrameIterationWork QbQ Qap QaG QbP QaV QQ Qrv Qka Qac Qaq QJ QaU Qab Qaj QcSR Qlj QcG QN QT5 QoD QcI.
Import Q9h Qfz SiteTracker Qzp QSA Qbxf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcST QG QT Q7Q.
Import extra.
Import QcbK QAm Qx9 Qhr QSE Qag Qby.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdK QcdM Qjx.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation step x y:=(G x ->G y).
Lemma ordinary_keep(x y:S)hp:mapped x ->Yn x hp ->memaddrs y=memaddrs x ->be y=be x ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->Yetp x y ->step x y.
Proof.
intros M H Dom Byte Ws(Keys&Words) (Re&Cold&Cache).
pose proof(proj1 Re)as(top&os&fs&warm&Ptr&Al&Max&_).
assert(Eq:hp=top)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
assert(Frame:table_heap_frame x y hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia]. }
split.
- refine(YhJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Re Owned Room Frame _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame Ws Cold Cache).
Qed.
Lemma ordinary_scratch_step(p:prog 64)(x y en:S)o:mapped en ->reached Qcs.finish_body en p x ->Yetp x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M At Frame E R.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&_).
refine(ordinary_keep x y hp Mx Ptr Dom Byte _ Frame R).
exact(Yao _ _(proj1 ws_pointer_after_init) (p,x) (proj1 Mx) (proj1(Yaf _ _(proj1 ws_pointer_after_init)Qcs.finish_body en p x(proj1 M)eq_refl At))_ _ E).
Qed.
Definition ordinary_finish_writers(en:S) :=forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcs.finish_body en site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->match YB9 f with|finish_other=>step call z|finish_stack|finish_copy=>G call ->YRC x f args|_=>True end.
Theorem ordinary_finish_effects(en z:S)r:mapped en ->empty_word en -> (exists kid rec parent,YF en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ memory en rec=panSem.Word parent/\YH kid/\YH parent) ->ordinary_finish_writers en ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->step en z.
Proof.
intros M EmptyAtEntry(kid&rec&parent&Active&Cur&Par&Fk&Fp)Calls Run Flow Cut Init.
set(P:=fun x:S=>exists y,mapped y/\G y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y&My& (Ry&W) &E&D&B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
apply(ordinary_keep y x h My Ptr D B);[now rewrite Gl|split;intros;[now rewrite Gl|now rewrite Mem]|exact(conj Ry W)]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcs.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.Qfz.Yyn Qcs.finish_body en P Qcs.finish_body).
{ refine(Yeu6 Qcs.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx HostMemory.HostMemory)E)|exact(f_equal(@memaddrs 64 HostMemory.HostMemory)E)|exact(f_equal(@be 64 HostMemory.HostMemory)E)].
- intros k e K x o y Lex Px E Out;pose proof(Y8 _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(Y8 _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
split.
2:{ destruct(YfQo en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev&Ev&Fr).
destruct(Yse _ _ _ _ _ At EmptyAtEntry)as(empty&Name).
intros a Low;cbn[Yec9]in H;destruct(Ykr de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&m&Dst&Val&Write& ->)];[reflexivity|].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YZD _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(YdhM _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);refine(YEB _ _ _ _ _ _ _ Write).
rewrite(Yd9U x de k ev dst Off Ev Dst);cbn;split;[apply(Yrv ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Y8 _ _ _ _ Lex)as At.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YI _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YRC x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(YB9 f)eqn:Kind.
- left;unfold YRC;rewrite Kind;exact Logic.I.
- left;unfold YRC;rewrite Kind;exact(YfQo en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- left;exact(Site R).
- left;exact(Site R).
- exfalso;rewrite(YhHF f Kind)in Here;exact(Yfsf en x site args Lex Here).
- right;exact Site. }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(ordinary_scratch_step body(set_locals ls(dec_clock x))y en o M Inside(Yeu1 x y f args body ls rt o Mx(Yse _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(lr0 _ _)(Intro en M Init)Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End Driver.
End QcdU.
Module QcdV.
Import QFo Qcp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QbjW QbjV QbjX QbRb QZ QT QU Qaa Qap Qbk QaG QaV QQ Qzh Qac QJ QaU Qaj QFo QcG QY Qae Qby Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QcdT QMd QcdU Qx9 QSE.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Definition ordinary_publications(entry:S):=forall x fin hp len v,reached(Yh guestFn_create_finish)entry(Yh guestFn_set_code)x ->Y0r bs tx msg fence first x ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Yav x ->G x ->G fin.
Theorem ordinary_deposit(entry last:S)child r:mapped entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YF entry child ->YH child -> (forall v,r=Some(panSem.Return v) ->Yi0u entry bs tx msg fence first child/\Yav entry/\ordinary_publications entry) ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->Yah r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Targets Run Flow Time(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Cap&_).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as((pm&key&Ch&Ms&Cell&Above&Held) &Links&Publish).
destruct(YgqK entry last child pm ret M Active Ch Ms Run)as(len&c&done_&Visit&Narg&Small&_&Msg&_&Fee&Install&Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yn c hp)by(unfold Yn;rewrite(proj1 Fee);exact H).
destruct(YgqM c done_ hp len ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Fr&Gl&Body&Close& (m&addr&LocalMsg&Addr&Read) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(YW6 entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(YgqJ entry c x child _ Fee Gl High)as(_&Keep).
unfold Yl in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_&Roof&_);rewrite(Yq child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:Y0r bs tx msg fence first x).
{ destruct(Yi0t entry bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YHm entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaP _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YhJ entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia) (YtH entry x bs tx msg fence first owns _ _(proj1 Reg)Step Links) (conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
assert(Eq:Yx last=Yx y)by(rewrite<-Back;exact(f_equal(@Yx _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top&_&_&_&Top&_).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room y last top(YI _ _ _ _ Body(path_mapped _ _ _ _ M Hit))Top _ _ _ _ Py).
+rewrite D,<-(f_equal(@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+rewrite B,<-(f_equal(@be _ _)Close:be done_=be y),Bi,(Qbk.reached_byte_order _ _ _ _ Visit);reflexivity.
+now rewrite Globals.
+split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YikN entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step&A&I&W).
split.
+exact(YhJ entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.
End QcdV.
Module QcdW.
Import Qao Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe Qab QN Qau Qat Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD Qml.
Import QnY Qa4 QU ProtectedGlobal QQ.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qap Qa4 ProtectedGlobal QU QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QAm Qas QT QQ QJ QcWo QcG QN Qau Qae.
Open Scope N_scope.
Import alignment.
Import QbZ Qup.
Import QcdH Qbmi QSj QsP QbEB QjU Qb2 Qe5.
Theorem ordinary_access_cache(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv:mapped s ->Ya s(strlit "child")child ->YH child ->YfF s h child ac sk ->Ybi s child msg ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->Yow s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Ch Fr Access Links Run(world&item&Gaps&Place&Cache&Sep&Tables) (w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Loc&Live&Gap&Apart&Old).
destruct(live_cache_unique s world item w q Cache Live)as(<- & <-).
set(X:=YnU w q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Bs:X bs 80)by(left;left;left;left;auto).
assert(Tx:X tx 72)by(left;left;right;auto).
assert(Msg:X fence(w2n first-w2n fence))by(left;right;auto).
destruct(Yaz YA(Yh guestFn_rollback_child_access)s)as(k&Eff).
destruct(YfRA s t bs tx msg fence first X child h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Eff)as(_&New&Keep&_).
set(Both:=fun b len=>X b len \/owns b len).
pose proof(Yi6 s bs tx msg fence first X owns Tables Old)as All.
pose proof(proj1(proj2(YfRA s t bs tx msg fence first Both child h ac sk rv k M Ch Fr Access Links All(or_introl Bs)(or_introl Tx)(or_introl Msg)Run Eff)))as NewAll.
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbU key _(YbM key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Cache as(hp&Ptr&Al&Max&Low&Ready).
assert(Current:Yay t w q).
{ exists hp;split;[unfold Yn;now rewrite Keys|].
refine(conj Al(conj Max(conj Low(Yjd s t hp hp w q Ready(N.le_refl _) (Keys _)Dom Byte _)))).
intros b len a C A;exact(Keep b len a(or_intror C)A). }
assert(Placed:Ycm t w bs).
{ destruct Place as(lo&hi&Minimum&Forest).
exists lo,hi;split;[exact Minimum|].
apply(YgFK s t w bs lo hi hp q Forest Ready).
intros a A B Diff;exfalso;apply Diff.
apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;left;left;right;right;right;right;right;auto.
- unfold YD;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split.
- exists w,q;exact(conj Gaps(conj Placed(conj Current(conj Sep New)))).
- exists w,q,Both,bytes;refine(conj(or_intror Region)(conj MsgGap(conj(or_intror Owned) (conj End(conj Work(conj Placed(conj Current(conj Gap(conj _ NewAll))))))))).
intros b len Reg Up;destruct(Apart b len Reg Up)as(Safe&O);exact(conj Safe(or_intror O)).
Qed.
End QcdW.
Module QcdX.
Import QU Qap QjU Qb2 QkD QcXL.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qa4 QQ QbEB Qay Q8i QcG QN Qat Qao QaT Qae.
Open Scope N_scope.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(lo ceiling:N).
Local Abbreviation reg s:=(YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem YikO z rv ch h ac sk:mapped call ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ya call(strlit "child")ch ->YH ch ->YfF call h ch ac sk ->Ybi call ch msg ->YfH dir lo ceiling owns call ->evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->reg call ->reg z.
Proof.
intros M Bs Tx Msg Ch Fr Access Links(p&parts&records&zones&ix&Ptr&Frozen&Span)Run(Tables&Catalog).
destruct(Yaz YA(Yh guestFn_rollback_child_access)call)as(k&Work).
destruct(YfRA call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)as(_&Post&Keep&_&hp&old&fresh&Layout&Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall key,FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intro key;refine(YbU key _(YbM key 12)_ _ call z _(proj1 M)Run);vm_compute;reflexivity. }
split;[exact Post|].
pose proof(proj1 Layout)as HP;unfold Yn in Ptr,HP;rewrite HP in Ptr;injection Ptr as<-.
refine(YiZc call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp hp old fresh[ac;sk]ceiling parts records zones ix M Catalog Layout Cold _(N.le_refl _) (Keys _) (Keys _)Dom Byte Frozen _).
- unfold Yn;rewrite Keys;exact HP.
- intros b len P a;exact(Keep b len a(proj1(Span b len P))).
Qed.
End Rollback.
End QcdX.
Module QcdY.
Import Qae QAm Qad Qap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcK Q2V Qcs FrameIterationWork QbQ Qap QaG QaV QQ Qka QJ Qab QcSR Qlj QcG QN.
Import SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcST QG QT QU Q7Q QdF.
Import extra.
Import QcbK QAm Qx9 QSE Qby.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdK QcdM Qjx QT QpT QU QcK QbQ Qap Qaks Qakt Qam QaG QaV QQ QU4 Qka QdF QbX QJ Q7Q QcG Q98 QazI QN QzW Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alignment.
Import QcdU.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation step x y:=(G x ->G y).
Definition reuse_case(call:S):=exists len cap,Ya call(strlit "n")len/\ eval call(Ybc(strlit "ev")216)=Some(ValWord cap) /\len<>n2w 0/\w2n len<=w2n cap.
Lemma ordinary_retdata(x z:S)args body ls rt r ev:mapped x ->YF x ev ->YH ev ->empty_word x ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->let call:=set_locals ls(dec_clock x)in(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z) ->evaluate(body,call)=(r,z) ->Yah r ->step call z.
Proof.
intros M Ev Fr Ew Enter call Reuse Run Flow(Reg&Cold&Cache).
destruct Ew as(empty&Empty).
pose proof(proj1 Reg)as(hp&os&fs&warm&Layout).
change(YIA call bs tx msg fence first hp os fs warm owns)in Layout.
pose proof Layout as(Ptr&Al&Max&BsEnd&TxEnd&Fence&Msg&FF&_&_&_&_&_&Gr&_).
pose proof(YF6 x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:Ypj(strlit "set_retdata")=Yh guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(QzW.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val&N&Shape).
destruct(YfI val Shape)as(len& ->).
destruct(YcD x z(strlit "set_retdata")args(Yh guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yrv ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(decide(len=n2w 0))as[->|Nonzero].
+destruct(Y9C call z ev empty rv Arg Ev Empty Run)as(Gl&W).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room call z hp M Ptr Dom Byte _ _(conj Reg(conj Cold Cache))).
*now rewrite Gl.
*split;[intros;now rewrite Gl|intros a Low;apply W;apply Away;exact Low].
+destruct(YEV call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap&Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ refine(Reuse _(ex_intro _ len(ex_intro _ cap(conj Arg(conj Cap(conj Nonzero ReuseCase))))) (conj Reg(conj Cold Cache))).
intros ->.
destruct(Qaru.Ye2v x _ _ ls rt(proj1 M)Enter)as(src&size&Args&_&N2).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg;exfalso;apply Nonzero;unfold ValWord in N2,Arg;congruence. }
pose proof(YdfO call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(Ydef call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=Ydeb hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold Yn;now rewrite Keys,FLOOKUP_UPDATE|unfold top,Ydeb,Yac;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
split.
*refine(YhJ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE.
*refine(packet_cache_open start call z hp top bs pl rows n bo arr tx log buf msg fence first packet Frame _ Cold Cache).
now rewrite Keys,FLOOKUP_UPDATE.
Qed.
End Driver.
End QcdY.
Module QcdZ.
Import QAm Qap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcK Q2V QPs Qcs FrameIterationWork QbQ Qap QaG QbP QaV QQ Qac Qaq QJ Qab QcSR Qlj QcG QN.
Import SiteTracker Qzp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcST QG QT QU QCR Q7Q Q7V QdF QQW.
Import extra.
Import QcbK QAm Qx9 QSE Qby.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdK QcdM Qjx QcdU QcdY.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation step x y:=(G x ->G y).
Definition ordinary_other(f:funname) (args:list(exp 64)) (call z:S) :=if bool_decide(f=strlit "set_retdata")then args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z else if bool_decide(f=strlit "rollback_child_access")then(~exists child,Ya call(strlit "child")child/\YKQ(memory call)child 168 264/\YKQ(memory call)child 176 272) ->step call z else if bool_decide(f=strlit "incorporate_child_on_success")then forall parent,YF call parent ->YH parent ->~YeuH call parent ->step call z else step call z.
Definition ordinary_heavy_writers(en:S) :=forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcs.finish_body en site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->match YB9 f with|finish_other=>ordinary_other f args call z|finish_stack|finish_copy=>G call ->YRC x f args|_=>True end.
Theorem ordinary_writers_from_heavy(en:S):mapped en ->empty_word en -> (exists kid rec parent,YF en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ memory en rec=panSem.Word parent/\YH kid/\YH parent) ->ordinary_heavy_writers en ->ordinary_finish_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en.
Proof.
intros M Empty(kid&rec&parent&HeadActive&Cur&Par&Fk&Fp)Calls site f args x body ls rt r z Pick Lex Here Enter call Body End Time.
pose proof(Calls site f args x body ls rt r z Pick Lex Here Enter Body End Time)as Site.
destruct(YB9 f);try exact Site.
pose proof(Y8 _ _ _ _ Lex)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
destruct(YfQo en x site kid rec parent(proj1 M)HeadActive Cur Par Fk Fp Lex)as(ev&Active&Placed).
unfold ordinary_other in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
exact(ordinary_retdata start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x z args body ls rt r ev Mx Active Placed(Yse _ _ _ _ _ At Empty)Enter Site Body End).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+apply bool_decide_spec in UndoAccess;subst f.
destruct(YcD x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room _ call z en _ M Inside(Yeu8 call z child rv Mx Ch Ac St Body)Body).
*exact(Site Different).
+destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success;[|exact Site].
apply bool_decide_spec in Success;subst f.
destruct(YcD x z(strlit "incorporate_child_on_success")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
destruct(classic(YeuH call ev))as[Zero|Other].
2:{ exact(Site ev Active Placed Other). }
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room _ call z en _ M Inside(proj1(YeuI call z ev rv Mx Active Placed Zero Body))Body).
Qed.
End Driver.
End QcdZ.
Module Qcda.
Import QkD QfL Qcp Qyd QcdV QcKb QKg QcdP Qdv Qas QaD Qb3 QcdW QcdX QcXP Qb2 QcK Qbp Qa3 Qaq QdF.
Import Q2V QPs Qzp SiteTracker QcST QCR QQW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaD QfL Qup Qas QZ QU Qdv QjO Qcs FrameIterationWork Qa3 QaV QaP QQ QaH Qac QJ Qab QcWv QkD QcX2 Qlj Qne QhK QgQ QcQq QfI QcG QN Qcp.
Import QG Qb3 QcXB Q5F Qap Qby QaG QT QcX8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QqG QcXO Qtd QXe Q4s QR9 Qbxf.
Local Opaque guestAst.
Import QcdZ QcdY Qx9 QSY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Definition ordinary_rows_with(pub:S->Prop)(en:S) :=forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcs.finish_body en site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YB9 f=finish_other ->f<>strlit "set_retdata" ->if bool_decide(f=strlit "rollback_child_access")then(~exists kid,Ya call(strlit "child")kid/\YKQ(memory call)kid 168 264/\YKQ(memory call)kid 176 272) ->G call ->YfH dir(w2n arr+128) (w2n tx)owns call/\ (forall kid,YF en kid ->Ybi call kid msg)else if bool_decide(f=strlit "incorporate_child_on_success")then forall ev,YF call ev ->YH ev ->~YeuH call ev ->G call ->G z else if bool_decide(f=strlit "state_restore")then G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->replay_data bo arr pl rows n bs msg tx log buf dir fence first call else f=strlit "create_finish" ->G call ->forall v,r=Some(panSem.Return v) -> (forall kid rec,YF en kid ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yi0y en bs tx msg fence first kid rec) /\ Yav en/\pub call.
Definition ordinary_row_writers:=ordinary_rows_with(ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Lemma ordinary_rows_resolve(pub:S->Prop) (en:S):mapped en ->ordinary_rows_with pub en -> (forall call,reached Qcs.finish_body en(Yh guestFn_create_finish)call ->pub call ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->ordinary_row_writers en.
Proof.
intros M Rows Resolve site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"));[exact Req|].
destruct(bool_decide(f=strlit "incorporate_child_on_success"));[exact Req|].
destruct(bool_decide(f=strlit "state_restore"));[exact Req|].
intros Name Live v Ret;destruct(Req Name Live v Ret)as(Rec&Links&Pub).
split;[exact Rec|split;[exact Links|];apply Resolve;[|exact Pub]].
subst f;pose proof(Y8 _ _ _ _ Lex)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(B:body=Yh guestFn_create_finish)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(reached_child _ _ _ _ _ _ Visit(YdIo site _ args x _ ls rt Here Enter)).
Qed.
Definition ordinary_parent_layout(fin:S)child rec parent prev:=YGz fin child rec parent prev/\Yl fin parent 216=panSem.Word(n2w 0) /\ (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yl mid parent 216=panSem.Word(n2w 0)).
Lemma ordinary_writers_from_rows fin child rec parent prev: (forall b k,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet ->ordinary_parent_layout fin child rec parent prev ->ordinary_row_writers fin ->ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns fin.
Proof.
intros Base Bounds Room(Facts&Zero&Creation)Rows.
assert(Bs:owns bs 80)by(apply Base;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Base;left;left;right;auto).
assert(Msg:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
pose proof Facts as(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38).
intros site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut.
destruct(YB9 f)eqn:Kind;try exact Logic.I.
- pose proof(YhHD _ Kind)as Name;subst f;intros _;unfold YRC;rewrite Kind.
destruct(Yg6j fin x site args rec parent prev hp ew H1 H3 H5 H7 H11(or_introl Zero)H10 H9 H15 H16 H17 H31 H32(fun sn mid A B C R=>match H33 sn mid A B C R with conj Pl(conj Room(conj Heap _))=>conj Pl(conj Room Heap)end)H34 H35 Lex Here)as(Parent&_&Write).
exists parent;auto.
- pose proof(YhHE _ Kind)as Name;subst f;intros _;unfold YRC;rewrite Kind.
exact(Yeu3 x z args body ls rt r(path_mapped _ _ _ _ H1(Y8 _ _ _ _ Lex))Enter Eval End(Yg6R fin x site args rec parent H1 H3 H4 H7 H25 H30 Lex Here)).
- destruct(decide(f=strlit "set_retdata"))as[->|Diff].
2:{ pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
2:{ assert(Name:f=strlit "create_finish").
{ apply NNPP;intro No.
assert(Other:f<>strlit "state_restore")by(intros ->;discriminate Undo).
pose proof(YiZi f Allow Kind Other No)as Light.
unfold YiZh in Light;rewrite Roll,Merge in Light.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret;[apply bool_decide_spec in Ret;contradiction|discriminate]. }
subst f;change(G call ->G z);intro Live.
pose proof(path_mapped _ _ _ _ H1(Y8 _ _ _ _ Lex))as Mx.
destruct(YfQo fin x site child rec parent(proj1 H1)H2 H3 H4 H6 H7 Lex)as(ev&Active&Placed).
assert(B:body=Yh guestFn_create_finish)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
refine(ordinary_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call z ev r Mx(Base _ _(or_intror(conj eq_refl eq_refl)))Room Active Placed _ Eval End Cut Live).
intros v Ret;destruct(Req eq_refl Live v Ret)as(Record&Links&Publish).
destruct(Yi0z fin x site args rec child bs tx msg fence first _ ls rt(proj1 Mx)H3 H2(Record child rec H2 H3)Lex Here Enter)as(Child&Key).
change(YF x child)in Child;unfold YF in Active,Child.
rewrite Active in Child;injection Child as<-;refine(conj Key(conj _ Publish)).
destruct(Record ev rec H2 H3)as(kind&pm&Tag&Field&_).
destruct(Yi0x fin x site args rec kind ev pm H3 Tag H2 Field Lex Here)as(_&_&Frame&_).
exact(Ycc fin call Frame Links). }
apply bool_decide_spec in Undo;subst f.
pose proof(path_mapped _ _ _ _ H1(Y8 _ _ _ _ Lex))as Mx.
destruct(YcD x z(strlit "state_restore")args body ls rt r(proj1 Mx)restore_quiet Enter Eval End)as(rv& ->).
assert(B:body=Yh guestFn_state_restore)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;change(G call ->G z);intro Live.
exact(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Room call z rv Mx Base Bounds Eval Live(Req Live)). }
apply bool_decide_spec in Merge;subst f;exact Req. }
apply bool_decide_spec in Roll;subst f.
change((~exists kid,Ya call(strlit "child")kid/\YKQ(memory call)kid 168 264/\YKQ(memory call)kid 176 272) ->G call ->G z).
intros Different Live.
destruct(Req Different Live)as(Limit&Links).
destruct(YiZq fin x child rec parent prev site args body ls rt Facts Lex Here Enter Different)as(Ch&_&h&ac&sk&Access&_).
pose proof(path_mapped _ _ _ _ H1(Y8 _ _ _ _ Lex))as Mx.
destruct(YcD x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Eval End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;destruct Live as(Reg&Cold&Cache).
split.
- exact(YikO call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(w2n arr+128) (w2n tx)z rv child h ac sk Mx Bs Tx Msg Ch H6 Access(Links child H2)Limit Eval Reg).
- exact(ordinary_access_cache start call z bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv Mx Ch H6 Access(Links child H2)Eval Cold Cache). }
change(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->G call ->G z).
intros Nonliteral(len&room&Arg&Read&NZ&Fits).
destruct(YfQo fin x site child rec parent(proj1 H1)H2 H3 H4 H6 H7 Lex)as(ev&Active&Placed).
pose proof(YiZo fin x site args rec parent ev H1 H3 H5 H7 Zero H31(fun ds a T E R=>proj1(H32 ds a T E R))Creation H34 Lex Here Active Nonliteral)as Empty.
pose proof(path_mapped _ _ _ _ H1(Y8 _ _ _ _ Lex))as Mx.
rewrite(QSY.YWg call ev 216 _ Mx Placed Active ltac:(cbn;auto)Empty)in Read.
injection Read as<-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite<-(n2w_w2n len);f_equal;lia.
Qed.
End Driver.
End Qcda.
Module Qcdb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QP2 SiteTracker QF4 Qe0 QFr QtL QjO QAJ QZ Qap QN QT QJ QU.
Open Scope N_scope.
Import QUo Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QhD.
Lemma YikP {F}(e sn:state 64 F)rec kind pm:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 16=panSem.Word kind ->Yl e rec 40=panSem.Word pm ->lreach(Yh guestFn_finish_child)e YcH sn ->Ya sn(strlit "kind")kind/\Ya sn(strlit "msg")pm.
Proof.
intros Cur Tag Field R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,YcH<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Yfss _ _ _ NW Rl)as ->.
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?s _=Some ?a=>assert(T:a=ValWord kind)by(apply(YGJ s rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
subst v2.
lazymatch type of Ev3 with eval ?s _=Some ?a=>assert(T:a=ValWord pm)by(apply(YGJ s rec 40 pm a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3])end.
subst v3.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- exfalso;refine(Yfsq _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
End Qcdb.
Module Qcdc.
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
Import SourceSemantics Parameters.
Import asm.
Import QfL Qbh3 QbXh Qbh4 Q2k Qup Qas QZ QT QU QPO Qdv Q5Z QD7 QWF QjO Qcs Qap QaG Qtb QQ QJ Qab Q5F QcX2 Qb9T QcR2 QcR6 QjJ QN Qa2 Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QfL Qas Qdv QzU QQ Qab QcSl Qb9T QN Qae Qcp.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QkD Qb5 Qup.
Import QbXh Qb2 Qb9U Qap QjO QZ QcXJ QcWr QJ ProtectedGlobal QU Qag Qev.
Import QYW QaR QMm.
Lemma YikQ(s sn en z h last t:T)child err empty bs pl rows n bo arr tx log buf dir msg fence first floor(owns:word 64->N->Prop):mapped s ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yav s ->YbW bs tx log bo arr floor ->Ybi s child msg ->YiY1 bs pl rows n bo arr tx log buf dir msg fence first s ->Y7 s bs tx msg fence first owns ->YfH dir(w2n arr+128) (w2n tx)owns s ->Yj sn=Yj s ->evaluate(YcH,sn)=(None,t) ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf27,h)=(None,last) ->Yj t=Yj last ->Yl t child 160<>panSem.Word(n2w 0) /\ YfH dir(w2n arr+128) (w2n tx)owns t/\Ybi t child msg.
Proof.
intros M Fr Act Empty Links Bounds Child Start Rt Read Eq Whole Pre Run Caught Err Handler End.
destruct(Ygkr s en z h child err M Act Pre Run Caught)as(NZ&Fee).
destruct(YiK1 s h child bs tx msg fence first owns Fr Fee Rt)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YNv _ _ _ _ Handler)as(u&Restore&Tail).
assert(Op:YlR s h).
{ pose proof Fee as(G&D&B&W0);exact(conj G(conj D(conj B(Ygkq _ _ _ Fr Fee)))). }
destruct(YiY4 bs pl rows n bo arr tx log buf dir msg fence first s h floor M Bounds Start Op)as(_&addr&prior&State&Floor).
destruct(Ygks h u Mh Restore)as(e&w&Fe&W&Fl).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Fe).
pose proof(Ycc h e Fe(Lh Links))as Le.
pose proof(YLw h e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Fe State)as Live.
pose proof(YXP e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Live)as Old.
destruct(YNj e w bs pl rows n bo arr tx log buf addr msg fence first floor Me Le Bounds Old W)as(_&_&Protected&Reserve&Pass).
pose proof(YpL h e u(Ynq h e Fe) (YpL e w u Protected(Ynq w u Fl)))as High.
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Yl4 _ Y1u eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygkp u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
split.
{ rewrite(f_equal(fun st=>Yl st child 160)End:Yl t child 160=Yl last child 160),Flag.
intro Bad;injection Bad as Eq0;exact(NZ Eq0). }
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YNo u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
pose proof(YhE w u bs tx msg fence first owns Fl(Reserve owns(YhE h e bs tx msg fence first owns Fe Rh)))as Ru.
destruct(YiK1 u t child bs tx msg fence first owns Fr Change Ru)as(_&Final&_&Transfer).
split.
2:{ apply Transfer;exact(YoC w u child msg(f_equal memory Fl) (Yf2h e w bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first child Old Protected Pass Fr(YoC h e child msg(f_equal memory Fe) (Chh Child)))). }
assert(Ms:mapped sn)by(change(mapped(Yj sn));now rewrite Eq).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Byte&_).
pose proof Live as(_&_&_&_&_&_& (hp&_&_&_&H&_&Max&_&Tx&Fence&Msg&Fit&_) &_).
refine(YPz dir tx _ owns sn t Ms(Yo8 _ _ _ _ s sn Eq Read)_ Dom Byte _ _ _).
- intros low Ptr.
assert(He:Yn e low).
{ change(Yn(Yj e)low);rewrite Fe;change(Yn h low).
unfold Yn;rewrite Keys;change(Yn(Yj s)low);now rewrite<-Eq. }
unfold Yn in He,H;rewrite H in He;injection He as<-.
destruct(proj2(proj2(proj2 High)) (w2n hp)(ex_intro _ hp(conj(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr")) (f_equal(@globals 64 _) (eq_sym Fe)))H)(conj(N.le_refl _)Max))))as(top&Stop&G&_).
exists top;split;[unfold Yn;rewrite(proj1 Change);exact Stop|exact G].
- refine(Yao(strlit "bal_accounts")Yht _(YcH,sn)(proj1 Ms)_ _ _ Whole);vm_compute;reflexivity.
- refine(Yao(Yag false)Yht _(YcH,sn)(proj1 Ms)_ _ _ Whole);vm_compute;reflexivity.
- intros b len O _ Bound p Cell.
pose proof Rt as(top&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Sizes).
destruct(Sizes b len O)as(L&Size&_).
assert(Below:forall q,Yn e q ->w2n b+len<=w2n q).
{ intros q Q;unfold Yn in H,Q;rewrite H in Q;injection Q as<-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Le Bound)as Group.
exact(eq_trans(Final b len O p Cell)(eq_trans(f_equal(fun a=>memory a p)Fl) (eq_trans(proj2(Pass b len(fun _=>False)L Size Below Group)p Cell) (eq_trans(f_equal(fun a=>memory a p)Fe)(eq_trans(First b len O p Cell)(f_equal(fun a=>memory a p)(eq_sym Eq))))))).
Qed.
End Qcdc.
Module Qcdd.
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
Import Qbsw Qbh4 QbjV Qup Qas QZ QT Qcs Qaa Qap QaG QQ QJ Qab QcX3 Q9o Q5F QMd QFo QN Qa2 QlS Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbjV QbRb QZ QT Qaa Qap QaG QQ Qzh QJ QaU QFo QcG QlS Qby Qcp.
Import Q60 QcX8.
Lemma YikR(en mid last:T)child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):mapped en ->YF en child ->YH child ->Y5t en child ->Yav en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yq0 ->evaluate(Qcs.finish_body,en)=(result,last) ->lower<=clock last ->returned_deposit en en mid child message -> (exists target,Yl en message 32=panSem.Word target/\ w2n child+280<=w2n(message+n2w 32)%w/\YgS en bs tx msg fence first target) ->Yl mid child 160=panSem.Word(n2w 0).
Proof.
intros M A Fr(fp&top&Fp&Sp&Le&Top)Links Owned Room Reg Publish Run Time Ret(target&Read&Above0&Held).
pose proof(proj1 Reg)as R.
pose proof R as(hp&os&fs&ws0&H&Al&Cap&_).
destruct(Yh7v en en mid child message hp Fr M A H Cap Ret)as(c&x&y&rv&len&key&At&Debit&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YW6 en c x child _ _ Fr Fee Heap)as Step.
destruct(YgqJ en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yl x child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yl x message 32=Yl en message 32).
{ intro Above;unfold Yl;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
assert(Tgt:Y0r bs tx msg fence first x).
{ rewrite(Msg Above0),Read in Cell;injection Cell as ->.
destruct(Yi0t en bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Hp Align Fit BG TG Dom Byte Older].
exact(YHm en x bs tx msg fence first _ _ wide Tables Ptr Hp Align Fit BG TG Dom Byte Older). }
assert(Rx:YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YhJ en x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(YaP _ _ _ _ At)as Clock;rewrite Run,Body in Clock;cbn[snd]in Clock.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Low:scratchStart<=w2n(child+n2w 160)%w).
{ destruct Fr as(L&Roof&_);rewrite Yq by lia;lia. }
assert(Order:Y5t x(child+n2w 160)%w).
{ exists fp,top;split;[rewrite(proj2 Safe)by(cbn;tauto);exact Fp|].
split;[rewrite(proj2 Safe)by(cbn;tauto);exact Sp|].
destruct Fr as(L&Roof&_);rewrite Yq by lia;lia. }
pose proof(Publish x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia) (conj Rx(YtH en x bs tx msg fence first owns _ _ R Step Links))_ Low Order)as(_&Keep).
unfold Yl;rewrite(f_equal fst MG:memory mid=memory y),Keep;exact Zero.
Qed.
End Qcdd.
Module Qcde.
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
Import Qbsw Qbh4 Qup Qas QZ QT QU Qdv QjO Qcs Qap QaG QJ Qab QcX3 Q9o Q5F QcKc QN Qa2 Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbRb QZ QT QU Qap QaG QJ QcG Qby Qcp.
Import Q60 QcX8.
Import Qcdb Qcdc Qcdd QcWr QkD SiteTracker Q8L Qb2 Qtd.
Lemma YikS(en sn mid last:T)child rec parent prev result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):YGz en child rec parent prev ->Yi10 en bs tx msg fence first ->Y5t en child ->YbW bs tx log bo arr floor ->Yav en ->Ybi en child msg ->YiY1 bs pl rows n bo arr tx log buf dir msg fence first en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->YfH dir(w2n arr+128) (w2n tx)owns en ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yq0 ->evaluate(Qcs.finish_body,en)=(result,last) ->lower<=clock last ->lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Yl sn child 160=panSem.Word(n2w 0) ->Ya sn(strlit "child")child ->evaluate(YcH,sn)=(None,mid) ->Yl mid child 160<>panSem.Word(n2w 0) ->YfH dir(w2n arr+128) (w2n tx)owns mid/\Ybi mid child msg.
Proof.
intros Facts(ev&slot&p&Ev&Slot&_&_&_&kind&pm&Tag&Field&Target)Order Bounds Links Child Seed Owned Room Reg Read Publish Body Cut Lex Eq K Zero Ch Run Fail.
destruct Facts as(_&_&_&empty&_&_&_&_&_&M&A&Cur&_&_&Fr&_&_&_&_&_&_&_&_&_&_&Empty&_).
unfold YF in Ev;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Slot;injection Slot as<-.
destruct(YikP en sn rec kind pm Cur Tag Field Lex)as(Kind&Msg).
unfold Ya in Kind;rewrite K in Kind;injection Kind as<-.
destruct(Ygl0 _ _ _ _ _ _(Y8 _ _ _ _ Lex) (proj1 M)K Ch Msg Zero Run)as(d&done&Site&C&N&Same& [(rv&Exec&End)|(err&h&final&Exec&_&Err&H&Handler&End)]).
- exfalso;apply Fail.
assert(Z:Yl en child 160=panSem.Word(n2w 0))by(exact(eq_trans(f_equal(fun a=>Yl a child 160)(eq_sym Eq))Zero)).
refine(YikR en mid last child pm result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns M A Fr Order Links Owned Room Reg Publish Body Cut _(Target eq_refl Z)).
split;[exact Z|exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Exec End))))) ].
- exact(proj2(YikQ en sn d done h final mid child err empty bs pl rows n bo arr tx log buf dir msg fence first floor owns M Fr A Empty Links Bounds Child Seed(proj1 Reg)Read Eq Run(eq_trans Same Eq)Exec H Err Handler End)).
Qed.
End Qcde.
Module Qcdf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QcD Qbu Qbc QJ Qab QN Qau Qae.
Import Qhe QI8 Qd3 QfJ Qmj.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Import ListNotations.
Import QEU Qe5 Qey.
  Definition YikT {F}(s:state 64 F) (bs a:word 64):=w2n a+8<=w2n bs \/exists world item b len,Yay s world item/\YoH world item b len/\YD b len a.
Lemma YikU {F}(s:state 64 F)bs tx msg fence first frames parent previous ws item hp:Yn s hp ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->Yay s ws item ->Ycm s ws bs ->YuW bs tx msg item ->Ycx s bs tx msg fence first frames ->List.In(parent,previous)frames ->Ykl s bs tx msg fence first parent ->Y3R msg s frames -> (forall a,YikT s bs a ->w2n a+8<=w2n hp) /\ (forall base size,YcF s parent base size ->forall a,YikT s bs a ->w2n a+8<=w2n base \/w2n base+size<=w2n a).
Proof.
intros Hp Bs End Live Placed Loc(owns&Reg&Held)In Log Gap.
pose proof(proj2(Yk9 s ws bs item Live Placed))as Floor.
split.
- intros a[Early|(w&q&b&len&L&R&W)];[lia|].
destruct L as(h&H&_&_&Ws&C).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj2(proj2(Yl7 s hp w q Ws C b len R)))as Fit.
unfold YD in W;lia.
- intros base size Alloc a A.
assert(Above:w2n msg+176<=w2n base).
{ destruct Alloc as[Seg|(l&cap&Slot&D&K&Sm&Low&_)].
- exact(proj2(Held parent previous In base size Seg)).
- exact(proj1(Log l base cap Slot D K Sm Low)). }
destruct A as[Early|(w&q&b&len&L&R&W)];[lia|].
destruct(live_cache_unique s ws item w q Live L)as[-> ->].
unfold YD in W;destruct R as[(-> & ->)|Seg];[lia|].
destruct(proj2(proj2(Loc b len Seg)))as[High|Before];[|lia].
specialize(Gap ws item Live parent previous In base size Alloc b len Seg High).
unfold YU in Gap;lia.
Qed.
End Qcdf.
Module Qcdg.
Import QeU QcWu QeR QazI.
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
Import SourceSemantics Parameters.
Import asm.
Import QI8 QbOs QbOt QT QU QcK Qmt Qap QaG QrX QUO QQ Qka QCn Q8g QJ Qne QcG Qey QN SiteTracker QbAg Q74 QPS Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qct QcQr.
Import extra.
Import SourceSemantics.
Import QaD Qas QbQ QhV QaT Qcdf QfJ QsP QRk.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Lemma YikV(u z:state 64 F)child parent ls rv hp old fresh warm:let en:=set_locals ls(dec_clock u)in mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Ya en(strlit "child")child ->YF u parent ->empty_word u ->Yff u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YiYI bs tx msg fence first u parent -> (forall previous,Y3R msg u[(parent,previous)]) ->Yow en bs pl rows n bo arr tx log buf msg fence first ->YIA en bs tx msg fence first hp old fresh warm owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached Ydt u(Yh guestFn_incorporate_child_on_success)en ->evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->forall watch,YfzO bs tx msg((old++fresh)++warm)parent fence watch \/YikT en bs watch ->memory z watch=memory en watch.
Proof.
intros en M Fr Gap Ch Ch' Ev Empty Handles(previous&rest&Pl&Cur&Pk&C&Logs)Clear(world&item&Loc&Placed&Live&_)Rows Cover Visit Run.
assert(Stack:Ya9 u parent previous)by exact(conj Ev(conj Cur(conj Empty Pl))).
assert(I:YeN u parent previous bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Stack Handles).
assert(L:YZ9 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ split;[|exact Handles].
pose proof Rows as(Ptr&Al&Max&_).
refine(Ysg en u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm _ Ptr Al(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)).
destruct Rows as(H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
unfold Yhe;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros r I0;destruct(proj1 Gr r I0)as(Ready&Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg). }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
destruct(YfzT u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first parent previous Fr Pk FM ltac:(change(w2n hp<=scratchStart)in Limit;lia)Logs)as(Own&Floor).
pose proof Layout as(_&_&_&BsEnd&_).
assert(Single:Ycx u bs tx msg fence first[(parent,previous)]).
{ destruct C as(other&Tabs&Frames);exists other;split;[exact Tabs|].
intros p r[Eq|[]];apply(Frames p r);left;exact Eq. }
destruct(YikU u bs tx msg fence first[(parent,previous)]parent previous world item hp Ptr ltac:(lia)ltac:(lia)Live Placed Loc Single(or_introl eq_refl)Logs(Clear previous))as(Fit&ApartPacket).
set(R:=fun a=>YfzO bs tx msg((old++fresh)++warm)parent fence a \/YikT en bs a).
assert(Sites:YjJ u parent R/\Yws u R).
{ refine(YfzR u child parent previous bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first((parent,previous)::rest)C(or_introl eq_refl)Pk M Fr Gap Ch I Own Floor hp old fresh warm L(YikT en bs)R(fun a A=>A)Fit _ _).
- intros l d cap Slot D K Sm H;apply ApartPacket;right;exists l,cap;auto 8.
- intros b len Seg;apply ApartPacket;now left. }
destruct Sites as(Log&Union).
assert(Entry:YjJ en parent R).
{ destruct Log as(l&data&count&cap&Slot&Vec&Rest).
exists l,data,count,cap;exact(conj Slot(conj Vec Rest)). }
pose proof(Yf76 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[[B|B]|A];[|left;lia|left;exact(Fit a A)].
exact(Yf7E u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm parent Layout Fr a B). }
assert(Away:forall a,R a ->YC9 parent a/\a<>(parent+n2w 96)%w).
{ intros a[[[Read| ->]|Early]|A].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all:try pose proof(Fit a A).
all:change(w2n hp<=scratchStart)in Limit;split;[intros i J;apply Yrv;[exact Fr|cbn in J;intuition lia|lia]|apply Yrv;[exact Fr|lia|lia]]. }
exact(Yf7Z u en z parent child hp rv R M Visit Fr Gap(proj1(proj1 I)) (proj1(proj1 I))Ch' Ptr Limit Band(or_introl(or_introl(or_intror eq_refl)))Away Entry Union Run).
Qed.
End Body.
End Qcdg.
Module Qcdh.
Import Qbm QaJ Qa0 Qbi Qau Qat QaT Qae QxM Q2G QcF QbE QcC Qa9 QcHe.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaD Qas QZ QT QcK Qil Qaa Qap QiK QJ Qab Qcb4 Qcb5 Q7P QcG QkY QcHe QcHf QN Qau Qae Qby.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.
Import Qx9 Qcb8 QbM2 QaD QaR Qab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QcHe QJm.
Import QeR QWs QcDi Qae.
Definition YikW(s t:S)bs tx msg(owns:word 64->N->Prop):= (forall h old fresh warm,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s h owns((old++fresh)++warm) ->forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
Lemma YikX(s t:S)bs tx msg fence first owns h top:Y7 s bs tx msg fence first owns ->Yn s h ->Yn t top ->w2n h<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->YikW s t bs tx msg owns ->commit_rows s tx fence ->commit_rows t tx fence.
Proof.
intros R Ptr Top Span D B Ts Keep Read(Storage&bound&Hb&Seed).
destruct(YBr s bs tx msg fence first h owns R Ptr)as(os&fs&ws&Bl&Tx&Warm&Gr&_).
pose proof(Read h os fs ws Ptr Bl Tx Warm Gr)as Rows.
pose proof R as(h0&_&_&_&H&_&_&Bt&Tf&_).
unfold Yn in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as<-;injection Hb as<-.
split.
{ refine(YFx s t tx fence Storage D Ts _);intros;apply Keep;lia. }
exists top;split;[exact Top|refine(Yhpb t tx h top _ Span)].
apply(YYF s t tx h Seed D B).
- unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt h);pose proof(w2n_lt fence);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In Yxp tx_rows)by(unfold Yxp,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Yba s h h q r Rq(YaQ s h r Ready)).
change(Yl s tx 16=Word(Yo q))in Field;congruence. }
subst q;apply Rows;right;right;right;exists r,b,len;exact(conj Iq(conj Seg(conj Lo Hi))).
Qed.
Theorem YikY(s t:S)bs tx msg fence first addresses h top frame(reg:word 64->N->Prop):Y7 s bs tx msg fence first reg ->Yn s h ->Yn t top ->w2n h<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->YikW s t bs tx msg reg ->Yl t frame 112=Yl s frame 112 ->transfer_fields s msg tx fence frame addresses ->transfer_fields t msg tx fence frame addresses.
Proof.
intros R H T Span D B Ts Low Read Link(C&Slot&Src&Dst).
split;[exact(YikX s t bs tx msg fence first reg h top R H T Span D B Ts Low Read C)|].
split;[now rewrite Link|].
destruct(YBr s bs tx msg fence first h reg R H)as(os&fs&ws&Bl&Tx&Warm&Gr&_).
pose proof(Read h os fs ws H Bl Tx Warm Gr)as Rows.
pose proof R as(h0&_&_&_&_&_&_&_&_&_&Bound&_).
assert(Word:forall i,i<=168 ->Yl t msg i=Yl s msg i).
{ intros i Hi;unfold Yl;apply Rows;right;right;left;unfold YD.
rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
rewrite(Word 16 ltac:(lia)),(Word 32 ltac:(lia));auto.
Qed.
End Qcdh.
Module Qcdi.
Import Qe5 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN Qab QJ Qae Qad.
Open Scope N_scope.
Import Qa9 QaT.
Import QcG QbOs QcZw Qas Qwr.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat QcD QsP QAm QnY Qhe.
Import Parameters.
Import Qcdh QcDi QbZ Qcdf.
Lemma success_cache_kept(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet:Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,YikT s bs a ->memory t a=memory s a) ->Ycb s t bs tx msg fence first ->Yow s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Keep Frame(world&item&Gaps&Place&Live&Journal&Group) (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h&Ptr&_&_&Low&Old).
pose proof(Ydo s hp h H Ptr)as ->.
assert(New:Yay t world item).
{ exists top;refine(conj Top(conj Al(conj(proj2 Grow)(conj Low(Yjd s t hp top world item Old(proj1 Grow)W Dom Byte _))))).
intros b len a Reg C;apply Keep;right;exists world,item,b,len;auto. }
assert(P:Ycm t world bs).
{ destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
destruct Old as(_& (_&Slot) &Size&Room&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
intros;apply Keep;left;lia. }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qcdi.
Module Qcdj.
Import QeU QcWu QeR QazI.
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
Import SourceSemantics Parameters.
Import asm.
Import Qbt QbOs QT QU QcK Qmt Qap QaG QbRp QaV QdF Qaq QJ Qne QcG QN SiteTracker Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcQr.
Import extra.
Import SourceSemantics.
Import QaD QfL QbZ Qas QbQ QhV QTe QkM Qaz QaT Qcdg Qcdi QfJ QsP QAm Qhr Qb5.
Import QbBN QbBP QcG QaJ Qat QG QN QJ Qac Qaq SiteTracker QU QcK Qap QaQ QT.
Open Scope N_scope.
Import QbAX Qbq QaG Qmt Qag QRk QbBQ.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++Yf71).
Local Example YfCR:arena_check Yf72 success=true/\ forallb(fun key=>forallb(Qag.entry_ok key merge_allow)(functions guestAst) &&Qag.keeps_key key merge_allow success)YfCB=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QcWu QcXM QkD QcWv Qtd QhD QbP QeU QazI QkM.
Section Body.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Lemma ordinary_success(start en x z:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt r:YGz en child rec parent prev -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n(YE bs)+59<=w2n tx ->lreach(Yh guestFn_finish_child)en site x ->YJ site(strlit "incorporate_child_on_success")args ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->YbK call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav call ->YfH dir(w2n arr+128) (w2n tx)owns call ->forall ev,YF x ev -> (YH ev ->YiYI bs tx msg fence first x ev) -> (forall previous,Y3R msg x[(ev,previous)]) ->Yow call bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start call bs arr tx msg fence first packet ->YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yow z bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Facts Cover KeyGap Lex Here Enter call Body End R Reads ev Active Packet Clear Cold Exit.
destruct Facts as(_&_&_&ew&_&_&_&_&_&M&Ev&Cur&_&Slot&_&Placed&Low&High&_&_&_&_&_&_&_&Emp&_).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Lex))as Mx.
assert(Empty:empty_word x)by exact(Yse _ _ _ _ _(Y8 _ _ _ _ Lex)(ex_intro _ ew Emp)).
assert(Args:Ya x(strlit "child")child/\YF x parent/\site=Ydt).
{ destruct(Yg7t en x site args Lex Here)as[Arm|(ds&P&_&Switch&_& -> &Eq)].
- destruct(Yg7u en x site args Lex Here Arm)as(sn&mid&ds&v&_&_&_&_&P&_&Switch&_& -> &Eq).
split;[|exact(conj(Switch rec parent Cur Slot)Eq)].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YW2 en ds P);exact Ev.
- split;[unfold Ya;rewrite(YW2 en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot)Eq)]. }
destruct Args as(Ch&Actual& ->).
unfold YF in Actual,Active;rewrite Actual in Active;injection Active as<-.
destruct Here as(_& <-).
destruct(YcD x z(strlit "incorporate_child_on_success")_ body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=success)by(rewrite(YF6 _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
assert(Name:Ya call(strlit "child")child).
{ pose proof Enter as(vs&A&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm&_).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:Yff x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:Yak x bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya0 call x bs tx msg fence first eq_refl _(Yen call bs tx msg fence first owns _ Cover(proj1(proj1 R)))). }
split.
- exact(Yu6 x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Ycc call x eq_refl(proj2 R))KeyGap).
- split.
+exact(Yi2Q x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi2Q x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&L).
change(YIA call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Lim&_).
assert(Gap:w2n child+280<=w2n parent)by lia.
assert(Visit:reached Ydt x success call)by exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(Yf73 success call z hp _(proj1 YfCR)Mx H Al Lim Body Logic.I)as(top&Stop&Align&Grow).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(YikV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm Mx Placed Gap Ch Name Actual Empty Handles(Packet Placed)Clear Cold L Cover Visit Body)as Keep.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intros key Inc;pose proof(proj1(forallb_forall _ _)(proj2 YfCR)key Inc)as OK.
apply andb_true_iff in OK as(Closed&Check);exact(Qag.Yao key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body). }
split.
- exact(proj1(YiZe call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent Mx L(proj1 R) (proj2 R)Reads Stop Align Grow Keys Dom Byte(fun a A=>Keep a(or_introl A)))).
- refine(success_cache_kept start call z hp top bs pl rows n bo arr tx log buf msg fence first packet H Stop Align Grow Dom Byte(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))_(fun a A=>Keep a(or_intror A))_ Cold Exit).
+exact(Yao _ _(proj1 ws_pointer_after_init) (success,call) (proj1 Mx)eq_refl _ _ Body).
+refine(Y3x call z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp top old fresh warm _ Stop Align Grow(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte _).
*destruct L as(Ptr&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
unfold Yhe;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros q I0;destruct(proj1 Gr q I0)as(Ready&Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg).
*intros a A;apply Keep;left;left;left;left;exact A.
Qed.
End Body.
End Qcdj.
Module Qcdk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QP2 SiteTracker QF4 Qe0 QFr QeS QtL QAJ QZ Que Qap Qaq QN QT QJ QU.
Import QUo QhD Qab.
Import QSN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YikZ {F}(e u:state 64 F)q args child:FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "incorporate_child_on_success")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->Yl u child 160=panSem.Word(n2w 0).
Proof.
intros Active R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yfsi e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
lazymatch type of P with lreach _ _ _ ?d=>assert(Kid:FLOOKUP(locals d)(strlit "child")=Some(ValWord child))by(rewrite(YW2 e d P);exact Active)end.
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Ygi _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Ygi _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
lazymatch type of ATest with eval ?y _=_=>assert(K:Ya y(strlit "child")child)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|exact Kid]);change(eval y(Cmp asm.NotEqual(YlN 160)(panLang.Const(n2w 0)))=Some(ValWord aw))in ATest;cbn[eval]in ATest;destruct(eval y(YlN 160))as[[[err]| | ]|]eqn:E;try discriminate ATest;pose proof(YlY _ _ _ _(QU.Ybj y _ _(n2w 160)K)E)as W end.
injection ATest as<-;cbn[word_cmp]in Failed.
destruct(bool_decide(err=n2w 0))eqn:Z.
+apply bool_decide_spec in Z;subst err;exact W.
+vm_compute in Failed;discriminate.
Qed.
End Qcdk.
Module Qcdl.
Import Qaq.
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
Import Qas QQ Qab QN Qae Qcp.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QkD QcXJ Qac SiteTracker Qcs QjO QbRp Qbk QNU.
Import QcXK QdB QZ QcU Qcdk.
Section Switch.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered:= (YfH dir lo(w2n tx)owns).
Lemma Yika(s t:state 64 F):mapped s ->mapped t ->be t=be s ->memory t=memory s -> (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Yav s ->Yav t.
Proof.
intros M X Byte Mem Keys Links bs0 tx0 B T.
pose proof(eq_trans(proj2 X)(eq_sym(proj2 M)))as Dom.
rewrite Keys in B,T by discriminate.
destruct(Links bs0 tx0 B T)as(Fl&Fields&hp&r&H& (D&Cell) &R&W).
split;[apply(Yic s t tx0 Fl);intros;unfold Yl;now rewrite Mem|split].
- intros spec I;destruct(Fields spec I)as(h&q&P&G&Ready).
exists h,q;split;[unfold Yn;rewrite Keys by discriminate;exact P|].
split;[unfold Yl;now rewrite Mem|exact(Yh6 s t h q Mem Dom Byte Ready)].
- exists hp,r;split;[unfold Yn;rewrite Keys by discriminate;exact H|].
split;[split;[now rewrite Dom|unfold Yl;now rewrite Mem]|exact(conj(Yh6 s t hp r Mem Dom Byte R)W)].
Qed.
Lemma Yikb(en x:state 64 F)site args:mapped en ->covered en ->Yav en ->lreach Qcs.finish_body en site x ->YJ site(strlit "incorporate_child_on_success")args -> (forall sn mid,lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->memory x=memory mid -> (forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yl mid kid 160=panSem.Word(n2w 0)) ->Yav mid/\covered mid) ->Yav x/\covered x.
Proof.
intros M C Links At Here Pre.
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbk.reached_byte_order _ _ _ _ Path)as Byte.
destruct(Yg7t en x site args At Here)as[Arm|(ds&_&Mem&_&Keys& -> &_)].
- assert(Clean:forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yl x kid 160=panSem.Word(n2w 0)).
{ intros kid A;exact(YikZ en x site args kid A At Here Arm). }
destruct(Yg7u en x site args At Here Arm)as(sn&mid&ds&v&Lex&E&Ch&Run&_&Mem&_&Keys& -> &_).
unfold Yl in Clean;cbn[set_var set_locals memory globals]in Clean;rewrite Mem in Clean.
destruct(Pre sn mid Lex E Ch Run Mem Clean)as(L&Cov).
assert(S:mapped sn)by(change(mapped(Yj sn));now rewrite E).
pose proof(YI _ _ _ _ Run S)as Y.
assert(B:be(set_var(strlit "empty")v ds)=be mid).
{ rewrite Byte,(QNU.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym E)). }
exact(conj(Yika mid(set_var(strlit "empty")v ds)Y X B Mem Keys L)(YiZZ dir tx lo owns mid(set_var(strlit "empty")v ds)Y X B Mem Keys Cov)).
- exact(conj(Yika en ds M X Byte Mem Keys Links)(YiZZ dir tx lo owns en ds M X Byte Mem Keys C)).
Qed.
End Switch.
End Qcdl.
Module Qcdm.
Import Qaq.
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
Import Qas QQ Qab QfJ QN Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qac SiteTracker Qcs QjO QbRp Qbk QNU.
Import QZ QcD Qmi Qmj.
Import ListNotations.
Lemma switch_gap {F}(s t:state 64 F)msg frames:mapped s ->mapped t ->be t=be s ->memory t=memory s -> (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Y3R msg s frames ->Y3R msg t frames.
Proof.
intros M X Byte Mem Keys Gap w item Live p q In b len Alloc.
assert(Old:Yay s w item).
{ destruct Live as(h&H&A&Cap&Low&Ready).
exists h;split;[unfold Yn;rewrite<-Keys by discriminate;exact H|].
refine(conj A(conj Cap(conj Low(Yjd t s h h w item Ready(N.le_refl _)_(eq_trans(proj2 M)(eq_sym(proj2 X))) (eq_sym Byte)_)))).
- symmetry;apply Keys;discriminate.
- intros;now rewrite Mem. }
refine(Gap w item Old p q In b len _).
unfold YcF,YeY,Yl in*;now rewrite Mem in Alloc.
Qed.
Import Qcdk.
Lemma Yikc {F}(en x:state 64 F)site args rec parent msg:mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yl en rec 0=panSem.Word parent ->(forall prev,Y3R msg en[(parent,prev)]) ->lreach Qcs.finish_body en site x ->YJ site(strlit "incorporate_child_on_success")args -> (forall sn mid,lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->memory x=memory mid -> (forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yl mid kid 160=panSem.Word(n2w 0)) ->forall prev,Y3R msg mid[(parent,prev)]) ->forall e,FLOOKUP(globals x)(strlit "ev")=Some(ValWord e) ->forall prev,Y3R msg x[(e,prev)].
Proof.
intros M Cur Slot Old At Here Pre e Active prev.
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbk.reached_byte_order _ _ _ _ Path)as Byte.
destruct(Yg7t en x site args At Here)as[Arm|(ds&_&Mem&Switch&Keys& -> &_)].
- assert(Clean:forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yl x kid 160=panSem.Word(n2w 0)).
{ intros kid A;exact(YikZ en x site args kid A At Here Arm). }
destruct(Yg7u en x site args At Here Arm)as(sn&mid&ds&v&Lex&E&Ch&Run&_&Mem&Switch&Keys& -> &_).
change(FLOOKUP(globals ds)(strlit "ev")=Some(ValWord e))in Active.
rewrite(Switch rec parent Cur Slot)in Active;injection Active as<-.
unfold Yl in Clean;cbn[set_var set_locals memory globals]in Clean;rewrite Mem in Clean.
assert(S:mapped sn)by(change(mapped(Yj sn));now rewrite E).
refine(switch_gap mid _ msg _(YI _ _ _ _ Run S)X _ Mem Keys(Pre sn mid Lex E Ch Run Mem Clean prev)).
rewrite Byte,(QNU.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym E)).
- rewrite(Switch rec parent Cur Slot)in Active;injection Active as<-.
exact(switch_gap en ds msg _ M X Byte Mem Keys(Old prev)).
Qed.
End Qcdm.
Module Qcdn.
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
Import Qbsw Qbh4 Qup Qas QZ QT QU Qdv QjO Qcs Qap QaG QJ Qab QcX3 Q9o Q5F QcKc QN Qa2 QlS Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbRb QZ QT QU Qap QaG QJ QcG QaR QlS Qby Qcp.
Import Q60 QcX8.
Import Qcdb Qcdc Qcdd QcWr QkD SiteTracker Q8L Qb2 Qtd.
Import QcdS Qbh4.
Lemma Yikd(en sn mid:T)child rec parent prev bs pl rows n bo arr tx log buf dir floor msg fence first(owns:word 64->N->Prop):YGz en child rec parent prev ->Yi10 en bs tx msg fence first ->YbW bs tx log bo arr floor ->Yav en ->Ybi en child msg ->YiY1 bs pl rows n bo arr tx log buf dir msg fence first en ->Y7 en bs tx msg fence first owns -> (forall b len,owns b len ->88<=w2n b/\24<=len) ->YfH dir(w2n arr+128) (w2n tx)owns en ->lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->evaluate(YcH,sn)=(None,mid) ->Yl mid child 160=panSem.Word(n2w 0) ->exists message,returned_deposit en en mid child message/\ (exists target,Yl en message 32=panSem.Word target/\ w2n child+280<=w2n(message+n2w 32)%w/\YgS en bs tx msg fence first target).
Proof.
intros Facts(ev&slot&p&Ev&Slot&_&_&_&kind&pm&Tag&Field&Target)Bounds Links Child Seed Tables Sizes Read Lex Eq K Ch Run Clean.
destruct Facts as(_&_&_&empty&_&_&_&_&_&M&A&Cur&_&_&Fr&_&_&_&_&_&_&_&_&_&_&Empty&_).
unfold YF in Ev;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Slot;injection Slot as<-.
destruct(YikP en sn rec kind pm Cur Tag Field Lex)as(Kind&Msg).
unfold Ya in Kind;rewrite K in Kind;injection Kind as<-.
destruct(classic(Yl sn child 160=panSem.Word(n2w 0)))as[Zero|Dirty].
2:{ exfalso;exact(proj1(YikM en sn mid child bs pl rows n bo arr tx log buf dir msg fence first floor owns M Bounds Links Child Fr Seed Sizes Read Eq K Ch Dirty Run)Clean). }
destruct(Ygl0 _ _ _ _ _ _(Y8 _ _ _ _ Lex) (proj1 M)K Ch Msg Zero Run)as(d&done&Site&C&N&Same& [(rv&Exec&End)|(err&h&final&Exec&_&Err&H&Handler&End)]).
- assert(Z:Yl en child 160=panSem.Word(n2w 0))by(exact(eq_trans(f_equal(fun a=>Yl a child 160)(eq_sym Eq))Zero)).
exists pm;split;[|exact(Target eq_refl Z)].
split;[exact Z|exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Exec End))))) ].
- exfalso;exact(proj1(YikQ en sn d done h final mid child err empty bs pl rows n bo arr tx log buf dir msg fence first floor owns M Fr A Empty Links Bounds Child Seed Tables Read Eq Run(eq_trans Same Eq)Exec H Err Handler End)Clean).
Qed.
End Qcdn.
Module Qcdo.
Import QcXB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD QfL Qas QT QU Qdv Qb3 Qmv QQ Qac QbMK Qek QJ QaU QcXA QFo Q3K QcHN QcG QkS QY QN Qau Qby Qa0 Qcp.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi guestAst.
Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(YbK s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes/\Yav s).
Lemma Yike:mapped entry -> (forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->YbW bs tx log bo arr floor ->YbC entry log ->YY1 root ->w2n msg+176<=w2n packet ->forall b l,owns b l ->w2n watch+8<=w2n bs ->YD b l watch ->YZ7 root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->YiZ4 root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room base len0 Owned0 Low Cell Accounts.
intros call site fin hash ptr len value At(key&Address&OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
set(wide:=Yai owns hash top).
set(reg:=fun st:state 64 F=>YbK st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x/\Yav x) /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Ycg 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(proj2(Yfrb site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj(conj Init Links)eq_refl))).
- intros x y E((R&W) &Prev);split;[|now rewrite(f_equal memory E:memory y=memory x)];split;[exact(YgR x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y E W).
- intros x((((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys((R&W) &Prev);split.
2:{ pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as<-.
rewrite(table_older_words _ _ _ _ Frame);[exact Prev|pose proof(Fits base len0(or_introl Owned0));destruct Cell;lia]. }
split.
+refine(YhJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(YtH x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot((R&Prev) &Word0)Run.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
assert(Q:Ycg 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(Y1X hash top hash 32 Al(YmB _ _) (N.le_refl _)Fit a W). }
pose proof(Yl8 root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YiYv x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y9E tab hash desc v(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y9E;cbn[List.In];tauto)ltac:(unfold Y9E;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
rewrite(Cells base len0 watch(or_introl Owned0)Cell);[exact Word0|destruct Geo as(BL&_);lia].
- intros body x out v Kind Visit K(R&Word0)Run;pose proof(YaP _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide(fun b n O=>or_introl O)body x out v key Kind(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia))as(New&Keep).
exact(conj New(eq_trans Keep Word0)).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Updates.
End Qcdo.
Module Qcdp.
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
Import panLang.
Import QaD Qio QfL QfK Qas QZ QT QUm Qdv Qb3 Qeu Qaa QQ QZ9 Qac QaU Qab QFo Q41 QAq Q47 QcG Q4S QkS QZ2 Qau Qaz QaT Qae Qby Qa0 QFq Qcp QbMe QaR QkM.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem Yikf {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in let key:=YE bs in mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YbC en log ->YbW bs tx log bo arr floor ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->forall watch,w2n watch+8<=w2n bs -> (exists region size,owns region size/\YD region size watch) ->reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yav en ->(reg t/\Yav t) /\memory t watch=memory en watch.
Proof.
intros base reg key Map Base Room(J&Cap)Geo Buf End watch Below(region&size&Held&Piece)Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qio.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yq by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply Yk3;lia).
set(P:=fun s:state 64 F=>reg s/\Yav s/\Yl s tx 32=Yl en tx 32/\memory s watch=memory en watch).
enough(Result:P t)by(destruct Result as(A0&B0&_&C0);exact(conj(conj A0 B0)C0)).
refine(Yhom en t P ret Map Run _ _ _(conj Init(conj Links(conj eq_refl eq_refl)))).
- intros s z E(R&W&Cell&Kept);split;[exact(YgR s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(Ycc s z E W)|split;[|now rewrite(f_equal memory E:memory z=memory s)];change(Yl(Yj z)tx 32=Yl en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte(R&W&Cell&Kept).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YhJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(YtH s z bs tx msg fence first owns h h(proj1 R)Fr W)|unfold Yl;rewrite Mem;auto].
- intros b u v value Kind At Eval(R&W&Cell&Kept).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ym2 en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
pose proof(YpV u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(Yen u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->|[->| ->]].
+destruct(Yhoq en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|split;[exact(YiYu en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
split.
2:{ now rewrite(Cells region size watch Held Piece). }
unfold Yl;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YD;lia].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(YjU u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(Yhop u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R(or_intror(conj eq_refl(conj eq_refl End52)))Low ltac:(lia)OwnKey G D B Cells).
*split.
{ pose proof(proj1 R)as(hp&o&f&w&H&_).
assert(Next:Yn v hp)by(unfold Yn;now rewrite G).
refine(YN7 u v bs tx msg fence first hp hp owns key 64 0(proj1 R)H Next(N.le_refl _)ltac:(right;split;lia) (or_introl OwnKey)_ _ D B(N.le_0_l _) (or_introl eq_refl)_ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
split;[|rewrite Cells;[exact Kept|left;lia]].
unfold Yl;rewrite Cells;[exact Cell|right;lia].
+destruct(YZP en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yl u tx 32=Word tab)by(now rewrite Cell).
assert(Names:YbC u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(YiYt u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field Tab Arg R Eval W)as(Rt&L&Cells).
split;[exact Rt|split;[exact L|]].
split.
2:{ rewrite(Cells region size watch Held Piece);[exact Kept|lia]. }
unfold Yl;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YD;lia|lia].
Qed.
End Qcdp.
Module Qcdq.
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
Import panLang.
Import QaD QfL Qas QT QJX QJs QU Qdv Qb3 QQ Qac Qek QJ QaU QFo Q3K QcG QkS Q1Z QPC Qae Qby Qa0 QFq Qcp Qau Qab QbLy QbMe QaR QkM.
Open Scope N_scope.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem Yikg {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YbC en log ->YbW bs tx log bo arr floor ->forall watch,w2n watch+8<=w2n bs -> (exists region size,owns region size/\YD region size watch) -> (forall u v value,reached commit en clear_storage u ->reg u ->Yav u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v -> (reg v/\Yav v) /\memory v watch=memory u watch) ->reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yav en ->(reg t/\Yav t) /\memory t watch=memory en watch.
Proof.
intros base reg Map Key Q Base Room(J&Cap)Geo watch Below(region&size&Held&Piece)Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>(reg s/\Yav s) /\memory s watch=memory en watch).
refine(Y3J en t P ret Map Run _ _ _(conj(conj Init Links)eq_refl)).
- intros s z E((R&W) &Kept);split;[|now rewrite(f_equal memory E:memory z=memory s)];split;[exact(YgR s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc s z E W).
- intros s z Ms Data Dom Byte((R&W) &Kept).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|now rewrite Mem].
split;[refine(YhJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(YtH s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval((R&W) &Kept).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
pose proof(YpV u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(Yen u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzr en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yzb en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym2 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:YbC u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(YiYv u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Y1l tab key val value(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,Y1l;cbn[List.In];tauto)ltac:(unfold Y1l;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Ku Value R Eval W)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
rewrite(Cells region size watch Held Piece);[exact Kept|destruct Geo as(Above&_);lia].
+destruct(Clear u v value At R W Eval ltac:(lia))as(New&Keep);exact(conj New(eq_trans Keep Kept)).
Qed.
End Qcdq.
Module Qcdr.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb49 QaD Qas QU QcHE Qb4X Qb3 Qan Qah QQ Qac Qai Qek Qaf QJ Qzq Q9K QcG QcHF QY QN Qau QG Qb48 QdZ QhW Qh9 Qby.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Section ReadLinks.
Variable deploy:prog 64.
Theorem Yikh(Choice:YYH deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val(watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Ycg 20 owns key) -> (forall a,watch a ->w2n YG<=w2n a/\Ybe start a) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Bounds Cover Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
set(Q:=fun st:state 64 HostMemory.HostMemory=>forall a,watch a ->memory st a=memory en a).
assert(Updates:Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch deploy).
{ split.
- exact(Yepw deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch Choice Me Included Cover Key).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y4J input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Bounds a W)as(L&Order).
destruct(Y4J input ctxt s0 k _ en child x a D Origin At Order)as(nib2&Key2&Gap2).
rewrite Bound in Key2;injection Key2 as<-.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet(w2n stop-w2n packet)ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
*apply(YkW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YFt x z a v C);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Updates as(Sets&Wit).
enough(Both:Q mid/\YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ forall a,False ->memory mid a=memory en a)by exact(conj(proj1(proj2 Both))(proj1 Both)).
refine(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ H=>False_rect _ H)deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcHF.pre_getter_checked])Q mid val _ _ _ Me Run Time _ Init(fun _ _=>eq_refl)).
- intros s t hp top R Fr Prev a W.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Fr))as E;injection E as<-.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
rewrite(table_older_words _ _ _ _ Fr a ltac:(lia));exact(Prev a W).
- intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R Prev a W.
exact(eq_trans(proj2(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R)a W)(Prev a W)).
- intros body x z v Kind At Ev Cut R Prev a W.
exact(eq_trans(proj2(Wit body x z v Kind At Ev Cut R)a W)(Prev a W)).
- split.
+intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R.
split;[exact(proj1(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R))|contradiction].
+intros body x z v Kind At Ev Cut R.
split;[exact(proj1(Wit body x z v Kind At Ev Cut R))|contradiction].
Qed.
End ReadLinks.
End Qcdr.
Module Qcds.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfL QT QU Qb3 Qmv Qan QQ Qac Q67 QJ QaU Q2c QAq QcG QkS QcHC QkM QcHG QY QJl QG Qae Qcp Qad Qek.
Open Scope N_scope.
Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(YbK s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Yiki:=forall call site fin hp ptr len value,reached root entry(Yh guestFn_set_code)call -> (exists key,Ya call(strlit "addr")key/\Ycg 20 owns key) ->reached(Yh guestFn_set_code)call YiK site ->Yn call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->let top:=Yac hp(n2w 32)in w2n hp+32<=w2n top ->Yn site top ->evaluate(YiK,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg site(Yai owns hp top) ->Yav site ->reg fin(Yai owns hp top) /\Yav fin.
Theorem Yikj start:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->Yiki ->forall call fin ptr len value,reached root entry(Yh guestFn_set_code)call -> (exists key,Ya call(strlit "addr")key/\Ycg 20 owns key) ->Ya call(strlit "code")ptr ->Ya call(strlit "code_len")len ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,call)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg call owns/\Yav call ->reg fin owns/\Yav fin.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut(Init&Links).
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&Fm&Mf&TopFit&_&_&_&_&_&_&_&Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(Yfrf call fin hp len _ _ _ value Mc Ptr Max Len(Y6j start call M Base To)Run)as(site&last&Visit&Hash&Size&Names&H&Room&Keys&Dom&Byte&Mem&Exec&Last).
set(top:=Yac hp(n2w 32))in*.
assert(Group:reg site(Yai owns hp top)).
{ refine(Yhoj call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top(w2n YG)Mc Init Prefix Ptr H(YmB _ _)ltac:(lia)Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:Yav site).
{ refine(YN7 call site bs tx msg fence first hp top owns hp 0(w2n YG) (proj1 Init)Ptr H ltac:(lia)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte Bfloor(or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Low High _;exact(Mem a Low High). }
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))Small Range(proj1 Room)H Exec Cut' Group L)as((Gr&Cat) &Keep).
split.
- refine(YgR last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last(conj _ Cat)).
exact(Yen last bs tx msg fence first _ owns(fun b n R=>or_introl R)Gr).
- exact(Ycc last fin Last Keep).
Qed.
End Hash.
End Qcds.
Module Q5c.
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
Import panLang.
Import QaD QfL Qas QT QJX QJs QU Qdv Qb3 QQ Qac Qek QJ QaU QFo Q3K QcG QkS Q1Z QPC Qae Qby Qa0 QFq Qcp.
Open Scope N_scope.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem Yikk {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YbC en log ->YbW bs tx log bo arr floor -> (forall u v value,reached commit en clear_storage u ->reg u ->Yav u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->reg v/\Yav v) ->reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yav en ->reg t/\Yav t.
Proof.
intros base reg Map Key Q Base Room(J&Cap)Geo Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>reg s/\Yav s).
refine(Y3J en t P ret Map Run _ _ _(conj Init Links)).
- intros s z E(R&W);split;[exact(YgR s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc s z E W).
- intros s z Ms Data Dom Byte(R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(YhJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(YtH s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval(R&W).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzr en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yzb en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ym2 en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:YbC u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(YiYv u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Y1l tab key val value(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,Y1l;cbn[List.In];tauto)ltac:(unfold Y1l;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Ku Value R Eval W)as(Rt&L&Cells).
exact(conj Rt L).
+exact(Clear u v value At R W Eval ltac:(lia)).
Qed.
End Q5c.
Module Qcdt.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb49 QaD Qas QU QcHE Qb4X Qb3 Qan Qah QQ Qac Qai Qek Qaf QJ Qzq Q9K QcG QcHF QY QN Qau QG Qb48 QdZ QhW Qh9 Qby.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Section ReadLinks.
Variable deploy:prog 64.
Theorem Yikl(Choice:YYH deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val(watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Ycg 20 owns key) -> (forall a,watch a ->w2n pl<=w2n a) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Bounds Cover Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
set(Q:=fun st:state 64 HostMemory.HostMemory=>forall a,watch a ->memory st a=memory en a).
assert(Updates:Yepd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch deploy).
{ split.
- exact(Yepw deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch Choice Me Included Cover Key).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y4J input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(Bounds a W)as L.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet(w2n stop-w2n packet)ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
*apply(YkW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YFt x z a v C);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Updates as(Sets&Wit).
enough(Both:Q mid/\YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ forall a,False ->memory mid a=memory en a)by exact(conj(proj1(proj2 Both))(proj1 Both)).
refine(Yeph en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ H=>False_rect _ H)deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcHF.pre_getter_checked])Q mid val _ _ _ Me Run Time _ Init(fun _ _=>eq_refl)).
- intros s t hp top R Fr Prev a W.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Fr))as E;injection E as<-.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
rewrite(table_older_words _ _ _ _ Fr a ltac:(lia));exact(Prev a W).
- intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R Prev a W.
exact(eq_trans(proj2(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R)a W)(Prev a W)).
- intros body x z v Kind At Ev Cut R Prev a W.
exact(eq_trans(proj2(Wit body x z v Kind At Ev Cut R)a W)(Prev a W)).
- split.
+intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R.
split;[exact(proj1(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R))|contradiction].
+intros body x z v Kind At Ev Cut R.
split;[exact(proj1(Wit body x z v Kind At Ev Cut R))|contradiction].
Qed.
End ReadLinks.
End Qcdt.
Module Qcdu.
Import Qcdp Qcdq Qcdr Qzq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas QT Qdv Qb3 Qmv Qan Qah QQ Qac Qai QbMK QJ Q0o Q08 QcHN QcG QkY QY QG QdZ Qaz Qr5.
Open Scope N_scope.
Import alignment.
Import QcXB Qau QN.
Local Opaque evaluate Yi guestAst.
Theorem Yikm input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->YbC entry log ->YY1 root ->Yg0 start root entry ->reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->forall region size watch,owns region size ->YD region size watch ->w2n watch+8<=w2n bs ->w2n YG<=w2n watch ->Ybe start watch ->YZ7 root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room region size watch Held Cell Low Early Order.
intros wide More body x out v key Kind Get Name Query(R&Prev)Run Time.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(Yl8 root entry _ x log(proj1 M)Stable To J)as Names.
refine(Yikg x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v(path_mapped _ _ _ _ M To)Name Query Sub Room Names Geo watch Low(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)Cell)))_ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(Yo3 input ctxt s0 k out0 _ u D Out(reached_trans _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Yl8 root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(Yikf u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv(path_mapped _ _ _ _ M AtU)Sub Room Ju Geo Buf0 KeyEnd watch Low(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)Cell)))Ru ClearRun ClearTime Lu). }
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:Yg0 start(Yh guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(reached_trans _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(YiMe _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query)) (YiMf _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&TF&FM&_).
destruct(Yikh _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v(fun a=>a=watch)D U P Nib Sponge Bl Floor Arr O To Run Time Room Sub(ex_intro _ key(conj Name Query))ltac:(intros q ->;exact(conj Early Order))ltac:(intros q ->;exists region,size;split;[apply More;exact Held|exact Cell])R)as(_&Keep).
exact(Keep watch eq_refl).
Qed.
End Qcdu.
Module Qcdv.
Import Qzq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD QfL Qas QT QU Qdv Qb3 Qmv Qan Qah QQ Qac Qai QbMK Qek QJ QaU Q0o Q08 Qcds QFo Q3K QcHN QcG QkS QcHC QkY QY QG Qa0 QdZ Qcp Q5c Q48 Qaz Qr5.
Open Scope N_scope.
Import alignment.
Import Qaa QZ.
Lemma Yikn {F}(entry call:state 64 F)msg ptr(watch:word 64->Prop) (owns:word 64->N->Prop):watch(msg+n2w 32)%w ->(exists key,Yl entry msg 32=Word key/\Ycg 20 owns key) ->Yhoe entry msg watch call ptr ->exists key,Ya call(strlit "addr")key/\Ycg 20 owns key.
Proof.
intros WatchMsg(key&AtEntry&OwnedKey)Origin;exists key;split;[|exact OwnedKey].
destruct Origin as(finish&install&last&rv&_&_&_&_&_& (m&k0&AtInstall&Address&Field) &Message&FloorMsg&Keep).
unfold Ya in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as<-.
specialize(Field ltac:(rewrite Yq by(pose proof(w2n_lt ptr);lia);lia)).
unfold Yl in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as<-;exact Address.
Qed.
Theorem Yiko input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->YbC entry log ->YY1 root ->Yg0 start root entry ->reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->Yiki root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room.
intros call site fin hash ptr len value At(key&Address&OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(wide:=Yai owns hash top).
set(bytes:=w2n stop-w2n packet).
set(reg:=fun st:state 64 HostMemory.HostMemory=>YbK st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(Good:=fun x=>reg x/\Yav x).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Ycg 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(Yfrb site Good tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj Init Links)).
- intros x y E(R&W);split;[exact(YgR x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y E W).
- intros x(((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys(R&W);split.
+refine(YhJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(YtH x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot(R&Prev)Run.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
assert(Q:Ycg 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(Y1X hash top hash 32 Al(YmB _ _) (N.le_refl _)Fit a W). }
pose proof(Yl8 root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YiYv x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y9E tab hash desc v(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y9E;cbn[List.In];tauto)ltac:(unfold Y9E;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt&L&Cells).
exact(conj Rt L).
- intros body x out v Kind Visit K(R&Prev)Run;pose proof(YaP _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct Kind as[->| ->].
2:{ pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(Yl8 root entry _ x log(proj1 M)Stable To J)as Names.
refine(Yikk x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v(path_mapped _ _ _ _ M To)Name Query(fun b n B=>or_introl(Base b n B))Room Names Geo _ R Run ltac:(lia)Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(Yo3 input ctxt s0 k out0 _ u D Out(reached_trans _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Yl8 root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(Yige u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B))Room Ju Geo Buf0 KeyEnd Ru ClearRun ClearTime Lu). }
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as Get.
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:Yg0 start(Yh guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(reached_trans _ _ _ _ _ _ Sub0 Get)). }
assert(Sub:forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)by(intros b n B;left;exact(Base _ _ B)).
exact(YiMe _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query)) (YiMf _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Qcdv.
Module QWu.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas Q9Y Qdv Qaw Qb3 Qan Qah QQ Qai Qek QJ QMd Qcdv Qcds Qzq QkM QN QG Qaz QdZ.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Theorem YHW input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->YbC en log ->YY1 root ->Yg0 start root en ->reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->YGc en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected root.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Bounds Names Stable Origin Root Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
intros x fin hp len v Path(key&region&Address&Tgt&Size&Cover)Code Len Small Range Exec Cut((Rx&Catalog) &Prev).
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(YrV x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:Ycg 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)by(intros b l H;apply Sub,Protect;exact H).
pose proof(Yiko input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P Nib Sponge Bl Arr Floor Broad KeyEnd Bounds Names Stable Origin Root Room)as Hashed.
destruct(Yikj root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide start M(Qaw.Yaa _ _ _ D)Root ltac:(apply Broad;left;left;left;right;right;right;right;right;auto) (Broad _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Hashed x fin hp len v Path(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev))as((Rt&Ct) &Lt).
exact(conj(conj(Yen fin bs tx msg fence first wide protected Sub Rt)Ct)Lt).
Qed.
End QWu.
Module Qcdw.
Import Qzq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qas QT Qdv Qb3 Qmv Qan Qah QQ Qac Qai QbMK QJ Q0o Q08 QcHN QcG QkY QY QG QdZ Qaz Qr5.
Open Scope N_scope.
Import alignment.
Import QcX5 QcX6 QcXB Qcdt Qau QN.
Local Opaque evaluate Yi guestAst.
Theorem history_update_accounts input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->YbC entry log ->YY1 root ->Yg0 start root entry ->reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->forall region size watch,owns region size ->YD region size watch ->w2n arr+128<=w2n region ->YZ7 root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room region size watch Held Cell Low.
intros wide More body x out v key Kind Get Name Query(R&Prev)Run Time.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(Yl8 root entry _ x log(proj1 M)Stable To J)as Names.
refine(history_commit_word x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v(path_mapped _ _ _ _ M To)Name Query Sub Room Names Geo watch(or_introl(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)(conj Cell Low)))))_ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(Yo3 input ctxt s0 k out0 _ u D Out(reached_trans _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Yl8 root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(history_clear_word u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv(path_mapped _ _ _ _ M AtU)Sub Room Ju Geo Buf0 KeyEnd watch(or_introl(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)(conj Cell Low)))))Ru ClearRun ClearTime Lu). }
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:Yg0 start(Yh guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(reached_trans _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(YiMe _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query)) (YiMf _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&TF&FM&_).
destruct(Yikl _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v(fun a=>a=watch)D U P Nib Sponge Bl Floor Arr O To Run Time Room Sub(ex_intro _ key(conj Name Query))ltac:(intros q ->;destruct Cell;lia)ltac:(intros q ->;exists region,size;split;[apply More;exact Held|exact Cell])R)as(_&Keep).
exact(Keep watch eq_refl).
Qed.
End Qcdw.
Module Qcdx.
Import Qe5 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN Qab QJ Qau.
Open Scope N_scope.
Import Qa9 QaR QaT.
Import QcG QbOs QcZw Qas Qwr.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat QcD QsP QAm QnY Qhe Qcr.
Import Parameters.
Import Qcdh QcDi QbZ.
Import QbV QbR.
  Lemma cache_after_reserved_writes(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet:memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Ycb s t bs tx msg fence first -> (forall more,Y7 s bs tx msg fence first more ->forall b l watch,more b l ->w2n arr+128<=w2n b ->YD b l watch ->memory t watch=memory s watch) -> (forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Ya1 start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->Yow s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->Yow t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Dom Byte W Frame Upper Below(world&item&Gaps&Place&Live&Journal&Group) (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h&Ptr&_&_&Low&Old).
pose proof Old as(Name& (_&Slot) &_&Fit&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Room&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
specialize(Below world Name Work).
assert(P:Ycm t world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Fit).
intros;apply Below;lia. }
assert(New:Yay t world item).
{ destruct(Frame _ Group)as(top&os&fs&ws&H&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Bound:w2n(array_order(table_arrays_at item))+(Yde(table_arrays_at item)+1)*8<=w2n top).
{ refine(proj2(proj2(Bounds(array_order(table_arrays_at item)) ((Yde(table_arrays_at item)+1)*8)_))).
right;right;right;right;right;auto. }
assert(R:YbY s top world item).
{ destruct Old as(Nm&Slot0&Size&Older&Base&Width&Wide&Half&Ak&An&Ao&_&Shape).
exact(conj Nm(conj Slot0(conj Size(conj Older(conj Base(conj Width(conj Wide(conj Half(conj Ak(conj An(conj Ao(conj Bound Shape)))))))))))). }
exists top;refine(conj H(conj Al(conj Max(conj Low(Yjd s t top top world item R(N.le_refl _)W Dom Byte _))))).
intros b len a Reg C.
destruct Reg as[(-> & ->)|Seg].
- apply Below;unfold YD in C;lia.
- destruct(Gap b len Seg)as[Early|Late].
+pose proof(Ydw s h item b len Ready Seg).
apply Below;unfold YD in C;lia.
+exact(Upper _ Group b len a(or_intror(or_intror Seg))Late C). }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qcdx.
Module Qcdy.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas Q9Y Qdv Qaw Qb3 Qan Qah QQ Qai QJ QMd Qzq QN QG Qaz QdZ QWu Qcdw QcXB QcXA QcG QaR Qau QU QbZ QkM QT Qcp Qad Qac.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Theorem history_publication_heap input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->YbC en log ->YY1 root ->Yg0 start root en ->reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->forall x y hp len rv,reached root en(Yh guestFn_set_code)x ->Y0r bs tx msg fence first x ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) ->Yav x ->Ycb x y bs tx msg fence first/\ forall more,Y7 x bs tx msg fence first more ->forall b l watch,more b l ->w2n arr+128<=w2n b ->YD b l watch ->memory y watch=memory x watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Stable Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut(Rx&Catalog)Prev.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;intros more Tgt;set(wide:=fun b size=>protected b size \/more b size);pose proof(YrV x bs tx msg fence first protected more Rx Tgt)as Tables;assert(Sub:forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->wide b size)by(intros b size O;left;exact(Protect b size O)).
- pose proof(YHW input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P Nib Sponge Bl Arr Floor Sub KeyEnd Geo Names Stable Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev))as((Post&_) &_).
exact(Yen y bs tx msg fence first wide more(fun _ _ O=>or_intror O)Post).
- intros b l watch O Low Cell.
refine(history_set_code_word start en lower root bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch M(Qaw.Yaa _ _ _ D)Root ltac:(lia)ltac:(lia)ltac:(lia)ltac:(destruct Cell;lia) (ex_intro _ b(ex_intro _ l(conj(or_intror O)Cell)))Sub _ x y hp len rv At Target Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev)).
intros expanded Next.
refine(history_code_updates root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded watch Me(fun q size H=>Next q size(Sub q size H))Geo Names Stable Room b l(Next _ _(or_intror O))Low Cell _).
exact(history_update_accounts input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded D U P Nib Sponge Bl Arr Floor(fun q size H=>Next q size(Sub q size H))KeyEnd Geo Names Stable Origin Root Room b l watch(Next _ _(or_intror O))Cell Low).
Qed.
End Qcdy.
Module Qcdz.
Import Qcdo Qcdu Qcb1 Qhr.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas Q9Y Qdv Qaw Qb3 Qan Qah QQ Qai Qek QJ Qzq QN QG Qaz QdZ QWu QcXB QcXA QcG Qau QT Qcp Qac.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import QcdV Qx9 Qhr QbR Qag QY Qab.
Import finite_map.
Import HostMemory.
Import Q60 Qcs QbR Qcp.
Definition Yikp(start:state 64 HostMemory.HostMemory) (bs:word 64) (x y:state 64 HostMemory.HostMemory):=Yav y/\ FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") /\ (forall world,Ya1 start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a).
Theorem Yikq input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->YbC en log ->Yg0 start Qcs.finish_body en ->reached QG.entry_call start Qcs.finish_body en ->w2n msg+176<=w2n packet ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected en lower(Yikp start bs).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut(Reg&Links).
assert(J:YY1 Qcs.finish_body)by(split;reflexivity).
pose proof(YHW input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut(conj Reg Links))as(_&New).
split;[exact New|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Mx.
split;[exact(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)|].
intros world(Front&_&_&nib&K&Bound)a Lo Hi.
assert(Order:Ybe start a).
{ intros q Q;rewrite K in Q;injection Q as<-;lia. }
destruct Target as(key&region&Address&Tgt&Size&Cover).
set(wide:=fun b size=>protected b size \/region b size).
pose proof(YrV x bs tx msg fence first protected region(proj1 Reg)Tgt)as Tables.
assert(Query:Ycg 20 wide key).
{ split;[exact Size|intros c W;destruct(Cover c W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Base:forall b l,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)by(intros b l H;left;apply Protect;exact H).
assert(Prefix:wide(n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;auto).
assert(Cell:YD(n2w 88)(w2n bs+80-88)a).
{ unfold YD;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
refine(YiZ5 _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide start a M(Yaa _ _ _ D)Root Prefix(Base _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (ex_intro _ _(ex_intro _ _(conj Prefix Cell)))_ x y hp len rv At(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables(proj2 Reg))Links)).
refine(Yike _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide a(path_mapped _ _ _ _ M Root)Base Geo Names J Room _ _ Prefix Hi Cell _).
exact(Yikm input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P Nib Sponge Bl Arr Floor Base KeyEnd Geo Names J Origin Root Room _ _ a Prefix Cell Hi ltac:(lia)Order).
Qed.
End Qcdz.
Module Qce0.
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
Import Qbsw Qbh4 QbjV Qup Qas QZ QT Qcs Qaa Qap QaG QQ QJ Qab QcX3 Q9o Q5F QMd QFo QN Qau Qa2 QlS Qae Qby Qcp QcQY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbjV QbRb QZ QT Qaa Qap QaG QQ Qzh QJ QaU QFo QcG Qau QlS Qae Qby Qcp.
Import Q60 QcX8 Qcdz QbR QcQY.
Lemma Yikr(start en mid last:T)child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):mapped en ->YF en child ->YH child ->Y5t en child ->Yav en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yq0 ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(Yikp start bs) ->evaluate(Qcs.finish_body,en)=(result,last) ->lower<=clock last ->returned_deposit en en mid child message -> (exists target,Yl en message 32=panSem.Word target/\ w2n child+280<=w2n(message+n2w 32)%w/\YgS en bs tx msg fence first target) ->Yav mid/\ (forall world,Ya1 start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory mid a=memory en a) /\ (forall b len,owns b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->forall a,YD b len a ->memory mid a=memory en a) /\ (forall a,w2n child+280<=w2n a ->memory mid a=memory en a).
Proof.
intros M A Fr(fp&top&Fp&Sp&Le&Top)Links Owned Room Reg Publish Upper LowKeep Run Time Ret(target&Read&Above0&Held).
pose proof(proj1 Reg)as R.
pose proof R as(hp&os&fs&ws0&H&Al&Cap&_).
destruct(Yh7v en en mid child message hp Fr M A H Cap Ret)as(c&x&y&rv&len&key&At&Debit&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YW6 en c x child _ _ Fr Fee Heap)as Step.
destruct(YgqJ en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yl x message 32=Yl en message 32).
{ intro Above;unfold Yl;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
assert(Tgt:Y0r bs tx msg fence first x).
{ rewrite(Msg Above0),Read in Cell;injection Cell as ->.
destruct(Yi0t en bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Hp Align Fit BG TG Dom Byte Older].
exact(YHm en x bs tx msg fence first _ _ wide Tables Ptr Hp Align Fit BG TG Dom Byte Older). }
assert(Rx:YbK x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(YhJ en x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(YaP _ _ _ _ At)as Clock;rewrite Run,Body in Clock;cbn[snd]in Clock.
pose proof(YtH en x bs tx msg fence first owns _ _ R Step Links)as Lx.
destruct(LowKeep x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx))as(Ly&_&Low).
destruct(Upper x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx))as(_&Above).
pose proof R as(h0&_&_&_&H0&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
split;[exact(YJH y mid MG D B Ly)|].
split.
- intros world Space a Lo Hi;rewrite(f_equal fst MG:memory mid=memory y), (Low world Space a Lo Hi).
exact(table_older_words _ _ _ _ Step a ltac:(lia)).
- split.
+intros b k O Early End a Fit;rewrite(f_equal fst MG:memory mid=memory y), (Above owns(proj1 Rx)b k a O Early Fit).
unfold YD in Fit;exact(table_older_words _ _ _ _ Step a ltac:(lia)).
+intros a AboveChild.
pose proof(proj1 Fr)as Base.
assert(Order:Y5t x a).
{ exists fp,top;split;[rewrite(proj2 Safe)by(cbn;tauto);exact Fp|].
split;[rewrite(proj2 Safe)by(cbn;tauto);exact Sp|lia]. }
pose proof(Publish x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx)a ltac:(lia)Order)as(_&Keep).
rewrite(f_equal fst MG:memory mid=memory y),Keep.
apply W;[lia|].
intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia.
Qed.
End Qce0.
Module Qce1.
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
Import Qbsw Qbh4 Qup Qas QZ QT QjO Qcs Qaa Qap QaG QQ QJ Qab QcX3 Q9o Q5F QN Qa2 QlS Qae Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbRb QZ QT Qaa Qap QaG QQ QJ QcG QlS Qae Qby Qcp.
Import Q60 QcX8 Qcdz.
Import Qce0 Q9b QkD QcXJ Qbmi QcD QAm QfJ Qhr Qb5 ProtectedGlobal Qag QjO Qev.
Lemma returned_merge_inputs(start en sn mid last:T)parent child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):mapped en ->YF en child ->YH child ->Y5t en child ->Yav en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yq0 ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(Yikp start bs) ->evaluate(Qcs.finish_body,en)=(result,last) ->lower<=clock last ->returned_deposit en en mid child message -> (exists target,Yl en message 32=panSem.Word target/\ w2n child+280<=w2n(message+n2w 32)%w/\YgS en bs tx msg fence first target) ->Yj sn=Yj en ->evaluate(YcH,sn)=(None,mid) ->process_cache_exit start en bs arr tx msg fence first packet ->YfH dir(w2n arr+128) (w2n tx)owns en -> (forall t:T,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) -> (forall w q,Yay t w q ->Yay en w q) ->forall previous,Y3R msg t[(parent,previous)]) -> (forall previous,Y3R msg mid[(parent,previous)]) /\ Yav mid/\YfH dir(w2n arr+128) (w2n tx)owns mid.
Proof.
intros M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target Eq Exec Exit Read Gap.
destruct(Yikr start en mid last child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target)as(Caller&Below&Band&High).
assert(Ms:mapped sn)by(change(mapped(Yj sn));now rewrite Eq).
assert(Gl:globals sn=globals en)by exact(f_equal(@globals _ _)Eq).
split.
- refine(Gap mid High _).
intros other row Curr.
destruct Exit as(w&item&region&bytes&_&_&_&_&Space&Place&Cache&_).
pose proof Cache as(_&_&_&_&_&Key& (_&Slot) &_&RoomW&_).
pose proof Curr as(_&_&_&_&_&Key0&_).
pose proof(Yao _ _(proj1 ws_pointer_after_init)(YcH,sn)(proj1 Ms)eq_refl _ _ Exec)as Ws.
change(FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals sn)(strlit "ws"))in Ws.
rewrite Ws,Gl,Key in Key0;injection Key0 as<-.
assert(Same:item=row).
{ apply(descriptor_same en mid w item row Cache Curr).
destruct Place as(lo&hi&Min&tab&_&_&_&_&EqTab&Limit&_).
unfold Yl in Slot;rewrite EqTab in Slot;injection Slot as ->.
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->Yl mid b i=Yl en b i).
{ intros b i L U;unfold Yl;apply(Below w Space);rewrite Yq by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i&I&Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst row;exact Cache.
- split;[exact Caller|].
destruct(YiJY en sn mid M Eq Exec)as(Dom&Grow).
destruct(evaluate_invariants _ _ _ _ Exec)as(_&_&Byte&_).
refine(YPz dir tx(w2n arr+128)owns en mid M Read _ Dom(eq_trans Byte(f_equal(@be _ _)Eq))_ _ Band).
+intros h H;destruct(proj1 Reg)as(h0&_&_&_&P&_&Max&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top&Ptr&G&_).
exists top;auto.
+rewrite<-Gl;refine(Yao(strlit "bal_accounts")Yht _(YcH,sn)(proj1 Ms)_ _ _ Exec);vm_compute;reflexivity.
+rewrite<-Gl;refine(Yao(Yag false)Yht _(YcH,sn)(proj1 Ms)_ _ _ Exec);vm_compute;reflexivity.
Qed.
End Qce1.
Module Qce2.
Import QcdS Q6Z QcWr QkD QcXK QcXS QbRn Qbk QNU Qcda QfL Qcp QcdV QcdP Qdv Qas QaD QcdW Qb2 QcK Qbp Qa3 Qaq.
Import Q2V SiteTracker QcST.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaD QfL Qup Qas QZ Qdv QjO Qcs FrameIterationWork Qa3 QaP QQ QaH Qac QJ Qab QcWv QkD Qlj Qne QcKc QhK QgQ QcQq QfI QfJ QcG QN Qcp.
Import QcXB Qap Qby QaG QT QcX8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QqG Qtd.
Local Opaque guestAst.
Import QcdZ QcdY Qx9.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcde Q60 Qcdj QcWu QfJ Qas QaD Qaz Qcdl QcWv Qcdm Qcdn Qbh4 Qce1 Qcdz QAm QcD.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma child_rows_at_entry en child rec parent prev result last:evaluate(Qcs.finish_body,en)=(result,last) ->lower+1<=clock last ->YfH dir(w2n arr+128) (w2n tx)owns en ->YbW bs tx log bo arr floor ->YiY1 bs pl rows n bo arr tx log buf dir msg fence first en -> (forall b len,owns b len ->88<=w2n b/\24<=len) ->YGz en child rec parent prev ->Yi10 en bs tx msg fence first ->Y5t en child ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yq0 -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n(YE bs)+59<=w2n tx ->Yav en ->Ybi en child msg ->YiYK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower -> (forall t:S,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) -> (forall w q,Yay t w q ->Yay en w q) ->forall previous,Y3R msg t[(parent,previous)]) ->process_cache_exit start en bs arr tx msg fence first packet ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(Yikp start bs) -> (forall site x args ls,lreach Qcs.finish_body en site x ->YJ site(strlit "state_restore")args ->replay_data bo arr pl rows n bs msg tx log buf dir fence first(set_locals ls(dec_clock x))) ->ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(fun _=>True)en.
Proof.
intros Body Time Covered Bounds Seed Sizes Facts Frames Order Owned Room Reg Publish Cover KeyGap Links Child Packed Through Exit Heap LowKeep Replay site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
{ apply bool_decide_spec in Roll;subst f.
intros Changed Live.
pose proof Facts as(_&_&_&_&_&_&_&_&_&M&Active&_).
pose proof(Y8 _ _ _ _ Lex)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbk.reached_byte_order _ _ _ _ Path)as Byte.
assert(Site:YfH dir(w2n arr+128) (w2n tx)owns x/\Ybi x child msg).
{ destruct(Yg7q en x site args Lex Here)as[Arm|(ds&_&Mem&_&Keys& -> &_)].
2:{ exact(conj(YiZZ dir tx _ owns en ds M X Byte Mem Keys Covered) (YoC en ds child msg Mem Child)). }
pose proof(YiZt en x site args child Active Lex Here Arm)as Fail.
destruct(Yg7r en x site args Lex Here Arm)as(sn&mid&ds&v&At&Eq&Ch&Run&_&Mem&_&Keys& -> &_).
assert(Failed:Yl mid child 160<>panSem.Word(n2w 0)).
{ unfold Yl;rewrite<-Mem;exact Fail. }
assert(After:YfH dir(w2n arr+128) (w2n tx)owns mid/\Ybi mid child msg).
{ destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(YfQd sn mid value Kind0 ltac:(congruence)Run).
- rewrite(proj1 Q6Z.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;exact(conj(Yo8 _ _ _ _ en sn Eq Covered) (YoC en sn child msg(f_equal memory Eq)Child)). }
destruct(classic(Yl sn child 160=panSem.Word(n2w 0)))as[Zero|Dirty].
- exact(YikS en sn mid last child rec parent prev result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Facts Frames Order Bounds Links Child Seed Owned Room Reg Covered Publish Body ltac:(lia)At Eq K Zero(eq_trans Ch Active)Run Failed).
- pose proof Facts as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fr&_).
exact(proj2(YikM en sn mid child bs pl rows n bo arr tx log buf dir msg fence first floor owns M Bounds Links Child Fr Seed Sizes Covered Eq K(eq_trans Ch Active)Dirty Run)). }
destruct After as(C&L).
split;[|exact(YoC mid _ child msg Mem L)].
assert(Sn:mapped sn)by(change(mapped(Yj sn));now rewrite Eq).
refine(YiZZ dir tx _ owns mid _(YI _ _ _ _ Run Sn)X _ Mem Keys C).
rewrite Byte,(QNU.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym Eq)). }
split;[exact(Yo8 _ _ _ _ x call eq_refl(proj1 Site))|].
intros kid A;unfold YF in A;rewrite Active in A;injection A as<-.
exact(proj2 Site). }
destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
{ apply bool_decide_spec in Merge;intros e Act Fr Pop Live.
pose proof(Through en(fun _ _=>eq_refl) (fun _ _ L=>L))as EntryGap.
subst f;pose proof Facts as(_&_&_&_&_&_&_&_&_&M&Active&Cur&_&ReadParent&_).
assert(Prefix:forall sn mid,lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->memory x=memory mid -> (forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yl mid kid 160=panSem.Word(n2w 0)) -> (forall previous,Y3R msg mid[(parent,previous)]) /\ Yav mid/\YfH dir(w2n arr+128) (w2n tx)owns mid).
{ intros sn mid Path Eq Ch Run Mem Clean.
destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(YfQd sn mid value Kind0 ltac:(congruence)Run).
- rewrite(proj1 Q6Z.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;split;[|exact(conj(Ycc en sn Eq Links)(Yo8 _ _ _ _ en sn Eq Covered))].
intro prev0;change(Y3R msg(Yj sn) [(parent,prev0)]);rewrite Eq;apply EntryGap. }
destruct(Yikd en sn mid child rec parent prev bs pl rows n bo arr tx log buf dir floor msg fence first owns Facts Frames Bounds Links Child Seed(proj1 Reg)Sizes Covered Path Eq K(eq_trans Ch Active)Run(Clean child Active))as(message&Ret&Target).
pose proof Facts as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fc&_).
exact(returned_merge_inputs start en sn mid last parent child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns M Active Fc Order Links Owned Room Reg Publish Heap LowKeep Body ltac:(lia)Ret Target Eq Run Exit Covered Through). }
pose proof(Yikc en x site args rec parent msg M Cur ReadParent EntryGap Lex Here(fun sn mid Path Eq Ch Run Mem Cl=>proj1(Prefix sn mid Path Eq Ch Run Mem Cl))e Act)as Gap.
destruct(Yikb dir tx(w2n arr+128)owns en x site args M Covered Links Lex Here(fun sn mid Path Eq Ch Run Mem Cl=>proj2(Prefix sn mid Path Eq Ch Run Mem Cl)))as(Caller&Reads).
exact(ordinary_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start en x z child rec parent prev site args body ls rt r Facts Cover KeyGap Lex Here Enter Eval End(conj(proj1 Live)(Ycc x call eq_refl Caller)) (Yo8 _ _ _ _ x call eq_refl Reads)e Act(fun _=>Packed site args x body ls rt r z Lex Here Enter Eval End Cut(conj(proj1 Live)(Ycc x call eq_refl Caller))e Act Fr Pop)Gap(proj1(proj2 Live)) (proj2(proj2 Live))). }
destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
{ apply bool_decide_spec in Undo;subst f;intros _ _;exact(Replay site x args ls Lex Here). }
destruct Frames as(ev&slot&p&Ev&Slot&_&_&_&Record).
intros _ _ _ _;split;[|exact(conj Links I)].
intros kid k A K;unfold YF in A,Ev;rewrite Ev in A;injection A as<-.
rewrite Slot in K;injection K as<-;exact Record.
Qed.
End Driver.
End Qce2.
Module Qce3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa4 Qbc QaQ Qap QeG QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qby QQ ProtectedGlobal.
Import Qfx Qgu Qac Qfa Qbo Qaj QlK.
Local Opaque Yi guestAst evaluate dispatcher.
Import ProtectedGlobal.
Example checked_stack_ws:forallb(preserves_key(strlit "ws")7)Y5d=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yiks {F} stmt(s t:state 64 F)fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaX r ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B K;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact K. }
refine(YvW stmt s P Transport _(Yqm stmt s P Transport YcN _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
intros site f args Check Here x p ls rt o z Visit Kx Enter Body Good.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
exact(eq_trans(YbM(strlit "ws")7 f((proj1(forallb_forall _ _))checked_stack_ws f(YCc f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Kx).
Qed.
End Qce3.
Module Qce4.
Import QaJ Qhr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QXh QbIR QMm QbIM Qas Qgu QU QoG Qaw Qan Qap Qc0 Qah QrX QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai Qct QJ Qab QcaA QY QN QG QMy.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qlj QkD QcZr QcG Qcp Qau Qce3 QcdU Qcdx QcbK Qx9 Qccs Qag.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya9 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma cache_frame s t:Yj t=Yj s ->Ready s ->Ready t.
Proof.
intros Same(A&C);split.
- exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same A).
- exact(live_child_frame initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t Same C).
Qed.
Lemma cache_stack stmt s t fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->evaluate(stmt,s)=(r,t) ->YaX r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow(Init&C);split.
- exact(Yijv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room stmt s t fuel r Static M Fr Run Flow Init).
- destruct(Yt0 stmt s t ev rec fuel r Static M Fr(proj2 Init)Run Flow)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1 C))as(hp&os&fs&wm&Ptr&_).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B(Yiks stmt s t fuel r Static M Run Flow)_ C).
split;[intros i I;apply Keys;apply in_or_app;now right|exact W].
Qed.
Lemma cache_operand s t:mapped s ->YlR s t ->Ya9 t ev rec ->Ready s ->Ready t.
Proof.
intros M Op St(R&C);split.
- exact(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t M Op St R).
- destruct Op as(K&D&B&W).
pose proof(proj1(proj1 C))as(hp&os&fs&wm&Ptr&_).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B _ _ C).
+now rewrite K.
+split;[intros;now rewrite K|exact W].
Qed.
Theorem cache_account_tail input ctxt s0 k fb T chg(ext:bool)h t r lower root stack tail l(builder:Qas.builder_region)a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YRe ext)(Yxh ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true -> (Yeo(effect_function YcN 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t -> (forall en z v aa ak,reached fb h(YCV ext)en ->reached QG.entry_call start(YCV ext)en ->lower<=clock z ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YCV ext,en)=(Some(panSem.Return v),z) ->Ready en ->Ready z) ->Ready t.
Proof.
intros D start Shape Ct Ch Root BsR TxR MsgR Init Bh Sponge U P Run Good Low Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run,Code.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yff1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Final& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(cache_operand h t Ms Done(proj1(proj1(proj2(proj2 Final))))Init)|apply(cache_frame l1 t F1)].
pose proof(cache_operand h u1 Ms Keep1(proj1(proj1(proj2(proj2 B1))))Init)as Rows1.
destruct(Yff4 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(cache_frame l2 l1 F2).
pose proof(cache_operand u1 u2 M1 Keep2(proj1(proj1(proj2(proj2 B2))))Rows1)as Rows2.
destruct(Yff2 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Final& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(cache_operand u2 l2 M2 Done(proj1(proj1(proj2(proj2 Final))))Rows2)|apply(cache_frame l3 l2 F3)].
pose proof(cache_operand u2 u3 M2 Keep3(proj1(proj1(proj2(proj2 B3))))Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(cache_stack chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(cache_stack chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "c")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
assert(Rows5:Ready u5).
{ pose proof(Yifr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u4 u5 h root stack ev rec tail l builder a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1(proj1 Rows4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(YigN u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 Rows4)as(Reg&Cold&Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yao _ _(proj1 ws_pointer_after_init)(YxC,u4)(proj1 M4)eq_refl _ _ E5) (fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O)_ Cold Cache).
intros world _(Front&_)addr Lo Hi.
assert(Base:Yak u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88)addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold YD;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxh ext)=Some([(strlit "addr",One)],(YCV ext,YRe ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(Yxh ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yip(Yxh ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cache_frame last l3 Ft).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(QY.reached_trans _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia)Ben Kaddr Body(cache_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(cache_stack T u6 last 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Tail Lf(cache_frame z u6 eq_refl HZ)).
Qed.
End Account.
End Qce4.
Module Qce5.
Import Qaf Qau Qb48 QhW Qh9.
Import HostMemory.
Import Qb9N QZ Qca0 Qca2 Qzq.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb49 QaD Qas QT QU Qb4X Qb3 Qan Qah QQ Qac Qai QJ QAq QcSN Q9K QcG QkY QY QaR QN QG Qby QdZ Qcp.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import QcHE QcHF.
Section ReadLinks.
Variable deploy:prog 64.
Theorem Yikt(Choice:YYH deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key(watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key -> (forall(call:state 64 HostMemory.HostMemory)dst,Y7 call bs tx msg fence first owns ->Yav call -> (Yl call tx 8=Word dst \/Yl call bs 72=Word dst) ->Yf2P call dst key) -> (forall a,watch a ->w2n YG<=w2n a/\Ybe start a) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) -> (forall a,watch a ->w2n a+8<=w2n packet) ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yav en ->YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav mid/\ (forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Bounds Cover Before Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(conj(proj1 result)(proj2(proj2 result))))(Yig3 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Included _ _(or_intror(conj eq_refl eq_refl)))Before deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcHF.pre_getter_checked])Yav mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(Yf2F s t bs tx msg fence first h top owns h 0(proj1 Reg)H T(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z ->Site Args Enter call Body Flow Cut Reg Q.
destruct(Yig6 deploy Choice en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L&R&Kept).
split;[exact L|split;[exact R|]].
intros a A;destruct(Cover a A)as(b&len&O&Fit);exact(Kept b len a O Fit).
- intros child x z v Kind At Ev Cut Reg Q.
destruct(Y4J input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
exact(YiMb child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y4J input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(YN _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Bounds a W)as(L&Order).
destruct(Y4J input ctxt s0 k _ en child x a D Origin At Order)as(nib2&Key2&Gap2).
rewrite Bound in Key2;injection Key2 as<-.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet(w2n stop-w2n packet)ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
*apply(YkW x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YFt x z a v C);[|exact Ev].
apply(YFE input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End ReadLinks.
End Qce5.
Module Qce6.
Import Qcdo Qcb1.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas Qb3 Qan Qai QJ Qzq QN QG Qaz QdZ QcXB QcG Qau QU QbZ QT Qcp.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import QcdV Qx9 QbR Qab.
Import finite_map.
Import HostMemory.
Import Qce5 Qcdr Q3d Qca4 Qdl QeK.
Theorem Yiku input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->evaluate((Yh guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->w2n(YE bs)+59<=w2n tx ->Ycp bs tx msg fence first en key ->YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yav en ->YbK mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav mid/\ (forall world,Ya1 start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links.
set(watch:=fun a:word 64=>exists world,Ya1 start world/\w2n world<=w2n a/\w2n a+8<=w2n bs).
assert(Bounds:forall a,watch a ->w2n YG<=w2n a/\Ybe start a).
{ intros a(world& (Front&_&_&nib&K&Bound) &Lo&Hi).
split;[lia|intros q Q;rewrite K in Q;injection Q as<-;lia]. }
assert(Cover:forall a,watch a ->exists b len,owns b len/\YD b len a).
{ intros a(world& (Front&_) &Lo&Hi).
exists(n2w 88),(w2n bs+80-88);split;[apply Included;left;left;left;right;right;right;right;right;auto|].
unfold YD;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
assert(Before:forall a,watch a ->w2n a+8<=w2n packet).
{ intros a(world&_&_&Hi).
destruct(proj1 Reg)as(h&o&f&w&_&_&_&B&T&F&_);lia. }
destruct Query as[Sep|Created].
- destruct(Yikt _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key watch D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg(fun call dst R L Slot=>Yig9 call bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key(YeA call bs tx msg fence first _ owns R(fun p len H=>Included p len(or_introl H)))L Gap Slot Sep)Bounds Cover Before Reg Links)as(R&L&Keep).
split;[exact R|split;[exact L|intros world W a Lo Hi;apply Keep;exists world;auto]].
- destruct(YigB input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Created Reg Links)as(R&L).
split;[exact R|split;[exact L|]].
destruct Created as(Al&_&X&RX&Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yi6 en bs tx msg fence first owns X(proj1 Reg)RX)as Both.
pose proof(YigA en bs tx msg fence first key wide Both(or_intror Address)Al)as Held.
assert(C:forall a,watch a ->exists b len,wide b len/\YD b len a).
{ intros a W;destruct(Cover a W)as(b&l&O&Fit);exists b,l;exact(conj(or_introl O)Fit). }
intros world W a Lo Hi.
refine(proj2(Yikh _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val watch D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p l Q=>or_introl(Included p l Q)) (ex_intro _ key(conj Arg Held))Bounds C(conj Both(proj2 Reg)))a _).
exists world;auto.
Qed.
End Qce6.
Module Qce7.
Import Qaf Qce6 Qcdo Qcb1 Qhr.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas Qb3 Qan Qai QJ Qzq QN QG Qaz QdZ QcXB QcG QU QbZ QT Qcp.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qcdx QcdV Qx9 Qhr Qag Qab.
Import finite_map.
Import HostMemory.
Import Qdl QeK Qf8 Q0J.
Theorem ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->Yg0 start(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->evaluate((Yh guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->w2n(YE bs)+59<=w2n tx ->w2n bs<=w2n arr+128 ->Ycp bs tx msg fence first en key ->Yd5 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in Yav en ->G en ->Yav mid/\G mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Base Query Ix G Links(Reg&Cold&Cache).
destruct(Yiku input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links)as(R&L&Low).
split;[exact L|split;[exact R|]].
assert(Frame:Ycb en mid bs tx msg fence first).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(Yi6 en bs tx msg fence first owns more(proj1 Reg)T)as Both.
destruct(Yiku input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p l Q=>or_introl(Included p l Q))Arg Gap Query(conj Both(proj2 Reg))Links)as(Rw&_).
exact(YeA mid bs tx msg fence first more wide(proj1 Rw)(fun p l H=>or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as M.
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_get_account,en)M eq_refl _ _ Run)Frame _(fun world _=>Low world)Cold Cache).
intros more T b len a O H(Lo&Hi).
pose proof(YwL bs tx msg fence first en key Query(proj2(proj2 Ix)))as Read.
refine(history_getter_tracked input ctxt s0 k en mid val lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Root U P Run Time ltac:(lia)key Read Arg Ix more T a _).
split;[lia|exists b,len;exact(conj O(conj Lo Hi))].
Qed.
End Qce7.
Module Qce8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab Qac QT QJ Qr5 Qaz Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qau Qat Qa0 QZ Qa9 QaT Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qauj Qas QeO.
Import alignment.
Import QcZp QcaD QcZt Qdv QcG Qcp QfK.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbW bs tx log bo arr floor.
Theorem Yikv(s t:state 64 F)rv:let key:=YE bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->G s ->evaluate(body,s)=(Some(panSem.Return rv),t) ->G t/\ forall p len a,owns p len ->YD p len a -> (w2n a+8<=w2n bs \/w2n arr+128<=w2n a) ->memory t a=memory s a.
Proof.
intros key M Sk Early Inv Run.
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros;apply Cover;now left).
assert(Frame:forall u v:state 64 F,mapped u ->G u ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->G v).
{ intros u v Mu T Mem Gl D B;refine(Yifn u v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes Mu Gl D B _ Sub Early Bounds T);intros;now rewrite Mem. }
assert(Fit:w2n key+52<=dimword 64)by(destruct Bounds as(_&_&_&E&_);pose proof(w2n_lt tx);lia).
destruct(YeBm s t key rv M Sk Fit Run)as[(Same&Dom&Byte)|(u&mid&At&K&Gl&D&B&Write&Mark&Final&Dom&Byte)].
- split;[exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte)|].
intros;now rewrite(f_equal fst Same:memory t=memory s).
- pose proof(Yifn s u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes M Gl D B Write Sub Early Bounds Inv)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h&os&fs&warm&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(Ymj u mid 40 "k" tx(Yo q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mu).
assert(Bound:Yl en tx(record_offset spec)=Word(Yo q)).
{ change(Yl(Yj en)tx 40=Word(Yo q));rewrite Entry;exact(proj2 Slot). }
pose proof(Yift bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(YigO en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Yo q)key(n2w 1)r owns spec Cover Me(proj1 Ie)(proj2 Ie)Member ltac:(cbn;tauto)Bound Query Tab Key Val Ev)as(Done&Keep).
pose proof(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain&_&_&_&_&_&Code&_);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte)|].
intros p len a O Cell Outside.
rewrite(f_equal fst Final:memory t=memory mid),(f_equal memory Exit:memory mid=memory fin), (Keep p len a O Cell),(f_equal memory Entry:memory en=memory u).
pose proof(proj1(proj1 Inv))as(hp&os0&fs0&wm&Ptr&_&Max&BT&TF&FM&MF&Fh&_).
pose proof(Yk3 bs ltac:(lia))as Above.
apply Write;unfold key in*;lia.
Qed.
End Lookup.
End Qce8.
Module Qce9.
Import Qcdo Qcb1 Qhr.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas Qdv Qb3 QQ QJ QN Qaz QcXB QcG QaR Qau QbZ QT Qcp.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qcdx QcdV Qx9 Qhr Qag Qab.
Import finite_map.
Import HostMemory.
Import Qdl QeK.
Import Qce8.
Theorem ordinary_get_code_cache(start en mid:state 64 HostMemory.HostMemory)val bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):mapped en ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(YE bs)) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->evaluate(Yh guestFn_get_code,en)=(Some(panSem.Return val),mid) ->let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in Yav en ->G en ->Yav mid/\G mid.
Proof.
intros M Sk Early Bounds Room Included Run G Links(Reg&Cold&Cache).
destruct(Yikv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Included Room Bounds en mid val M Sk Early(conj Reg Links)Run)as((R&L) &Low).
split;[exact L|split;[exact R|]].
assert(Both:forall more,Y7 en bs tx msg fence first more ->Y7 mid bs tx msg fence first more/\ forall b len a,more b len ->YD b len a ->w2n arr+128<=w2n a ->memory mid a=memory en a).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(Yi6 en bs tx msg fence first owns more(proj1 Reg)T)as All.
destruct(Yikv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun p l Q=>or_introl(Included p l Q))Room Bounds en mid val M Sk Early(conj(conj All(proj2 Reg))Links)Run)as((Rw&_) &Keep).
split;[exact(YeA mid bs tx msg fence first more wide(proj1 Rw)(fun p l H=>or_intror H))|].
intros b len a O C H;exact(Keep b len a(or_intror O)C(or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_get_code,en) (proj1 M)eq_refl _ _ Run) (fun more T=>proj1(Both more T))_ _ Cold Cache).
- intros more T b len a O Hi C;exact(proj2(Both more T)b len a O C(N.le_trans _ _ _ Hi(proj1 C))).
- intros world _(Front&_)a Lo Hi.
refine(Low(n2w 88)(w2n bs+80-88)a _ _(or_introl Hi)).
+apply Included;left;left;left;right;right;right;right;right;auto.
+unfold YD;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia.
Qed.
End Qce9.
Module QceA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qas QT QU QbIP Qan Qah QQ QbF Qac Qai QJ Qab QY QN QG Qaz Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QcaE QcZt Qdv QcG Qcp Qzq Qb3 QaD QdZ Qce7 Qce9 Qx9 QcbK QfL QTe QeK.
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbW bs tx log bo arr floor.
Theorem ordinary_external_cache input ctxt s0 k ex ef v lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg0 start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n(YE bs)+64<=w2n arr+128 ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->let Live:=fun x=>Yav x/\Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start x in Live ex ->Live ef.
Proof.
intros D start(out&Init&Path)U P Time Nib Sp Pl Early Addr Hi Fit Run Live Gex.
assert(Move:forall s t,Yj t=Yj s ->Live s ->Live t).
{ intros s t E(L&C);exact(conj(Ycc s t E L) (live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t E C)). }
pose proof(QY.reached_trans _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yir _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Move ex en eq_refl Gex)as Gen.
pose proof(Yu6 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YeA en bs tx msg fence first _ owns(proj1(proj1(proj2 Gen))) (fun p l Q=>Cover p l(or_introl Q))) (proj1 Gen)ltac:(lia))as Ix.
pose proof(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ Path In))) (QY.reached_trans _ _ _ _ _ _ At In)Body ltac:(lia)Room Cover eq_refl ltac:(lia)ltac:(lia) (or_introl(or_intror(conj Hi Fit)))Ix(proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(Move z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof(proj1(proj1(proj2 Ge2)))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(ordinary_get_code_cache start en2 z2 v2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Me2 Sk Early Bounds Room Cover Body2(proj1 Ge2) (proj2 Ge2))as G2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(Move u2 last2 Final).
exact(Move z2 u2 eq_refl G2).
Qed.
End Lookup.
End QceA.
Module QceB.
Import Qct.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QXo Qbax QbIM Qs6 Qas Qgu QZ QU Qaw Qc0 QbD Qah QrX QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai QJ Qab QcaA Qbj QY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qccs Qlj QkD QcZr QcG Qcp Qau Qce4 QcdU Qcdx Qx9 Qag QaJ Qhr QcaA.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya9 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Theorem ordinary_copy_charge input ctxt s0 k q h t r lower root stack tail l(builder:builder_region)a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ready t \/YA5(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ready u/\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start Root Buf Bh U P BsR TxR MsgR Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YgV5 h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;exact(conj Done(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h t Ms H(proj1(proj1(proj2(proj2 Done))))Init)). }
pose proof(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h u3 Ms H3(proj1(proj1(proj2(proj2 B3))))Init)as W3.
assert(Ch:Yeo(effect_function YcN 2)Ye7=true/\ keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec l3 t F3(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room Ye7 u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(Ygj h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOx h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye7 2 _ Cc M3 B3 E Lf). }
pose proof(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room Ye7 u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first Ye7 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yffo u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGx u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "acc")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ytd Ye7 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydh u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGx,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
{ pose proof(Yifr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u4 u5 h root stack ev rec tail l builder a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1(proj1 W4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(YigN u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 W4)as(Reg&Cold&Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yao _ _(proj1 ws_pointer_after_init)(YGx,u4)(proj1 M4)eq_refl _ _ E5) (fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O)_ Cold Cache).
intros world _(Front&_)addr Lo Hi.
assert(Base:Yak u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88)addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold YD;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
Qed.
End Account.
End QceB.
Module QceC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QT Ql5 Qi9 QbD QAb Qfp QQ Qbu Qhq QJ QN Qdu QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qccs Qct Qev Qb5 Qlj QkD QcZr QcG Qcp QtD Qce4 QcdU Qcdx Qx9 Qag Qhr.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya9 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma ordinary_copy_expand(start x t o:S)root stack tail l(builder:Qas.builder_region)a b args ls rt rv:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydm ls rt ->evaluate(Ydm,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->Ready x ->Ready t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(All:forall key,List.In key Yjt ->FLOOKUP(globals t)key=FLOOKUP(globals x)key).
{ intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(Yao(strlit "bal_accounts")Yht _(Ydm,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
- refine(Yao(Yag false)Yht _(Ydm,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
}
intros(W&C);split.
2:{ pose proof(proj1(proj1 C))as(hp&os&fs&wm&Ptr&_).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x t hp M Ptr Dom Be(Yao _ _(proj1 ws_pointer_after_init)(Ydm,u)(proj1 M)eq_refl _ _ Body)_ C).
split;[exact All|exact Low]. }
exact(Yiju bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be All Low(proj1 Sz)W).
Qed.
End Account.
End QceC.
Module QceD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QXo Q7W QbWp QrV Qs6 Qgu QZ QT Ql5 QbIY Qaa QbD QaV Qfp Qbo QtB QQ Qbu Qfx Qac Qaq QJ QbK Qaj QN Qkc QG QdU Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import HostMemory.
Import Qccs Qct SiteTracker Qdx QbK.
Import Qlj QkD QcZr QcG Qcp Qce4 QcdU Qcdx Qx9.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let CacheLive:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya9 s ev rec) /\CacheLive s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Context(h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Definition copy_end_ready(x:S):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\Ready x.
Lemma ordinary_buffer_end(x z:S)args p ls rt r:mapped x ->copy_end_ready x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->copy_end_ready z.
Proof.
intros Mx(J&Buf&Cell)Span En Body Flow;pose proof(proj1 Mx)as Cy.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ylq _(YkU 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfOQ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(Yft x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yffr x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(YjP x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yl;apply High;unfold Yn8 in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room x z Mx(conj G(conj D(conj B Low))) (proj1(proj1(proj1 Jz)))Cell).
Qed.
Lemma ordinary_copy_end(x z:S)r:mapped x ->copy_end_ready x -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->copy_end_ready z.
Proof.
intros M B Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_ready).
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D H(I&Fp&K);pose proof(YXN h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)as It;exact(conj(YXN h s t root stack ev rec tail l bs tx msg fence first Nest E D H I) (conj(Yem s t ev E Fp)(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room s t Ms(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun mem=>mem a) (f_equal fst E:memory t=memory s))))) (proj1(proj1(proj1 It)))K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
set(Lift:=fun y:S=>exists u,mapped u/\P u/\Yx y=Yx u/\memaddrs y=memaddrs u/\be y=be u).
assert(Shift:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->Lift u ->Lift v).
{ intros u v E D B0(w&Mw&Pw&Ew&Dw&Bw);exists w;rewrite E,D,B0;auto. }
assert(Extract:forall u,Lift u ->P u).
{ intros u(w&Mw&Pw&Ew&Dw&Bw);exact(Move w u Mw Ew Dw Bw Pw). }
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x Lift site f args).
{ intros site f args A Here u p ls rt o y At L Entry Body Flow.
destruct(Extract u L)as(I&Fp&K).
unfold Allow in A;apply bool_decide_spec in A;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mu.
exists y;split;[exact(YI _ _ _ _ Body Mu)|split;[|auto]].
exact(ordinary_buffer_end u y args p ls rt o Mu(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
assert(Guard:forall r t,P x ->evaluate(copy_guard,x)=(r,t) ->YaX r ->P t).
{ intros o t Px E Flow;apply Extract.
exact(YvW copy_guard x Lift Shift Allow Calls M copy_guard Check x o t(reached_root _ _)(ex_intro _ x(conj M(conj Px(conj eq_refl(conj eq_refl eq_refl)))))E Flow). }
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _ B E Lf).
- destruct(Guard _ _ B E Logic.I)as(I&Buf&K).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yeo(effect_function YcN 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(YuY y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ytd copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.
End QceD.
Module QceE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QiD QXo QbIX QbTO QbTT QbTU Q7W QbZC Qas QZ QT QU Qkq QoG Qi9 QV9 Qan Qaa QbD Qah QaV Qfp Qj7 QYc QQ QbF Qba Qbu Qac Qai Qaq QJ Qaj Qbj QY QN QG QdU Qaz Qak Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qcct Qccu Qccv Qct Qas Qccw QV9 Qdv Qba Qaz Qzq Qaj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qas QU Qkq QoG Qan Qaa Qap Qah QaV QQ QbF Qbu Qac Qai Qct QJ Qab QY QN QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qlj QkD QcZr QcG Qcp.
Import QaD Qb3 QdZ QkY Qan Qah QT Qccx Qccs Qce4 QceA Qx9 QceB QceC QceD.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya9 s ev rec.
Theorem ordinary_copy_handler input ctxt s0 k lower h root stack tail l aa ak fb z0 r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Yg0 start fb h ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->fb=Yh guestFn_op_extcodecopy ->YeD h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->evaluate(fb,h)=(r,z0) ->Yah r ->lower<=clock z0 ->let G:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in(Ready h/\G h) ->Ready z0/\G z0.
Proof.
intros D start U P Nib Sp Pl Bounds Order Early(out&Init&Path)Room Sub ->Copy Buf Bh Run Good Low G Rh.
pose proof(QY.reached_trans _ _ _ _ _ _ Init Path)as Root.
set(fb:=Yh guestFn_op_extcodecopy)in*.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(ordinary_copy_charge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k Ytf h z0 r lower root stack tail l builder aa ak D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(proj2 Done). }
unfold Ytf in S,Rx.
destruct(YlH _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDu x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YwY x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydh x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(ordinary_copy_expand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval WatchX)as WatchY.
destruct(Y1m start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygj h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yir _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(FnCode:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),FnCode in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(YffH input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgRs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi3x input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YA5 fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec y en Frame WatchY)as WatchEn.
assert(O:Yg0 start(Yh guestFn_ext_code_of)en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path In)). }
pose proof(Yik1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub CodeSite ltac:(lia)Ben Kaddr Body(proj1 WatchEn))as ReadyZ.
pose proof(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds input ctxt s0 k en z v lower _ D O U P ltac:(lia)Nib Sp Pl Early Kaddr Hi Fit Body(conj(proj1(proj2(proj1(proj1 WatchEn))))(proj2 WatchEn)))as Gz.
pose proof(conj ReadyZ(proj2 Gz))as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YJ site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y9I h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Copy h eq_refl(YgEQ h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(ordinary_copy_end bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room h root stack tail l N u fin r(path_mapped _ _ _ _ Mh Next) (conj(Ykm z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec z u eq_refl WatchZ)))Span Tail Good)as(_&_&Field).
exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec fin z0(eq_trans F Ft)Field).
Qed.
End Account.
End QceE.
Module QceF.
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
Import Parameters.
Import Q6z QT QU QgH QD2 QaF Qap QaV Qfp QsI QcK7 QQ Qbc Qay QJ Qab Qgz QN QJ8 SiteTracker Qao Qkh.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qag QQ QaH Qay Qab Qlj QtD QcG QN Qao Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 Qct Qab Qap Qao Qay QgQ.
Import HostMemory.
Import QcbK QAm Qx9 Qhr QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdU QbF.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
  Lemma ordinary_routed_cache(a out:S)ev rec op name body: (exists n,Ygr(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->FLOOKUP Yi name=Some([], (body,One)) ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall h y r,reached Yz a body h ->Yj h=Yj a ->evaluate(body,h)=(r,y) ->Yah r ->lower<=clock y ->G h ->Ya9 y ev rec/\G y) ->evaluate(Yz,a)=(None,out) ->lower<=clock out ->G a ->G out.
Proof.
intros Route Lookup Fetch M Fe Gap Low Body Call Time Live.
set(en:=Ya2 a(n2w op)).
pose proof(Yjn Yz a a out _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
set(P:=fun x:S=>Ya9 x ev rec/\G x).
assert(Pcl:forall x y:S,Yj y=Yj x ->P x ->P y).
{ intros x y SF(St&R);split;[change(Ya9(Yj y)ev rec);now rewrite SF|exact(move x y SF R)]. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO Yz a en z op _ _ ret Route Lookup(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN Yz a en z op _ _ exn Route Lookup(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
}
destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(move z(set_locals(locals a)z)eq_refl(proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Rz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yvn entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
pose proof(proj1(proj1 Rz))as(hp&os&fs&warm&Ptr&_).
apply(move u out End).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room entry u hp Mz Ptr Dom Byte _ _(move z entry eq_refl Rz)).
+exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry) (proj1 Mz)eq_refl _ _ Exec).
+split;[exact Keys|intros p Bound;apply Words;lia].
Qed.
End Driver.
End QceF.
Module QceG.
Import QfL QT.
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
Import Qdl Q2r QC0 Qb1 Qan Qap QP6 QFc Qah Qf8 Qfp QQ QbF Qbc Qac Qw7 QQH QWL Qai QJ QP3 QQz QY QN Qkc QYd QG Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzq QaD Qb3 Qas QcG Qcp QdZ QcZt Qlj QtD QMy Qaz QaV Qdv Qab Qb1.
Import Qce3 QcdU Qce7 Qx9 QcbK.
Section Self.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Theorem ordinary_selfbalance_handler input ctxt s0 k lower(h t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg0 start(Yh guestFn_op_selfbalance)h ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->YaE h ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd5 h bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first h ev ->let CacheLive:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in(Yav h/\CacheLive h) ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yah r ->lower<=clock t ->YaE t ev rec/\(Yav t/\CacheLive t).
Proof.
intros D start builder U P(out&Init&Path)Nib SpongePl Pl(BL&LB&BA&AT&AF)GapKey St Fr Gap Ix T CacheLive Rh Body Good Low.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Mh.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Own:owns packet bytes)by(apply Cover;right;auto).
destruct T as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&CapEnd&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygm3 _ h h t ev cm target r(fun x=>YaE x ev rec/\(Yav x/\CacheLive x)) (reached_root _ _)Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q)))_ _ _(conj St Rh)Body Good).
- intros x y Eq(Stx&Rx);split.
+change(YaE(Yj y)ev rec);now rewrite Eq.
+split.
*exact(QfL.Ycc x y Eq(proj1 Rx)).
*exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x y Eq(proj2 Rx)).
- intros stmt x y o fuel Check Mx(Stx&Rx)Step Flow.
destruct(Yt0 stmt x y ev rec fuel o Check Mx Fr(proj1 Stx)Step Flow)as(_&Keys&W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom&_&Bt&_).
split.
+assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(YYo x ev rec _ Fr Gap Stx L)as(Clear&_&Cell).
exact(proj1(Y56 stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+pose proof(proj1(proj1(proj2 Rx)))as(hp&os&fs&wm&H&_&Max&_).
assert(K:forall i,List.In i Yjt ->FLOOKUP(globals y)i=FLOOKUP(globals x)i).
{ intros i I;apply Keys;apply in_or_app;now right. }
split.
*refine(proj2(Yi1D bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp Mx Own Room Dom Bt H K _(conj(proj1(proj2 Rx))(proj1 Rx)))).
intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
*refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room x y hp Mx H Dom Bt(Yiks stmt x y fuel o Check Mx Step Flow)_(proj2 Rx)).
split;[exact K|exact W].
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(Y62 h mid en ev Mh(proj1(proj1 St))Fr Fee Eq)as Outer.
pose proof Outer as(Dom&B&Keys&Words).
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
pose proof(YFQ ev bs pl rows n bo arr tx log builder msg fence first h en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YCl h en ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer))as Pass.
pose proof(YwL bs tx msg fence first en target(Ymd bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YH4 true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi4S en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yft en ev rec(proj1 Q))as(sp&Sp&SpBound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Body Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YKL input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yua en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YK9 en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YKu en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
split;[exact Stack|].
assert(O:Yg0 start(Yh guestFn_get_account)en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Site)). }
exact(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target D U P Nib SpongePl Pl ltac:(lia)ltac:(lia)O Hit Get ltac:(lia)Room Cover Arg GapKey ltac:(lia) (Ymd bs tx msg fence first h en target Pass Key) (proj2 EnIx) (proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.
End QceG.
Module QceH.
Import QceA QfK Qccw QV9 Qdv Qba Qaz Qzq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qas QU Qan Qaa Qap QaV QbF Qbu Qai Qct QJ Qab QY QN QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qlj QkD QcZr QcG Qcp.
Import QaD Qb3 QdZ QkY Qan QT Qccx Qccs QbTN Qce4 Qce7 Qx9.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya9 s ev rec.
Theorem ordinary_balance_handler input ctxt s0 k lower h root stack tail l aa ak fb z r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n arr+128 ->Yg0 start fb h ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (fb=Yh guestFn_op_balance \/fb=Yh guestFn_op_extcodehash \/fb=Yh guestFn_op_extcodesize) ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->evaluate(fb,h)=(r,z) ->Yah r ->lower<=clock z ->let Live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in(Ready h/\Live h) ->Ready z/\ Live z.
Proof.
intros D start U P Nib Sponge Pl Bounds Early(out&Init&In)Room Sub Kind Bh Run Good Time Live Rh.
pose proof(QY.reached_trans _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Core:forall en t v a b,reached fb h(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),t) -> (Ready en/\Live en) ->Ready t/\Live t).
{ intros en t v a b Site Root Low Inv Key Body(Re&Ce).
assert(Origin:Yg0 start(Yh guestFn_get_account)en)by exact(ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ In Site))).
split.
- exact(Yik2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia)ltac:(lia)ltac:(lia)Origin Room Sub Root Low Inv Key Body Re).
- pose proof Inv as(N&Ien&_&Ix&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t v _ D U P Nib Sponge Pl ltac:(lia)ltac:(lia)Origin Root Body Low Room Sub Key ltac:(lia)ltac:(lia) (or_introl(or_intror(conj Hi Fit)))Ix(proj1(proj2(proj1 Re)))Ce)). }
destruct Kind as[->|[->| ->]].
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k _ YBD Yka false h z r lower root stack tail l _ aa ak D op_balance_shape(proj1 account_tails_checked)YzL Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k _ QiD.hash_tail Yka false h z r lower root stack tail l _ aa ak D op_extcodehash_shape(proj2 account_tails_checked)YzL Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- refine(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k _ size_tail YAy true h z r lower root stack tail l _ aa ak D op_extcodesize_shape(proj1 size_checks) (proj2 size_checks)Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time _).
intros en t v a b Site Root Low Inv Key Body(Re&Ce).
assert(Origin:Yg0 start(Yh guestFn_ext_code_of)en)by exact(ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ In Site))).
pose proof(proj1(proj1 Ce))as(hp&os&fs&wm&Ptr&_&Max&BT&TF&FM&MF&Fh&_).
assert(Order:Yaj bs tx)by(split;[apply Yk3|];lia).
split.
+exact(Yik1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early Origin Room Sub Root Low Inv Key Body Re).
+pose proof Inv as(N&Ien&_&Ix&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds input ctxt s0 k en t v lower _ D Origin U P Low Nib Sponge Pl Early Key Hi Fit Body(conj(proj1(proj2(proj1 Re)))Ce))).
Qed.
End Account.
End QceH.
Module QceI.
Import QceE BBCopy QbD QfK Qba.
Import QaG QfL QT.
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
Import Qdl QC0 QeY Qan QaF Qap Qfp QQ QbF Qbc Qw7 QWL Qai QJ QQz QY QN QYd QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzq QaD Qb3 Qas QcG Qcp QdZ QcZt Qlj Qaz Qdv Qab.
Import QcdU Qx9 QcbK.
Import QcE Qbu QceF QceG QJ8.
Import QiD QceH QkD.
Definition ordinary_balance_entry(pre:S)bs pl rows n bo arr tx log buf dir msg fence first owns:=Yav pre/\YfH dir(w2n arr+128) (w2n tx)owns pre/\ exists root stack ev rec tail l aa ak,Yco pre root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak pre.
Theorem ordinary_balance_dispatch input ctxt s0 k lower(pre a b:S)op bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg0 start Yz a ->mapped a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n bo -> (forall p len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->Yj a=Yj pre ->ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns ->Yb4 start pre ->(op=60 ->YeD a) -> (op=60 \/(op=49 \/op=63 \/op=59)) ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in G a ->G b.
Proof.
intros D start U P(out&Init&Reach)M Nib Sponge Pl Bounds Key Base Room Equal(Links&Covered&root&stack&ev&rec&tail&l&aa&ak&Inv)Bank Copy Byte Fetch Call Time G Ga.
pose proof Inv as(Nest& ( (X&_) &_) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In op YDf)by(destruct Byte as[->|[->|[->| ->]]];cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room a b ev rec op _ _(YIc op Simple)(YIb op Simple)Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
pose proof(Ygj pre pre h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak E Inv)as(N& (Xh&Res&_) &Handles).
pose proof(Ycc pre h E Links)as L.
pose proof(Yo8 dir(w2n arr+128) (w2n tx)owns pre h E Covered)as C.
pose proof Bounds as(_&_&BA&_).
destruct Byte as[IsCopy|Byte].
{ subst op.
destruct Bank as(e&d&rest&rt&st& ((Act&_) &_) &_&_&_&_&Buf&_).
pose proof(proj1(proj1 X))as Act0;unfold YF in Act,Act0;rewrite Act0 in Act;injection Act as<-.
assert(Bf:Yad h ev)by(change(Yad(Yj h)ev);now rewrite E).
assert(Cp:YeD h).
{ intros child A;change(YzO(memory(Yj h))child=true);rewrite Frame.
apply(Copy eq_refl);change(YF(Yj h)child)in A;now rewrite Frame in A. }
pose proof(proj1(proj1 Gh))as(hp&os&fs&wm&Ptr&_&Max&BT&TF&FM&MF&Fh&_).
pose proof Bounds as(_&_&_&AT&_).
assert(Order:Yaj bs tx)by(split;[apply Yk3|];lia).
destruct(ordinary_copy_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds Order ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At)))Room Base eq_refl Cp Bf(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles))Body Good Low(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh)))Gh))as((_&Stack) &Post).
exact(conj Stack Post). }
assert(Kind:Yh(YuP op)=Yh guestFn_op_balance \/Yh(YuP op)=Yh guestFn_op_extcodehash \/Yh(YuP op)=Yh guestFn_op_extcodesize)by(destruct Byte as[->|[->| ->]];[left|right;left|right;right];reflexivity).
destruct(ordinary_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At)))Room Base Kind(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles))Body Good Low(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh)))Gh))as((_&Stack) &Post).
exact(conj Stack Post).
Qed.
End QceI.
Module QceJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa3 QaH Qbu QJ Qab Qn6 QN Qi4 QjV Qim Qcp Qdl QaR.
Open Scope N_scope.
Import HostMemory.
Import QceI QaG QhK QkD Qk4 QhV QbJ Qbp.
Local Opaque evaluate Yi guestAst.
  Lemma Yikw(start head pre:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf dir msg fence first owns(Live:state 64 HostMemory.HostMemory->Prop):Qbp.driver_prefix head pre ->Live pre ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live pre ->Yjv head msg owns ->Y7 pre bs tx msg fence first owns ->YfH dir(w2n arr+128) (w2n tx)owns pre -> (Yav pre/\forall ev,YF pre ev ->YcA bs tx msg fence first pre ev) /\ ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns.
Proof.
intros Prefix LiveHere(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal)Query Rt Covered.
destruct(Journal Prefix LiveHere pre eq_refl)as(_&_&_&_& (e&r&aa&ak&_&_&_&Links) &Core&Caller&_).
pose proof Links as((EvA&CurA&_) &T&_).
pose proof(proj1 X)as(Ev&Cur&_).
unfold YF in EvA,Ev;rewrite Ev in EvA;injection EvA as<-.
rewrite Cur in CurA;injection CurA as<-.
assert(Chain:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
split.
- split;[exact Caller|].
intros child H;unfold YF in H;rewrite Ev in H;injection H as<-.
destruct(classic(YtC pre ev rec tail))as[Saved|Fresh].
+exact(Yuz pre bs tx msg fence first ev rec tail Chain Keys Saved).
+exact(YuM head pre bs tx msg fence first ev owns Query Rt(YuQ head bs msg pre ev rec tail(proj1 Targets)Chain Fresh)).
- split;[exact Caller|split;[exact Covered|]].
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(proj1(Ygt start pre bs tx msg fence first Full Pack Owned))as AllRes.
exists root,stack,ev,rec,tail,l,aa,ak.
exact(conj Nest(conj(conj Xi(conj(proj2 AllRes ev rec tail Chain)(fun _ _=>eq_refl))) (conj Links(Ygw pre _ _ _ _ _ _ _ _ _ _ _ _ T Core)))).
Qed.
End QceJ.
Module QceK.
Import QcVe Q5b Qlp Qcco Qdl Qccy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QfL QeJ Qas QaF FrameIterationWork Qa3 QaP QaH Qbu QhV Qb4 QJ Qab Qcd6 Qlj QhK QgQ QcG QN Qat QG Qa2 Qcp.
Import BBCopy.
Import Qcd8 Qlp QoX Qdl Qim Qi4 QaD QaR Qap Qp7 QcdE Qp6 QcdD Qai QcbL QhO QdN Qq1 QoF QqG Qoz QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD QeJ Qas QaF FrameIterationWork Qa3 QaP QaH Qai Qb4 QJ Qqt QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qim Qi4 QcG QaR QN QG Qa2 Qcp.
Import QpX Qo7 Qn4 QcJ QfI QqC Qn8 QgZ Qbp QT QaJ QnK Qoi QoJ Qq6 QiV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcdB Qp5 QcbL QG Qap Qab QcK.
Import SourceSemantics.
Import QcdF QbZ Qx9 QcbK QcUo QcSB QoX Qn6 Qpn Qbu Qlp QcPo.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcVg QcbM Qcm Qao Qay QkJ QbS Qam.
Definition Yikx(head pre a b:S)lower:=exists pc,let y:=Yku(dec_clock pre)b pc in evaluate(YR,dec_clock pre)=(None,y) /\Yam Yap y=true/\ lower+1<=clock y/\a=Ybp(YaZ(dec_clock pre))pc/\ eval(dec_clock pre)(Ybc(strlit "ev")0)=Some pc/\ forall j,~YbS(dec_clock pre)y j.
Lemma Yiky input ctxt s0 k lower(head pre a b:S)bs pl rows n bo arr tx log buf msg fence first owns(Live:S->Prop) (op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yjv head msg owns ->Y1F start(lower+1) -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->Qbp.driver_prefix head pre ->Yam Yap pre=true ->Yikx head pre a b lower ->Live pre ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live pre ->Yim bs pl rows n bo arr tx log buf msg fence first pre ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) -> ~Ye6 a op ->List.In(w2n op)Yf2 ->List.In(w2n op)Ypd ->Y7 pre bs tx msg fence first owns ->Y7 b bs tx msg fence first owns ->Yav b ->YiVE a b bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Init U P Query Launch Base Prefix On(pc&Iter&Again&High& -> &Pc&NC)AtHead Head Storage Site Fetch Run No Writer Byte Pre Post Links.
set(y:=Yku(dec_clock pre)b pc)in*.
destruct(Yaz YA YR(dec_clock pre))as(j&W).
set(R:=fun x:S=>Y7 x bs tx msg fence first owns/\Yav x).
assert(Tables:forall x,R x ->Y7 x bs tx msg fence first owns/\ Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yav x).
{ intros x(T&L);exact(conj T(conj(YeA x bs tx msg fence first _ _ T Base)L)). }
destruct Head as(Bank&Packet&Targets&Journal).
destruct(Journal Prefix AtHead pre eq_refl)as(_&_&_&_&_&_&Caller&_).
assert(Old:YsA start bs pl rows n bo arr tx log buf msg fence first pre).
{ destruct Packet as(F&B&O&Order);exact(conj F(conj B(conj O(conj Order Storage)))). }
assert(H:YhM start head bs pl rows n bo arr tx log buf msg fence first R pre).
{ exact(conj Bank(conj Packet(conj Targets(fun p _=>Journal p AtHead)))). }
assert(Final:R y)by(exact(conj(Ya0 b y bs tx msg fence first eq_refl owns Post) (Ycc b y eq_refl Links))).
exact(proj2(proj2(YiWh input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns R D Init U P Query Tables Launch pre y j Prefix On Iter Again High W(conj Pre Caller)Final Old H pc b op(NC j)Pc Site Fetch Run eq_refl No Writer Byte))).
Qed.
End QceK.
Module QceL.
Import Qe5 QeJ Qb4 Q1K QfL QT QaR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdN BBCopy Qp2 QbZ QZ Qgp QdM QaF QbJ QbD QQ Qbu Qac QCW QJ Qab QcKu Q5b Qk4 QIa QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qp2 QcE QcK Qap Qe9 QcdC QcbL.
Import lemmas.
Import asm.
Import list.
Import extra.
Import QcdD QcPo Qx9 QfJ QcUj Qml Qju QeK QAm Qlj QcG Qas Qaz Qau Qcdx Qcp.
Import ListNotations.
Definition ordinary_log_entry(start pre:S)bs tx msg fence first dir:=Yav pre/\Yv2 start pre/\YtB pre msg/\ Ytn pre bs tx msg fence first/\YZ pre/\ YAP pre dir(w2n tx) /\ forall ev rec tail,YaC pre ev rec tail ->Y3R msg pre((ev,rec)::tail).
Theorem ordinary_log_dispatch(start pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (op:word 8)lower:mapped start ->reached QG.entry_call start Yz a ->List.In(w2n op)Yoi ->Yj a=Yj pre ->Yb4 start pre ->ordinary_log_entry start pre bs tx msg fence first dir ->YeD a ->Ycs a ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n(YE bs) ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in G a ->G b.
Proof.
intros M Site In Same Bank(Links&Full&Floor&Own&Arena&Limit&Gap)Copy Stack Owned Room Bound Fetch Call Cut G(Reg& (world&item&Loc&Placed&Cache&Journal&Group) & (u&q&more&bytes&Region&MsgGap&Packet&Size&Work&Place&L&Away&Clear&Tables)).
destruct(live_cache_unique a world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)Yf2)by(destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto).
assert(Transfer:forall wide:word 64->N->Prop,wide packet(w2n stop-w2n packet) ->Y7 a bs tx msg fence first wide ->YbK b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros wide P T.
pose proof(YikA start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide op lower M Site In Same Bank Full Floor Own Arena Copy Limit)as Handler.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower Ma Writer Handler)as Leaf.
exact(proj1(proj1(YiGp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a b op lower Fetch Ma P Room Leaf Call Cut(conj(conj(conj T(proj2 Reg))(Ycc pre a Same Links))Stack)))). }
assert(Move:forall X,Y7 a bs tx msg fence first X ->Y7 b bs tx msg fence first X).
{ intros X T;pose proof(Yi6 a bs tx msg fence first owns X(proj1 Reg)T)as Both.
exact(YeA b bs tx msg fence first X _(proj1(Transfer _(or_introl Owned)Both))(fun p k H=>or_intror H)). }
split;[exact(Transfer owns Owned(proj1 Reg))|].
assert(Key:YfZO world item bs/\w2n world+40<=w2n bs).
{ pose proof Cache as(top&_&_&_&_&_& (_&Tab) &_&Fit&_).
pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child&Slot&End&_).
unfold Yl in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
split;[|lia].
intros p len[(-> & ->)|Seg];unfold YU;[lia|].
destruct(Loc p len Seg)as([Low|High] &_);lia. }
destruct Key as(Apart&Small).
assert(Prefix:YbV a world item(YE bs)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ refine(YRo a world item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros p len R;specialize(Apart p len R);unfold YU in*;lia. }
destruct Bank as(ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_).
assert(Chain:YaC pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Inv) &_).
pose proof(proj2(Ygt start pre bs tx msg fence first Full Floor Own)ev rec tail Chain ev rec(or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Ia:xinv ev rec tail l a)by(change(xinv ev rec tail l(Yj a));now rewrite Same).
assert(Ba:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Same).
assert(Aa:YZ a)by(change(YZ(Yj a));now rewrite Same).
assert(Ga:Y3R msg a((ev,rec)::tail)).
{ change(Y3R msg(Yj a) ((ev,rec)::tail));rewrite Same;exact(Gap ev rec tail Chain). }
destruct(YiTe start a b root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first world item(YE bs)M Site Range Fetch Nest Ia Ba Aa Copy(Yta pre a bs tx msg fence first ev Same Res)Ga Small Loc Prefix Placed Call)as(Pl&Li).
split.
- exists world,item;exact(conj Loc(conj Pl(conj Li(conj Journal(Move _ Group))))).
- exists world,item,more,bytes;exact(conj Region(conj MsgGap(conj Packet(conj Size(conj Work(conj Pl(conj Li(conj Away(conj Clear(Move _ Tables)))))))))).
Qed.
End QceL.
Module QceM.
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
Import QaD QZ QT Q9Y QU Qaa QaE QiN QQ Qac QJ Qab Qb3h Qm5 QlH Qs2 Qb0k QaJ QaR QN Qau Qat QaT Qae QbE Qa0 Qad Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
  Definition Yikz {F}(s:state 64 F)bs tx(log:word 64)msg fence first addr:=exists owns b len,Y7 s bs tx msg fence first owns/\ owns b len/\((w2n addr+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n addr) /\ ~(w2n log<=w2n addr<w2n log+YP)) /\YD b len addr.
Lemma Yil0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->YUo s t hp stop log ->Yikz s bs tx log msg fence first addr ->Yikz t bs tx log msg fence first addr/\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W(owns&b&len&Rt&O&L&Cell).
pose proof(YrV s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists(fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+exact(YZm s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After(or_intror Reg)Bs Ts Dom Byte(fun a K A=>W a(or_introl K)A)).
+exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h&_&_&_&H&_&_&_&Gap&Fm&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold YD in Cell;apply W;[left;lia|].
exact(proj2 L).
Qed.
Lemma Yil1 {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:Yikz s bs tx log msg fence first addr ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->memory t addr=memory s addr.
Proof.
intros(owns&base&len&R&Own&Above&Cell)Member Field M T Body.
pose proof R as(hp&old&fresh&warm&Hp&_&Hi&_&_&_&_&_&_&_&_&Tx&_&Group&_&Bounds).
destruct(Ybv s tx tx_rows fresh spec Tx Member)as(pre&row&post&Rows&Binding).
pose proof Binding as((_&Actual) &_&_).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready&Apart).
destruct(Bounds _ _ Own)as(Lo&Size&End).
destruct Body as[(key&value&K&V&Run)|Run].
- exact(Ylk s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End(proj1(YfV _ _)Apart _ _ Own)Cell).
- apply(Ywu s t row hp ret Ready(proj1 M)T Run).
intros(x&k&Seg&C);pose proof(Apart _ _ x k Own Seg);unfold YD,YU in*;lia.
Qed.
Lemma Yil2 {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr(Map:mapped start) (Layout:Yak s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yikz s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YEM root start s t hp log tab key value ret Ms Ptr Hi ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)as(en&last&v&stop&count&At&Eval&End&_&Te&Ke&V&Al&Span&_&Names&Domain&Byte&Frame).
assert(Stop:Yn en stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(Yil0 s en bs pl rows n bo arr tx log builder msg fence first hp stop addr Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)Domain Byte Frame Item)as(Next&Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
assert(Slot:Yl en tx(record_offset spec)=Word tab).
{ rewrite<-Field;unfold Yl;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yj t)addr=memory s addr);rewrite End.
exact(eq_trans(Yil1 en last bs tx log msg fence first spec tab v addr Next Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))Keep).
Qed.
Lemma Yil3 {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr(Map:mapped start) (Layout:Yak s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ))) (Member:List.In spec tx_rows) (Field:Yl s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yikz s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(YebS root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&_&hp&top&Ptr&Stop&Al&Span&Bs&Ts&Dom&Byte&Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(Yj t)addr=memory s addr);rewrite End.
destruct(Yil0 s en bs pl rows n bo arr tx log builder msg fence first hp top addr Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next&Keep).
exact(eq_trans(Yil1 en last bs tx log msg fence first spec tab v addr Next Member(eq_trans(Old _(transaction_field_fits spec Member))Field) (path_mapped _ _ _ _ Map Seen)Table(or_intror Eval))Keep).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import alignment.
Import QaD Qio Qbt Qbf QaB QbZ QbIo QbFi QeS QT Q9Y Qyx QbIN Qeu FirstDirectRows QME Qwr QwW QD2 Qap QnC QgJ QaE QaV QQ Qba Qf2 Qax Qzh QdF QJV Qk2 Qaq QJ Qab QcKJ QaJ QaR QN Qau QzW SiteTracker Qaz Qbz QaT Qae QaA QanS Qad.
Import QC5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Local Example journal_parameters:sget(Qk2.params(strlit "jset"))(strlit "key")=Some One/\ sget(Qk2.params(strlit "jset"))(strlit "value")=Some One/\ sget(Qk2.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yil4 {F}(x y:state 64 F)bs tx log msg fence first addr:Yj y=Yj x ->Yikz x bs tx log msg fence first addr ->Yikz y bs tx log msg fence first addr.
Proof.
intros Eq(owns&b&n&R&Rest).
exists owns,b,n;exact(conj(Ya0 x y bs tx msg fence first Eq owns R)Rest).
Qed.
Theorem Yil5 {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:YeVy u args bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->Yikz u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run Item.
destruct(YeVt u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(QzW.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(YgW u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QME.YeVv)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(Yil2 _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run(Yil4 u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QME.YeVw)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(Yil3 _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run(Yil4 u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem Yil6 {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->sok(params(strlit "set_transient_storage"))e ->lreach(Yh guestFn_set_transient_storage)e q u ->YJ q g args ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yah r ->Yikz u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(YeW0 e u q g args bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeU g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcD u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)as(ret& ->).
exact(Yil5 u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr Owner Before After Kind Enter Run Item).
Qed.
Definition Yil7 {F}(e:state 64 F)bs tx log msg fence first addr:=forall u t g args ret,lreach YAC e(panLang.Call(Some(None,None))g args)u ->g=strlit "jset" \/g=strlit "jdel" ->evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->Yikz u bs tx log msg fence first addr ->memory t addr=memory u addr.
Lemma Yil8 {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->sok(params(strlit "set_transient_storage"))e ->Yil7 e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbP _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y2O _ _ _ _ _ Call))). }
exact(Yil6 e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I Item).
Qed.
Theorem Yil9 {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped e ->Yak e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->sok(params(strlit "set_transient_storage"))e ->evaluate(YAC,e)=(Some(panSem.Return ret),t) ->Yikz e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(Yil8 e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
destruct Item as(owns&base&len&Rt&O&High&Cell).
pose proof Rt as(hh&_&_&_&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bnd).
assert(E:hh=h)by(unfold Yn in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold YD in Cell;lia. }
assert(Fit:w2n(YE bs)+52<=scratchStart)by(destruct Order;change scratchStart with 2952790016;rewrite YGa in Hi;lia).
cbn[YAC Yh guestFn_set_transient_storage body]in Run.
destruct(Yxm YAC e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(QgJ.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVz)as ->.
destruct(YjU(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Ydb _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(proj1 High)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&Be2&_).
pose proof(YrV e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k).
assert(R2:Y7 x2 bs tx msg fence first wide).
{ refine(Yff7 e x2 bs tx msg fence first wide Both _(proj1 Order)(proj2 Order)_ _ _ _).
- right;left;apply Qio.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:Yikz x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite<-Same.
destruct(YfhA _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(Ydb _ _ _ _ C Ln)as C2.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yed _ _ _ _ _ _ _ _ Yey D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(Yd8(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaG(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(YeTd _ _ _ _ E5)as(_&G5&_&Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Ypo in D.
injection D as<-;injection E as<-;apply YeLJ;[lia|].
change(w2n h+8*4<dimword 64);rewrite YGa in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4' &_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:Y7 x5 bs tx msg fence first wide).
{ refine(YHm x2 x5 bs tx msg fence first h(Yac h(n2w 32))wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold Yn;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold Yac;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:Yikz x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest Item5)(Keep a(Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem YilA {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->lreach(Yh guestFn_op_tstore)h p y ->YJ p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yah r ->Yikz y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(YeW8 h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Ydb _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeU(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(QzW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeW9)as ->.
exact(Yil9 _ t bs pl rows n bo arr tx log builder msg fence first ret addr Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run(Yil4 y(set_locals ls(dec_clock y))bs tx log msg fence first addr eq_refl Item)).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD QbFw QT QCJ QD2 Qaa Qap QpM QQ Qkm Qaq QJ QcKJ QjJ QN SiteTracker Qae.
Import QC5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Theorem YilB {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->lreach(Yh guestFn_op_tstore)h p y ->YJ p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->w2n kb+32<=w2n bs ->Yikz h bs tx log msg fence first addr ->Yikz y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit(owns&base&len&R&Item&Floor&Cell).
pose proof(proj1 M)as C;pose proof(Yuu ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->YDg ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S&_)Q;subst a;rewrite Yq in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[Yh guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[YJ]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply YdW in L;destruct L as[[E0 _]|[L|(x1&E1&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1&G1&D1&B1&C1&_).
assert(C1':code x1=Yi)by(rewrite C1;exact C).
apply Yfy in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Run2&_&_&L)];[nc E0 Hc|].
destruct(YeW5 x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2&D2&B2&C2&M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=Yi)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply Yfy in L;destruct L as[[E0 _]|(b3&ls3&rt3&v3&z3&En3&Run3&_&_&L)];[nc E0 Hc|].
destruct(YeW5 x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3&D3&B3&C3&M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=Yi)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply YdW in L;destruct L as[[E0 _]|[L|(x4&E4&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeW3 x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4&D4&B4&C4&L4&M4).
assert(Cx4:code x4=Yi)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply Ymr in L;destruct L as[[E0 _]|(v5&Ev5&_&L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply YdW in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeW7 x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6&D6&B6&C6&L6&M6).
assert(Cx6:code x6=Yi)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply Ymr in L;destruct L as[[E0 _]|(v7&_&_&L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply YdW in L;destruct L as[[E0 _]|[L|(x8&_&L)]];[nc E0 Hc| |exfalso;refine(Yjh _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
refine(YfZx h x7 bs tx msg fence first owns _(w2n bs)R Tables Prefix(N.le_refl _)_ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top&_&_&_&H&_&Cap&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:YDg ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite(M6 a(proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a(Off 64 a ltac:(lia)Side)(Off 184 a ltac:(lia)Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia)Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia)Side)).
rewrite M1;reflexivity.
Qed.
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
Import Parameters.
Import Qfa Qbf Qtq QbO7 QbIn QbIq QbIp QT Qgp Qb1 QD2 Qap QFc QaE QaV Qfp QsI QQ Qba Qbu Qzo Qbc Qac QJ Qaj QcKJ QP3 QQz QcSE QcSF Qfz QaJ QN Qau SiteTracker QG Qkh Qaz Qbz Qad.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Theorem YilC {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->scratchStart<=w2n rec ->YaE h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->w2n kb+32<=w2n bs ->w2n kb+32<=w2n addr ->Yna ev rec addr ->cellP h ev rec addr(memory h addr) ->Yikz h bs tx log msg fence first addr ->cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Past Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp&_&_&_&_&_&_&BT&TF&FM&Top&FitM&_).
assert(Bounds:w2n kb+32<=w2n addr/\w2n addr+8<=scratchStart).
{ destruct Mode as(owns&base&len& (top&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold YD in Cell;lia. }
destruct Bounds as(AfterMsg&LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(Y1j(Yh guestFn_op_tstore)h P Move YLJ _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YLJ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytz;intros x b ls rt o z At Current En Body Flow.
exact(YD9 _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)) (Yb3 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(Yxe guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YKu x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(Y1d z ev rec _ _ LowWord Stack(eq_trans(Words addr(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(YfhC h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YKu x z ev rec Fr Gap(Yfh8 x z args b ls rt o(Ydb _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
exact(Y1d z ev rec _ _ LowWord Stack(eq_trans(YilA h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow(YilB h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.
End QceM.
Module QceN.
Import QceE BBCopy.
Import QfL QT.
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
Import Qdl QC0 QeY Qb1 QaF Qap Qfp QQ QbF Qbc Qac Qw7 QWL QJ Qaj QP3 QQz QY QaR QN Qau QYd QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaD Qb3 Qas QcG Qcp QcZt Qlj Qaz QeK Qct Qdv Qab Qb1.
Import QcdU QcbK.
Import QcE Qbu QceF QceG QJ8.
Import QceH.
Import QceM QcdB QcKE Qcdx Qag QKZ QKm Qzs Qyf QhH QbZ QaJ Qau Qhr QD2 QsI Qkh Qx9.
Import Parameters.
Theorem ordinary_tstore_dispatch input ctxt s0 k lower(pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->YbC a log -> (forall p len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->Yj a=Yj pre ->Yav pre ->Yb4 start pre ->eval a Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in G a ->G b.
Proof.
intros D start M0 Site Bounds KeyGap Names Base Room Equal Links(ev&rec&tail&root&stack&X&Nest&_)Fetch Call Cut G Ga.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS pre ev rec X)as Floor.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(proj1(proj1 Ga))as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yhm input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hi).
rewrite Bs in B;injection B as<-.
destruct(Ykt input ctxt s0 k a _ _ D Site(reached_root _ _))as(bs0&B&K0).
rewrite Bs in B;injection B as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In 93 YDf)by(cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room a b ev rec 93 _ _(YIc 93 Simple)(YIb 93 Simple)Fetch M Fr Gap Floor _ Call Cut Ga).
intros h y r At Frame Body Good Tick(Reg&Cold&Cache).
change(reached Yz a(Yh guestFn_op_tstore)h)in At.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Hit.
pose proof(eq_trans Frame Equal)as E.
pose proof(Ycc pre h E Links)as L.
pose proof(YeG pre h ev rec(f_equal(@Yx _)E)X)as St.
assert(Gl:globals h=globals a)by exact(f_equal(@globals _ _)Frame).
assert(J:YbC h log)by(unfold YbC;rewrite Gl;exact Names).
rewrite<-Gl in Key,K0.
assert(Keep:forall more,Y7 h bs tx msg fence first more ->YbK y bs pl rows n bo arr tx log buf ws dir floor msg fence first more packet(w2n stop-w2n packet) /\Ya9 y ev rec).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(Yi6 h bs tx msg fence first owns more(proj1 Reg)T)as All.
destruct(Yik5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun p l Q=>or_introl(Base p l Q))Room Bounds start h y ev rec kb r M0 Hit Fr Gap Key Lo Hi KeyGap J K0 Order(proj1 St)(conj(conj All(proj2 Reg))L)Body Good)as(((Rw&Cat) &_) &End).
exact(conj(conj(YeA y bs tx msg fence first more wide Rw(fun p l H=>or_intror H))Cat)End). }
destruct(Keep owns(proj1 Reg))as(R&End);split;[exact End|split;[exact R|]].
assert(Msg:Yak h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(YeA h bs tx msg fence first _ owns(proj1 Reg) (fun p len A=>Base p len(or_introl A)))).
pose proof(YRM h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb Lo Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Msg Apart))as Ready.
pose proof Bounds as(BL&LB&BA&AT&_).
pose proof(proj1 Order)as BK.
change(w2n hp<=scratchStart)in Top.
assert(W:forall addr,w2n kb+32<=w2n addr ->Yikz h bs tx log msg fence first addr ->memory y addr=memory h addr).
{ intros addr Past Mode.
assert(Small:w2n addr+8<=scratchStart).
{ destruct Mode as(more&p&len& (top&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bound) &O&_&Cell).
pose proof(proj2(proj2(Bound p len O)))as Limit;change(w2n top<=scratchStart)in Lim;unfold YD in Cell;lia. }
destruct(YYo h ev rec addr Fr Gap St Small)as(Clear&_&Live).
exact(proj2(proj2(YilC h y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec kb r addr(path_mapped _ _ _ _ M0 Hit)Ready(proj1(proj1 St))Fr Gap Key ltac:(lia)BL ltac:(lia) (proj1 J)(proj2 J)K0 Order Floor St Body Good ltac:(lia)Past Clear Live Mode))). }
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes start h y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_op_tstore,h) (proj1(path_mapped _ _ _ _ M0 Hit))eq_refl _ _ Body) (fun more T=>proj1(proj1(Keep more T)))_ _ Cold Cache).
- intros more T p len addr O High Cell;pose proof(proj1 Cell).
apply W;[lia|exists more,p,len;split;[exact T|split;[exact O|split;[split;[right;lia|lia]|exact Cell]]]].
- intros world Name _ addr From To.
rewrite Gl in Name,Key.
pose proof(proj2(Yhzg input ctxt s0 k a world kb D Site Name Key)).
apply W;[lia|exists owns,(n2w 88),(w2n bs+80-88);split;[exact(proj1 Reg)|split]].
+apply Base;left;left;left;right;right;right;right;right;auto.
+unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QceN.
Module QceO.
Import QaG QfL QT.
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
Import Qdl QC0 QeY Qb1 Qan QaF Qap Qfp QQ QbF Qbc Qw7 QWL Qai QJ QQz QY QN QYd QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qzq QaD Qb3 Qas QcG Qcp QdZ QcZt Qlj Qaz QeK Qdv Qab Qb1.
Import QcdU Qx9 QcbK.
Import QcE Qbu QceF QceG QTe QJ8.
Theorem ordinary_self_dispatch input ctxt s0 k lower(pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg0 start Yz a ->mapped a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n bo -> (forall p len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->Yb4 start pre ->Yj a=Yj pre ->Yav pre ->(forall ev,YF pre ev ->YcA bs tx msg fence first pre ev) ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in G a ->G b.
Proof.
intros D start U P(out&Init&Reach)M Nib Sponge Pl Bounds Key Base Room(ev&rec&tail&root&stack&X&Nest&_)Equal Links Target Fetch Call Time G Ga.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room a b ev rec 71 _ _(YIc 71(or_introl eq_refl))(YIb 71(or_introl eq_refl))Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
assert(St:YaE h ev rec)by(change(YaE(Yj h)ev rec);now rewrite E).
pose proof(Ycc pre h E Links)as L.
pose proof Bounds as(_&_&BA&End&_).
assert(K:w2n(YE bs)+59<=w2n tx)by lia.
pose proof(Yu6 h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YeA h bs tx msg fence first _ owns(proj1(proj1 Gh))(fun p len R=>Base p len(or_introl R)))L K)as Ix.
destruct(ordinary_selfbalance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Base Room input ctxt s0 k lower h y ev rec r D U P(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At)))Nib Sponge Pl Bounds K St Fr Gap Ix(Yfh bs tx msg fence first pre h ev E(Target ev(proj1(proj1 X)))) (conj L Gh)Body Good Low)as(Stack&_&Post).
exact(conj(proj1 Stack)Post).
Qed.
End QceO.
Module QceP.
Import Qcdo Qcdu Qcb1 Qhr.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaD Qas Q9Y Qdv Qaw Qb3 Qan Qah QQ Qai Qek QJ Qzq QN QG Qaz QdZ QWu QcXB QcXA QcG Qau QT Qac.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qcdx QcdV Qx9 Qcdy Qhr Qag QY Qab.
Import finite_map.
Import HostMemory.
Theorem ordinary_code_from_inputs input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->YbC en log ->Yg0 start(Yh guestFn_create_finish)en ->reached QG.entry_call start(Yh guestFn_create_finish)en ->w2n msg+176<=w2n packet ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop protected en.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut Links Live.
destruct Live as(Reg&Cold&Cache).
assert(J:YY1(Yh guestFn_create_finish))by(split;reflexivity).
pose proof(YHW input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut(conj Reg Links))as(New&_).
split;[exact New|].
destruct(history_publication_heap input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut Reg Links)as(Frame&Upper).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Mx.
refine(cache_after_reserved_writes start x y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yao _ _(proj1 ws_pointer_after_init)(Yh guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)Frame Upper _ Cold Cache).
intros world _(Front&_&_&nib&K&Bound)a Lo Hi.
assert(Order:Ybe start a).
{ intros q Q;rewrite K in Q;injection Q as<-;lia. }
destruct Target as(key&region&Address&Tgt&Size&Cover).
set(wide:=fun b size=>protected b size \/region b size).
pose proof(YrV x bs tx msg fence first protected region(proj1 Reg)Tgt)as Tables.
assert(Query:Ycg 20 wide key).
{ split;[exact Size|intros c W;destruct(Cover c W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Base:forall b l,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)by(intros b l H;left;apply Protect;exact H).
assert(Prefix:wide(n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;auto).
assert(Cell:YD(n2w 88)(w2n bs+80-88)a).
{ unfold YD;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
refine(YiZ5 _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide start a M(Yaa _ _ _ D)Root Prefix(Base _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (ex_intro _ _(ex_intro _ _(conj Prefix Cell)))_ x y hp len rv At(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables(proj2 Reg))Links)).
refine(Yike _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide a(path_mapped _ _ _ _ M Root)Base Geo Names J Room _ _ Prefix Hi Cell _).
exact(Yikm input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P Nib Sponge Bl Arr Floor Base KeyEnd Geo Names J Origin Root Room _ _ a Prefix Cell Hi ltac:(lia)Order).
Qed.
End QceP.
Module QceQ.
Import Qwr QZ QbR QbW6 Qf3 Qgn.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QtD QaD QbV Qb5 Qas QeH Qag Qb4u Qdv QeB QaF QeR QQ Qac Qb4 QJ QcG QazI Qw2 Qbh QaJ QN Qau QG Qae.
Open Scope N_scope.
Import Qx9 Qcb1 QAm QcSX QfY QcE Qbp Qai Qhr QY Qab QaH Qa3 Qad.
Local Opaque evaluate Yi guestAst.
  Lemma ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s -> (forall world hp,Ya1 start world ->Yn s hp ->w2n hp<=w2n Yy -> (forall key,List.In key Yjt ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->YbW bs tx log bo arr floor ->let Live:=Qx9.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub(BLg&LBo&BoArr&TxEnd&Low)Live(Reg&Cold&Cache).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YIA s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
pose proof Cache as(world&item&owner&size&_&_&_&_&Work&Place&CLive&_).
pose proof CLive as(h&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
pose proof Place as(lo&hi&_&tab&_&_&_&_&Eq&Limit0&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
destruct(Frame world hp Work H Max)as(Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yao _ _(proj1 ws_pointer_after_init)(Yz,s)(proj1 M)eq_refl _ _ Call)as Ws.
destruct(packet_interval start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet owns world H Stop Al(conj(N.le_refl _)Max)Dom Byte(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Ws Name(fun a Bound End=>W a ltac:(lia)End)G Cold Cache)as(GroupT&ColdT&CacheT).
split;[split;[exact GroupT|]|exact(conj ColdT CacheT)].
assert(RowWords:forall items,Ydn s hp owns items ->forall a,Yi1 bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YD in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yerk s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
destruct Ready as(Base&_&Str&Ready0).
pose proof(YcE s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
refine(Yere s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)hp hp old fresh warm M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(Yon _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Ywb s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YD in C;apply W;lia.
+intros ix IxName Ready Start b len Seg a C.
pose proof(Ydw s hp ix b len Ready Seg).
unfold YD in C;apply W;lia.
Qed.
Lemma ordinary_memory_dispatch input ctxt s0 k head pre s t lower v bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->reached driver head Yz s ->Qbp.driver_prefix head pre ->lower+1<=clock pre ->Yj s=Yj pre ->Yb4 start pre ->Ycs s ->Ynd s v ->eval s Yar=Some(ValWord(n2w v)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->YbW bs tx log bo arr floor ->let Live:=Qx9.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in Live s ->Live t.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank Stack Kind Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop D M(reached_trans _ _ _ _ _ _ Root At)_ Call Sub Bounds R).
intros world hp(Front&_)H Lim.
destruct(YiNF input ctxt s0 k head pre s t lower v hp D M U P Root At Prefix Cut Eq Bank H Lim Stack Kind Fetch Call)as(_&Keys&W).
split;[exact Keys|intros;apply W;lia].
Qed.
Lemma ordinary_arithmetic_dispatch input ctxt s0 k s t op bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->Ycs s ->Ylf op ->eval s Yar=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->YbW bs tx log bo arr floor ->let Live:=Qx9.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in Live s ->Live t.
Proof.
intros D start M Site Stack Ar Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop D M Site _ Call Sub Bounds R).
intros world hp(_&_& (digits&Ptr&Bound) &_)H Lim.
assert(Dig:Yis start world).
{ intros q Q;assert(q=digits)by exact(Ydo _ digits q Ptr Q);subst q;exact Bound. }
destruct(YgKP input ctxt s0 k s t op world D M Site Ar Fetch Call Dig Stack)as(_&Keys&_&_&W).
split;[exact Keys|intros;apply W;change(w2n hp<=scratchStart)in Lim;lia].
Qed.
End QceQ.
Module QceR.
Import Qe5 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QiN QQ Qac Qab QJ QN Qau Qae.
Open Scope N_scope.
Import Qa9 QaR QaT.
Import QcG QbOs QcZw Qas QaD Qwr.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat QcD QAm QnY Qhe.
Import Parameters.
Import Qcdh QcDi QbZ QkM.
Import Q1E QbW1 QcPk Qdv QaF Qx9 Qhr Qag Qb4 QbV QG.
Local Opaque evaluate Yi.
Lemma ordinary_blockhash start(s t:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first(other:word 64->N->Prop)packet stop:mapped start ->reached QG.entry_call start Yz s ->Ycs s ->eval s Yar=Some(ValWord(n2w 64)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->YbW bs tx log bo arr floor ->let Live:=Qx9.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in Live s ->Live t.
Proof.
intros M0 Site(ev&rec&Fr&Small&Space&Stack)Fetch Call Sub Geo Live((More&Cat) & (world&item&Gaps&Place&Cache&Journal&Group) & (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgKF start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Small Space Stack Bs ltac:(lia)Call)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->Y7 s bs tx msg fence first X ->YbK t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)).
{ intros X Covered R.
exact(YiGb s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)M(conj R Cat) (fun b len B=>Covered _ _(Sub b len B))Geo Keys Dom Byte W). }
split;[exact(Transfer other(fun _ _ O=>O)More)|].
assert(Frame:forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X).
{ intros X RT.
pose proof(Yi6 s bs tx msg fence first other X More RT)as Both.
exact(Yen t bs tx msg fence first _ X(fun _ _ O=>or_intror O) (proj1(Transfer _(fun _ _ O=>or_introl O)Both))). }
pose proof Cache as(h&Ptr&_&_&Low&Old).
pose proof(Ydo s hp h H Ptr)as ->.
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Room&_).
pose proof Old as(_& (_&Slot) &_&Fit&Ready).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:Ycm t world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Fit).
intros;apply W;unfold YR2;lia. }
assert(New:Yay t world item).
{ assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yao _ _(proj1 ws_pointer_after_init)(Yz,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low(Yjd s t hp hp world item Old(N.le_refl _)Ws Dom Byte _))))).
intros b len a Reg C;unfold YD in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold YR2;lia.
- pose proof(Ydw s hp item b len Ready Seg).
pose proof(Gap b len Seg);destruct Geo as(Bl&Lb&Ba&_).
apply W;unfold YR2;lia. }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End QceR.
Module QceS.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QtD QaD Qio QbV QfK Qb5 Qas QeH Qag Qb4u Qdv QeB QaF Qa6 QazD Qyf QeR QQ Qac Qb4 QJ QcG QazI Qw2 QWs Qbh QaJ QN Qau QG Qaz Qbz QgP Qae QbEZ.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Qe5 Qb5 QeB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QiN QeR QQ Qac Qab QJ QaJ QN Qau Qae.
Open Scope N_scope.
Import Qbh Qa9 QaR QaT.
Import QazI QcG QbOs QcZw Qas QaD Qwr.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qat QcD QAm QnY Qhe.
Import Parameters.
Import Qcdh QcDi QbZ QkM.
Import Q1E Qdv QaF Qx9 Qhr Qag Qb4 QbV QG.
Local Opaque evaluate Yi.
Import QcKE.
Theorem ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s -> (forall hp,Yn s hp ->w2n hp<=scratchStart ->Ycs s ->Ycs t/\ (forall key,List.In key Yjt ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->YbK s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->Ycs s ->YbK t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros D start M0 Site Frame Call Sub End(_&_&_&TxEnd&Low)Reg Stack.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YIA s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(YE bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply Yk3;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
assert(RowWords:forall items,Ydn s hp owns items ->forall a,Yi1 bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YD in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yerk s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold YU in Far.
destruct Ready as(Base&_&Str&Ready0).
pose proof(YcE s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(YBr s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yere s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yag false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(Yon _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Ywb s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YD in C;apply W;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Ydw s hp ix b len Ready Seg).
unfold YD in C;apply W;lia.
Qed.
Lemma ordinary_tload input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first(other:word 64->N->Prop)packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->Ycs s ->eval s Yar=Some(ValWord(n2w 92)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->w2n(YE bs)+64<=w2n bo ->YbW bs tx log bo arr floor ->let Live:=Qx9.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in Live s ->Live t.
Proof.
intros D start M0 Site(ev&rec&Fr&Small&Space&Stack)Fetch Call Sub KeyBo Geo Live((More&Cat) & (world&item&Gaps&Place&Cache&Journal&Group) & (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(w2n hp<=scratchStart)in Max.
pose proof Geo as(Bl&Lb&Ba&TxEnd&Floor).
assert(Lower:w2n bs+80<=w2n(YE bs))by(apply Yk3;change(w2n bs<=scratchStart);lia).
destruct(YM5 input ctxt s0 k s D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ykt input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(YfTB input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Small Space Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1&Keys&W).
pose proof Cache as(_&_&_&_&_&World&_).
pose proof(proj2(Yhzg input ctxt s0 k s world kb D Site World Key))as BeforeWorld.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->Y7 s bs tx msg fence first X ->YbK t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)).
{ intros X Covered R.
refine(ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)D M0 Site _ Call(fun b len B=>Covered _ _(Sub b len B))ltac:(lia)Geo(conj R Cat) (ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Space Stack)))))).
intros top Top Bound _;split;[exists ev,rec;exact(conj Fr(conj Small(conj Space St1)))|split;[exact Keys|]].
intros a X0 Y Z;apply W;[unfold YWy;lia|lia]. }
split;[exact(Transfer other(fun _ _ O=>O)More)|].
assert(Frame:forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X).
{ intros X RT.
pose proof(Yi6 s bs tx msg fence first other X More RT)as Both.
exact(Yen t bs tx msg fence first _ X(fun _ _ O=>or_intror O) (proj1(Transfer _(fun _ _ O=>or_introl O)Both))). }
pose proof Cache as(h&Ptr&_&_&Low&Old).
pose proof(Ydo s hp h H Ptr)as ->.
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Room&_).
pose proof Old as(_& (_&Slot) &_&Fit&Ready).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:Ycm t world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Fit).
intros;apply W;unfold YWy;lia. }
assert(New:Yay t world item).
{ assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yao _ _(proj1 ws_pointer_after_init)(Yz,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low(Yjd s t hp hp world item Old(N.le_refl _)Ws Dom Byte _))))).
intros b len a Reg C;unfold YD in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold YWy;lia.
- pose proof(Ydw s hp item b len Ready Seg).
pose proof(Gap b len Seg).
apply W;unfold YWy;lia. }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End QceS.
Module QceT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWz QbWs QT QcO FrameIterationWork Qa3 Qbp QaP QaH QaC QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcE Qkz Qb1 QdU QjK QgQ Qc0 Qgl Qdz QcO Qaj.
Lemma YilD {F}(start pre x:state 64 F):Yj x=Yj pre ->clock x<=clock pre ->Yb4 start pre ->Yb4 start x.
Proof.
intros Same Time(ev&rec&tail&root&stack&Ex&Nested&Chain&Launch&Banks&Buf&fp&Ptr&Saved).
assert(M:memory x=memory pre)by exact(f_equal(@memory 64 F)Same).
assert(G:globals x=globals pre)by exact(f_equal(@globals 64 F)Same).
assert(MG:Yx x=Yx pre)by(unfold Yx;now rewrite M,G).
exists ev,rec,tail,root,stack;refine(conj(YeG pre x ev rec MG Ex)(conj Nested(conj _(conj _(conj _(conj(Yem pre x ev MG Buf)_)))))).
- refine(Yay4 pre x ev rec _(fun _=>True)Chain _ _);[intros f I i K;exact Logic.I|intros;now rewrite M].
- refine(YbMj start pre x root rec stack Launch Time _);unfold YbMi;rewrite M;auto.
- now rewrite M.
- exists fp;now rewrite G,M.
Qed.
  Lemma YilE {F}(start head pre x:state 64 F) (L:state 64 F->Prop)lower:live_history L head pre ->Yam Yap pre=true ->lower+1<=clock pre -> (forall u,live_history L head u ->Yam Yap u=true ->lower+1<=clock u ->Yb4 start u) ->Qbp.driver_prefix head x ->Yam Yap x=true ->Yj x=Yj pre ->Yb4 start x.
Proof.
intros Hist On Cut Heads Past Active Same.
destruct(N.le_ge_cases(clock x)(clock pre))as[Late|Early].
- exact(YilD start pre x Same Late(Heads pre Hist On Cut)).
- assert(Trace:forall u,live_history L head u ->layout_trace head(live_history L head)u).
{ intros u H;induction H;[constructor|eapply layout_next;eassumption]. }
exact(Heads x(YgM2 head _ pre x(Trace pre Hist)Past Hist Early)Active ltac:(lia)).
Qed.
Lemma YilF {F}(x a ep b:state 64 F):Yam Yap x=true ->0<clock b ->evaluate(Yex,YaZ(dec_clock x))=(None,a) ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->evaluate(Ygx,ep)=(None,b) ->Yam Yap(YcX(dec_clock x)b(strlit "done"))=true.
Proof.
intros On Time Sel Epi Arm.
pose proof(YeO(strlit "go") (Yex,YaZ(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeO(strlit "go") (Qdz.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeO(strlit "go") (Ygx,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcX(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcX;cbn[set_locals locals];rewrite YcMM;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Yhx(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yap=eval x Yap)by(unfold Yap;cbn[eval];now rewrite G).
unfold Yam in*;rewrite Guard;destruct(eval x Yap)as[[[w]| | ]|];try discriminate.
apply Bool.andb_true_iff in On as(T&_);apply Bool.andb_true_iff;split;[exact T|].
apply Bool.negb_true_iff,N.eqb_neq;change(clock b<>0);lia.
Qed.
End QceT.
Module QceU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiq QbWs QT QU QcO Qcm FrameIterationWork Qa3 Qcj Qbp QaP QQ QaH Qac Qay QaC QbqE QJ Qab QN Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcE QgQ Qlj QceT QbwX QcO Qgl Qdz Qd2 Q6F QG.
Import SourceSemantics Parameters.
Lemma YilG start(head mid ep b:state 64 HostMemory.HostMemory)L lower:mapped head ->reached QG.entry_call start driver head ->YwX start lower ->reached driver head Ybo mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,b) ->lower+1<=clock b ->Yd4 L head mid lower -> (forall u,live_history L head u ->Yam Yap u=true ->lower+1<=clock u ->Yb4 start u) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->evaluate(Ygx,ep)=(None,b) ->exists x z j,Qbp.driver_prefix head x/\Yam Yap x=true/\ evaluate(YR,dec_clock x)=(None,z) /\Yam Yap z=true/\ clock z=clock b/\Yj b=Yj z/\YbS(dec_clock x)z j/\ Yj mid=Yj x/\evaluate(Yex,YaZ(dec_clock x))=(None,mid) /\ Yb4 start x/\YiKG x.
Proof.
intros M Root Clean Hit Done Run Time(pre&Prev&OnPre&Cut&Same&Hist)Heads Epi Arm.
destruct(Yh3H head mid(proj1 M)Hit)as(x&Past&On&Sel).
set(z:=YcX(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YR,dec_clock x)=(None,z)).
{ unfold z.
change YR with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Yex Ybo)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(Yex,?st)]=>change(evaluate(Yex,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
destruct(Yaz YA YR(dec_clock x))as(j&W).
pose proof(YhFA(dec_clock x)z mid j(proj1(path_mapped _ _ _ _ M(Yck head x Past)))Step W Sel Done)as Work.
pose proof Work as(mid' &u&n&Sel' &_&Frame&_).
rewrite Sel in Sel';injection Sel' as<-.
change(Yj mid=Yj x)in Frame.
pose proof(YilE start head pre x L lower Hist OnPre Cut Heads Past On(eq_trans(eq_sym Frame)Same))as Bank.
assert(Next:Yam Yap z=true)by exact(YilF x mid ep b On ltac:(lia)Sel Epi Arm).
pose proof(proj1(Clean head x z j Root Past On Step Next Work Time Bank))as Saved.
exists x,z,j;exact(conj Past(conj On(conj Step(conj Next(conj eq_refl(conj eq_refl(conj Work(conj Frame(conj Sel(conj Bank Saved)))))))))).
Qed.
End QceU.
Module QceV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWs QT FrameIterationWork Qa3 Qbp QaP QaH QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcE QgQ Qlj Qgl QG.
Import SourceSemantics Parameters.
Import QKL Qcs Qb4 Qct QaG.
Lemma YilH {F}(s t u:state 64 F):child_run YI4 s Qcs.finish_body t ->child_run YI4 s Qcs.finish_body u ->t=u.
Proof.
intros A B;inversion A;subst;inversion B;subst;match goal with|H:QJ.entry_call s ?f ?args _ ?ls _,K:QJ.entry_call s ?f ?args _ ?ls' _|- _=>destruct(YedX s f args _ _ _ _ _ _ H K)as(_&Eq&_);congruence end.
Qed.
Lemma YilI {F}(start y z:state 64 F):Yb4 start y ->Yj y=Yj z ->Ycs z.
Proof.
intros(ev&rec&tail&root&stack& (Start&_&e&r&A&C&Fr&Lo&Hi&_) &_)Same.
pose proof Start as(A' &C' &_).
unfold YF in A,A';rewrite A in A';injection A' as<-.
rewrite C in C';injection C' as<-.
exists e,r;refine(conj Fr(conj Lo(conj Hi _))).
change(Ya9(Yj z)e r);rewrite<-Same;exact Start.
Qed.
End QceV.
Module QceW.
Import QlF.
Import QU QjI SiteTracker.
Import Qua QcPK Qia QkE Qtl QT Qes Qad Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd2 Qbxv QbwB Qc04 QcE QZ Qgp Qaa Qcm FrameIterationWork Qa3 Qap Qah Qcj Qbp QaP QQ QaH Qbu Qac Qai QJ QcQG QY QN QG Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import SiteTracker QjO QhD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd2 QcE QZ Qdz Qgp Qcs QfH QcO Qcm FrameIterationWork Qa3 Qap QaG QaQ Qcj QaV QaX Qbp QaP QaH Qb7 Qai QJ Qab QcQp QcQK QcQM QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import Qiu QcS Qw9 QA6 Qtd Qit Qgx Qgf Qaa Qcj Qb7 Qco QzL Qes Qtl Qa2 Qcs QQ QG.
Local Opaque evaluate Yi.
  Lemma YilJ input ctxt s0 k cut head(x y:state 64 HostMemory.HostMemory)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->YbS(dec_clock x)y j ->cut+1<=clock y ->Yb4 start x ->exists mid ep en child rec parent prev rv z,evaluate(Yex,YaZ(dec_clock x))=(None,mid) /\ evaluate(Qdz.epilogue_call,mid)=(None,ep) /\ child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en/\ evaluate(Qcs.finish_body,en)=(Some(panSem.Return rv),z) /\Yj y=Yj z/\ YGz en child rec parent prev/\Yl en parent 216=panSem.Word(n2w 0) /\ (forall sn mid,lreach(Yh guestFn_finish_child)en YcH sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yl mid parent 216=panSem.Word(n2w 0)).
Proof.
intros D start Layout U P Res H Pre On Run Ony Step Low Bx.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
set(lower:=cut+1)in*.
destruct Bx as(child&rec&tail&root&stack&Ex&N&Ch&L&Pk&PB&fp&Fm&Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Loop:reached QG.entry_call start Yce x)by exact(reached_trans _ _ _ _ _ _ H(Yck head x Pre)).
destruct(Yfo x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:Ym1 y)by(destruct(Yfo y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg8Z(dec_clock x)y j(proj1 Mx)Run Act Step)as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&Out).
assert(Ven:reached QG.entry_call start Qcs.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
destruct(Y2A input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
pose proof Ex as((Act0&Cur0&_&_) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi1&SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold YF in*;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(YZc start en rec(proj1 M)Ven CurEn)as(kd&G16&Nz).
assert(K:Yl x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_&FrH&_).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)by(apply Hi;rewrite Yq by exact Bd;change(w2n Yy)with scratchStart;lia).
unfold Yl in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold Yl in Z;rewrite Z in G16;injection G16 as<-;reflexivity. }
destruct(Yg7e x child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &Ord&Ev&Cr&Mr&R8&G0&Fc&Fp&Gap&Gp&Sc&PlP&B&S&C&Rm&Lim&Stop&End&PBp&Fpl&Rlo' &Rhi).
pose proof(SO parent rec Cr Mr)as SOx.
assert(RfMake:forall ep en r z,follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->reached QG.entry_call start Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(r,z) ->lower<=clock z ->YqF en child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y2A input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
pose proof(evaluate_clock _ _ _ _ Run0)as Bound;apply(YiFJ input ctxt s0 k lower en0 child D Layout ltac:(lia)Ven0);[|exact Fc].
unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(RcMake:forall ep en r z,follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->reached QG.entry_call start Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(r,z) ->lower<=clock z ->forall sn mid,lreach(Yh guestFn_finish_child)en YcH sn ->Yj sn=Yj en ->evaluate(YcH,sn)=(None,mid) ->YqF mid child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y2A input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiFR input ctxt s0 k lower en0 z0 r0 child D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0);[|exact Fc].
unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(Ord8:YeK(w2n(rec+n2w 8)%w)(globals x)).
{ pose proof Ex as((_&_&_& (b9&sp9&c9&fp9&top9&_&_&_&_&_&_&_&T9&F9&_&Fo9&_)) & (bb9&cc9&top8&_&_&T8&Le8&_) &_).
rewrite T9 in T8;injection T8 as<-.
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
exists fp9,top9;split;[exact F9|split;[exact T9|rewrite Yq by lia;lia]]. }
assert(R216:Yl x parent 216=panSem.Word(n2w 0))by exact(proj1 SOx).
assert(CrMake:forall ep en r z,follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->reached QG.entry_call start Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(r,z) ->lower<=clock z -> (forall sn mid,lreach(Yh guestFn_finish_child)en YcH sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl en parent 16/\Yl mid parent 232=Yl en parent 232/\Yl mid parent 8=Yl en parent 8)).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y2A input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiFS input ctxt s0 k lower en0 z0 r0 child parent prev D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0).
- unfold YF;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
- exact Fc.
- exact Fp.
- lia.
- exact(Yg8i(dec_clock x)en0 parent rec Hi0 Keys0 Fp Rlo Rhi PlP).
- left;unfold Yl;rewrite(Yg8g(dec_clock x)en0 parent rec Hi0 Fp Rlo Rhi 216 ltac:(lia));exact R216. }
pose proof(Ybx x parent 144)as R144.
assert(Shared:forall r z,evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->YGz en child rec parent prev/\Yg8V en).
{ intros r z FRun Fl Lz.
destruct(CB child rec parent prev Ev Cr Mr R8 mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz)as(Mg&CMg&IC).
exact(let RC:=RcMake ep en r z Route Edge Ven FRun Lz in let Cr8:=CrMake ep en r z Route Edge Ven FRun Lz in let RF:=RfMake ep en r z Route Edge Ven FRun Lz in let Cr2:=fun sn mid L Fr Chd Rn=>match Cr8 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D(conj E8 _))))=>conj A(conj B(conj C0(conj D E8)))end in let Cr0:=fun sn mid L Fr Chd Rn=>match Cr2 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D _)))=>conj A(conj B(conj C0 D))end in let EF:=YiFI input ctxt s0 k lower head x en ep child rec parent prev _(n2w 0)base sp cap fp D Layout Late H Pre On Iter Route Edge Ven Rlo Rhi Ord Ev Cr Mr G0 Fc Fp Gap Gp Sc PlP R144 R216(or_introl eq_refl)B S C Rm Lim Stop End SOx PBp Fm Fpl Mg Cr0 CMg RF RC IC in conj EF(YghG en child rec parent prev EF Cr2)). }
destruct Out as[(rv&z&FRun&Fz&Cz)|(exn&z&Raised&_&Ck)].
- exists mid,ep,en,child,rec,parent,prev,rv,z.
refine(conj Sel(conj Epi(conj Edge(conj FRun(conj Fz(conj(proj1(Shared _ _ FRun Logic.I ltac:(lia)))_)))))).
assert(Zero:Yl en parent 216=panSem.Word(n2w 0)).
{ unfold Yl;rewrite(Yg8g(dec_clock x)en parent rec Hi Fp Rlo Rhi 216 ltac:(lia));exact R216. }
split;[exact Zero|];intros sn last Sn Fs Chd Last.
assert(ActEn:YF en child)by(unfold YF;rewrite(Keys(strlit "ev"))by(cbn;tauto);exact Ev).
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Chd;exact ActEn).
assert(Addr:w2n(parent+n2w 216)%w=w2n parent+216)by exact(Qtl.frame_offset parent 216 Fp ltac:(lia)).
pose proof(f_equal(@memory _ _)Fs)as Mem;change(memory sn=memory en)in Mem.
destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Create|Other].
+assert(Llast:lower<=clock last)by(pose proof(YiFM _ _ _ _ Sn _ _ _ _ FRun Last);lia).
destruct(YgNf input ctxt s0 k lower en sn last child rec D Layout Ven ActEn CurEn Rlo Fc(Y8 _ _ _ _ Sn)Fs Child Create Last Llast)as(_&Keep&_).
unfold Yl;rewrite(Keep(parent+n2w 216)%w ltac:(lia)ltac:(right;lia)),Mem;exact Zero.
+rewrite(YdDa sn last Other Last);unfold Yl;rewrite Mem;exact Zero.
- exfalso;exact(Yg8W en z exn(path_mapped _ _ _ _ M Ven) (proj2(Shared _ _ Raised eq_refl ltac:(lia)))Raised).
Qed.
End QceW.
Module QceX.
Import QT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgp FrameIterationWork Qa3 Qap Qbp QaP QaH Qbu QJ QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import SiteTracker QhD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgp Qcs FrameIterationWork Qa3 Qap QaQ QaX Qbp QaP QaH QJ Qab QcQK QcQM QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QzL Qa2 Qcs.
Local Opaque evaluate Yi.
  End QceX.
Module QceY.
Import QcPM Qia.
Import QceW QjO SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qiq QbWs QT QU FrameIterationWork Qa3 Qcj Qbp QaP QQ QaH Qac Qay QJ Qab QN Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcE QgQ Qlj QbwX Qgl Qdz Qd2 QG.
Import SourceSemantics Parameters.
Import QKL Qcs Qb4 Qtd Qai QceU.
Import QceV QZ.
Lemma YilK input ctxt s0 k cut head(mid ep b en z:state 64 HostMemory.HostMemory)r L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->mapped head ->reached QG.entry_call start driver head ->reached driver head Ybo mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,b) ->cut+1<=clock b ->Yd4 L head mid cut -> (forall u,live_history L head u ->Yam Yap u=true ->cut+1<=clock u ->Yb4 start u) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->evaluate(Ygx,ep)=(None,b) ->child_run YI4(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(r,z) ->Ycs z/\exists child rec parent prev,YGz en child rec parent prev/\Yl en parent 216=panSem.Word(n2w 0) /\ (forall sn mid,lreach(Yh guestFn_finish_child)en YcH sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yl mid parent 216=panSem.Word(n2w 0)).
Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body.
destruct(YilG start head mid ep b L cut M Root Clean Hit Done Run Time Origin Heads Epi Arm)as(x&y&j&Past&On&Iter&Next&Tick&Same&Work&Frame&Sel&Bank&Saved).
assert(Low:cut+1<=clock y)by lia.
destruct(YilJ input ctxt s0 k cut head x y j D Layout U P Clean Root Past On Iter Next Work Low Bank)as(mid' &ep' &en' &child&rec&parent&prev&rv&z' &Sel' &Epi' &Edge' &Ret&Exit&Facts).
rewrite Sel in Sel';injection Sel' as<-.
rewrite Epi in Epi';injection Epi' as<-.
pose proof(YilH _ _ _ Edge Edge')as Eq;subst en'.
rewrite Body in Ret;injection Ret as _<-.
split;[|exists child,rec,parent,prev;exact Facts].
destruct(Yaz YA YR(dec_clock x))as(cost&W).
pose proof(YhFA(dec_clock x)y mid cost(proj1(path_mapped _ _ _ _ M(Yck head x Past)))Iter W Sel Done)as CleanStep.
exact(YilI start y z(YiFU input ctxt s0 k cut D Layout U P Clean head x y cost Root Past On Iter Next Low Bank W CleanStep)Exit).
Qed.
End QceY.
Module QceZ.
Import QceY Qia Qcda QcXU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWs QT QU FrameIterationWork Qa3 Qbp QaP QQ QaH QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcE QgQ Qlj Qgl Qdz Qd2 QG.
Import SourceSemantics Parameters.
Import QKL Qcs Qb4 Qai.
Lemma YilL input ctxt s0 k cut head(mid ep b en z:state 64 HostMemory.HostMemory)r L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->mapped head ->reached QG.entry_call start driver head ->reached driver head Ybo mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,b) ->cut+1<=clock b ->Yd4 L head mid cut -> (forall u,live_history L head u ->Yam Yap u=true ->cut+1<=clock u ->Yb4 start u) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->evaluate(Ygx,ep)=(None,b) ->child_run YI4(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(r,z) ->reached Ybo mid Ygx ep ->reached Ygx ep Qcs.finish_body en ->cut+1<=clock z ->Ycs z/\exists child rec parent prev,ordinary_parent_layout en child rec parent prev.
Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body Path Visit End.
exact(YilK input ctxt s0 k cut head mid ep b en z r L D Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body).
Qed.
End QceZ.
Module Qcea.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWs QT QcO FrameIterationWork Qa3 Qcj Qbp QaP QQ QaH Qb7 QaC QbqE QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qkz QgQ Qc0 Qgl Qdz QcO.
Import Qkd QHU.
Lemma YilM {F}(head mid ep b last:state 64 F)rv:mapped head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->reached driver head Ybo mid ->evaluate(Ybo,mid)=(None,b) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->evaluate(Ygx,ep)=(None,b) ->clock last+1<=clock b.
Proof.
intros M Driver Hit Run Epi Arm.
destruct(Yh3H head mid(proj1 M)Hit)as(x&Past&On&Sel).
set(z:=YcX(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YR,dec_clock x)=(None,z)).
{ unfold z.
change YR with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Yex Ybo)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(Yex,?st)]=>change(evaluate(Yex,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
pose proof(YeO(strlit "go") (Yex,YaZ(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeO(strlit "go") (Qdz.epilogue_call,mid)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeO(strlit "go") (Ygx,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
assert(G:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold z,YcX;cbn[set_locals locals];rewrite YcMM;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Yhx(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval z Yap=eval x Yap)by(unfold Yap;cbn[eval];now rewrite G).
destruct(Yfo _ On)as(w&Test&NZ&Cl).
assert(Path:reached driver head Yce z).
{ eapply reached_child;[exact(Yck head x Past)|apply(while_next_run _ _ _ w None z Test NZ Cl Step(or_introl eq_refl))]. }
rewrite Test in Guard.
assert(Pos:clock z<>0).
{ intro Zero.
assert(Timeout:evaluate(Yce,z)=(Some panSem.TimeOut,empty_locals z)).
{ unfold Yce;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
cbn[negb];rewrite Zero;reflexivity. }
pose proof(YikH _ _ _ _ Path _ Timeout)as No;rewrite Driver in No;discriminate. }
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ w Guard NZ Pos))as Next.
pose proof(YDr _ _ _ _ Next)as Bound.
destruct(evaluate(YR,dec_clock z))as[r t]eqn:It;rewrite Driver in Bound;cbn[snd]in Bound.
pose proof(evaluate_clock _ _ _ _ It)as Time;change(clock t<=clock z-1)in Time.
change(clock last+1<=clock z);lia.
Qed.
End Qcea.
Module Qceb.
Import QcdP Qdv Qas QaD Qb3 QcdZ Qcda QN.
Import FrameIterationWork QJ Qac.
Import Qh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qag QbQ QaG QQ QaH Qb4 Qab Qlj QtD QcG QN Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 QaC Qab Qap QgQ.
Import HostMemory.
Import QcbK QAm Qx9 Qhr QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdK Qgl QcdM.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import Qgl QT Qgx QgH Qcs QaV QQ Qac QaC Qb4 QJ Qab Qlj QcPo QtD QcG QN QAF QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcaw QcdU Qcs Qap QaG.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Lemma ordinary_cached_catch(s t:S):mapped s ->evaluate(Yyh,s)=(None,t) ->G s ->Ycs s ->G t.
Proof.
intros Ms Run Gs(ev&rec&Fr&Low&Gap&Ez&Cz&Bz&Sz).
destruct(YbP _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yayr _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Me:mapped en)by exact Ms.
destruct(move s en eq_refl Gs)as(Re&Cold&Cache).
apply(move u(set_locals(locals s)u)eq_refl).
destruct(Yvn en u ev rec err rv Me Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en u hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+refine(YhJ en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(packet_cache_open start en u hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame(Yao _ _(proj1 ws_pointer_after_init) (YnY,en) (proj1 Me)eq_refl _ _ Body)Cold Cache).
Qed.
Definition ordinary_finish_body(ep:S):=forall en r z,reached Ygx ep finish_body en ->child_run YI4(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yj en=Yj ep ->evaluate(finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en ->G z/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs z).
Definition ordinary_finish_sites(ep:S):=forall en r z,reached Ygx ep finish_body en ->child_run YI4(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yj en=Yj ep ->evaluate(finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en -> ((exists kid rec parent prev,ordinary_parent_layout en kid rec parent prev/\ ordinary_row_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) \/ (empty_word en/\ (exists kid rec parent,YF en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ memory en rec=panSem.Word parent/\YH kid/\YH parent) /\ ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en)) /\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs z).
Lemma ordinary_body_from_sites(ep:S): (forall b k,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->YbW bs tx log bo arr floor ->mapped ep ->ordinary_finish_sites ep ->ordinary_finish_body ep.
Proof.
intros Base Bounds M Sites en r z Hit Edge Eq Run Flow Cut Ge.
destruct(Sites en r z Hit Edge Eq Run Flow Cut Ge)as(Site&Raised).
split;[|exact Raised].
pose proof(path_mapped _ _ _ _ M Hit)as Men.
assert(Ready:empty_word en/\ (exists kid rec parent,YF en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ memory en rec=panSem.Word parent/\YH kid/\YH parent) /\ ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en).
{ destruct Site as[(kid&rec&parent&prev&Layout&Rows)|Direct];[|exact Direct].
pose proof Layout as((rd&cp&hp&ew&base&sp&cap&fp&_&_&Ac&Cur&Par&_&Fc&Fp&_&_&_&_&_&_&_&_&_&Ew&_) &_).
split;[exists ew;exact Ew|split].
- exists kid,rec,parent;auto.
- exact(ordinary_writers_from_rows start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en kid rec parent prev Base Bounds Room Layout Rows). }
destruct Ready as(Empty&Frames&Calls).
exact(ordinary_finish_effects start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room en z r Men Empty Frames(ordinary_writers_from_heavy start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room en Men Empty Frames Calls)Run Flow Cut Ge).
Qed.
Lemma ordinary_child_arm ep t:mapped ep ->evaluate(Ygx,ep)=(None,t) ->lower<=clock t ->G ep ->ordinary_finish_body ep ->G t.
Proof.
intros M Arm Cut Gp Body.
destruct(YbN2 _ _ _ _ _ _ _ _(reached_root Ygx ep)Arm)as(v&u& [= <-] &Invoke&Run& ->).
destruct(Yg8Y _ _ _ _(proj1(path_mapped _ _ _ _ M Invoke))Invoke Run)as(en&Here&Edge&Entry&Out).
change(Yj en=Yj ep)in Entry.
assert(Ge:G en).
{ exact(move ep en Entry Gp). }
change(lower<=clock u)in Cut.
destruct Out as[(rv&z&Ret&Exit&Time)|(exn&z&Throw& (h&last&Caught&H&Err&Hand&End) &Time)].
- exact(move z(YcX ep u(strlit "err2"))Exit(proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)Ge))).
- apply(move last(YcX ep u(strlit "err2"))End).
destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia)Ge)as(Gz&Stack).
exact(ordinary_cached_catch h last(path_mapped _ _ _ _ M Caught)Hand(move z h H Gz) (registered_stack_frame z h H(Stack exn eq_refl))).
Qed.
End Driver.
End Qceb.
Module Qcec.
Import Qia QceZ.
Import Qcda QcXU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWs QT QU FrameIterationWork Qa3 Qbp QaP QQ QaH QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcE QgQ Qlj Qgl Qdz Qd2 QG.
Import SourceSemantics Parameters.
Import QKL Qcs Qb4 Qai.
Import QaV.
Import Qcea Qceb Qx9 Qkd.
Section Driver.
Variables(bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G start:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma ordinary_returning_sites input ctxt s0 k cut head(mid ep b last:state 64 HostMemory.HostMemory)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->mapped head ->reached QG.entry_call start driver head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->cut<=clock last ->reached driver head Ybo mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,b) ->Yd4(G start)head mid cut -> (forall u,live_history(G start)head u ->Yam Yap u=true ->cut+1<=clock u ->Yb4 start u) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->evaluate(Ygx,ep)=(None,b) ->reached Ybo mid Ygx ep -> (forall en r z,reached Ygx ep Qcs.finish_body en ->child_run YI4(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->Yj en=Yj ep ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->cut+1<=clock z ->G start en ->Ycs z ->forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->ordinary_row_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) ->ordinary_finish_sites start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep.
Proof.
intros D start Layout U P Clean M Root Driver Time Hit Done Run Origin Heads Epi Arm Path Rows en r z Visit Edge Frame Body Exit Low Live.
pose proof(YilM head mid ep b last rv M Driver Hit Run Epi Arm)as Extra.
pose proof(YDr _ _ _ _ Visit)as End;rewrite Arm,Body in End;cbn[snd]in End.
destruct(YilL input ctxt s0 k cut head mid ep b en z r(G start)D Layout U P Clean M Root Hit Done Run ltac:(lia)Origin Heads Epi Arm Edge Body Path Visit ltac:(lia))as(Stack&child&rec&parent&prev&Facts).
split;[left|intros;exact Stack].
exists child,rec,parent,prev;split;[exact Facts|exact(Rows en r z Visit Edge Frame Body Exit ltac:(lia)Live Stack child rec parent prev Facts)].
Qed.
End Driver.
End Qcec.
Module Qced.
Import QceJ Qk4 QhO QkD Qcc Qaw Qcj Qmg QcPj QceK Qn6 QcbK Qgv QcdL Qte QcdG QoX Qap QceL QdN QfK QceN QceI QceO Qdl QceP Qzq QdZ Qan QY.
Import QceQ QceR QceS Qf3 QeJ QfY BBCopy Qaz.
Import QceV Qcec Qcda QcJ Qai QcE Qa3 QaP QaV Qgl.
Import SourceSemantics.
Import QcdP Qdv Qas QaD Qb3 QcdJ QfJ Qceb Qaq QU QN.
Import QaF FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qlx QQ QaH Qb4 Qab Qlj QcG Qm2 QN Qby Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 QY Qab Qap QgQ.
Import HostMemory.
Import QcbK QAm Qx9 QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdK Qdz QfD Qgl QcdM Qjx QaD Qas QT Qdv Qb3 QzU QQ Qac Qaq QJ Qe9 QcSm QcSj QcSk Qne QcG QN Qak Qcp.
Open Scope N_scope.
Import alignment.
Import QcdN QcdH QcdO QcWo.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Definition ordinary_cache_inputs(s:S) := (forall u,live_history G s u ->Yam Yap u=true ->lower+1<=clock u ->Yb4 start u) /\ (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Yd4 G s a lower ->G a -> (forall q args x ls rt v z,reached Qdz.epilogue_call a q x ->YJ q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args(Yh guestFn_state_restore)ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(Yh guestFn_state_restore,call)=(Some(panSem.Return v),z) ->lower<=clock z ->Yj call=Yj a ->G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") -> ((Yav a/\YAP a dir(w2n tx) /\ exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) \/ (Yav call/\YAP call dir(w2n tx) /\cache_journal_clear call bs arr tx log/\ exists address,Yks call bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)))) /\ (forall ep,evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo a Ygx ep ->evaluate(Ygx,ep)=(None,b) ->G ep -> (forall en r z,reached Ygx ep Qcs.finish_body en ->child_run YI4(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->Yj en=Yj ep ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower+1<=clock z ->G en ->Ycs z ->forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(fun _=>True)en))) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->Ycs a ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 G s a lower ->G a ->YyB G s a b lower ->forall pre,Qbp.driver_prefix s pre ->live_history G s pre ->Yam Yap pre=true ->lower+1+1<=clock pre ->Yj a=Yj pre -> (List.In(w2n op)Yf2 ->ordinary_storage_entry start s pre bs pl rows n bo arr tx log buf dir msg fence first owns G) /\ ((w2n op=60 \/List.In(w2n op)Yoi \/List.In(w2n op)YgBV) ->Y0u pre)).
Lemma ordinary_cache_from_inputs(s:S)input ctxt s0 k last rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->Yg0 start driver s ->(forall p x,reached driver s p x ->YbC x log) ->mapped start ->YbI start lower ->reached QG.entry_call start driver s ->evaluate(driver,s)=(Some(panSem.Return rv),last) ->lower<=clock last ->mapped s ->(forall b k,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->w2n(YE bs)+64<=w2n log ->w2n(YE bs)+64<=w2n bo ->YbW bs tx log bo arr floor ->ordinary_cache_inputs s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros Decl Eq U P Nib Sponge Pl Out Names M0 Seeds Root Driver TimeLast M Base KeyLog KeyBo Bounds(Heads&Branches&Other).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_& (_&_&DestructReady&_&_&StoreReady&_) &Launch&Layout&Clean).
assert(U1:YC QG.entry_call start(lower+1)).
{ intros p st f args body ls sh Full Hit Here Enter Tick;exact(U p st f args body ls sh Full Hit Here Enter ltac:(lia)). }
assert(P1:YB QG.entry_call start(lower+1)).
{ intros tag st scratch frame Hit Tick;exact(P tag st scratch frame Hit ltac:(lia)). }
apply(ordinary_cache_split start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s M).
split.
2:{ intros a b op At Fetch No Body Cut Edge Origin Ga.
pose proof Origin as(pre&Past&On&Time&Same&Hist).
pose proof(YilI start pre a(Heads pre Hist On Time)(eq_sym Same))as Stack.
assert(NP:~Ye6 a op)by(intro Test;exact(No(conj Test Stack))).
subst start.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(classic(Ylf op))as[Ar|NotAr].
{ exact(ordinary_arithmetic_dispatch input ctxt s0 k a b op bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop Decl M0 Site Stack Ar Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(ordinary_blockhash _ a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop M0 Site Stack Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(ordinary_tload input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop Decl M0 Site Stack Fetch Body(fun x len X=>Base x len(or_introl X))KeyBo Bounds Ga). }
pose proof(YgBh a op NotAr Hash Temp NP)as Cases.
pose proof(YikK _ s a b lower Edge)as High.
pose proof Edge as(q&pc&Prefix&History&OnQ&Iter&Again&Extra&SameQ&Pc&NC).
assert(EqQ:Yj a=Yj q)by(rewrite SameQ;reflexivity).
assert(HQ:lower+1+1<=clock q).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Bound;change(clock b<=clock q-1)in Bound;lia. }
assert(TimeQ:lower+1<=clock q)by lia.
destruct(Other a b op At Fetch NP Stack Body Cut Origin Ga Edge q Prefix History OnQ HQ EqQ)as(Entry&Meter).
pose proof(fun H=>YHX _ a q(proj1 M0)Site EqQ(Meter H))as Metered.
destruct(classic(List.In(w2n op)Yf2))as[Writer|Reader].
{ pose proof(Entry Writer)as PreData.
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a q(eq_sym EqQ)Ga)as Pre.
pose proof PreData as(Active&Storage&Query&sel&Cover&Clear&Incl).
pose proof(YPA q _ _ _ _ _ Incl Cover)as Covered.
pose proof(Yikw _ s q bs pl rows n bo arr tx log buf dir msg fence first owns _ Prefix Pre Active Query(proj1(proj1 Pre))Covered)as(Self&Balance).
assert(AtLog:ordinary_log_entry(set_clock k s0)q bs tx msg fence first dir).
{ pose proof Active as(_& (Full&Pack&Owner&_) &_).
pose proof(Yme _ q Yce lower M0(Qaw.Yaa guestAst _ s0 Decl)U P eq_refl(reached_trans _ _ _ _ _ _ Root(Yck s q Prefix))ltac:(lia))as Arena.
refine(conj(proj1 Self)(conj Full(conj Pack(conj Owner(conj Arena(conj(Y7j _ _ _ _ _ Covered)_)))))).
intros ev rec tail Chain.
exact(proj1(proj2(proj2(Storage ev rec tail Chain))) (proj2(proj1(Ygt _ q bs tx msg fence first Full Pack Owner))ev rec tail Chain)). }
destruct(N.eq_dec(w2n op)71)as[IsSelf|OtherByte].
{ destruct(Self)as(Links&Target).
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsSelf in Fetch.
destruct Out as(out&Init&Head).
exact(ordinary_self_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Decl U P(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)Nib Sponge Pl Bounds KeyBo Base Room(Heads q History OnQ TimeQ)EqQ Links Target Fetch Body Cut Ga). }
destruct(classic(w2n op=60 \/(w2n op=49 \/w2n op=63 \/w2n op=59)))as[IsBalance|NotBalance].
{ destruct Out as(out&Init&Head).
exact(ordinary_balance_dispatch input ctxt s0 k lower q a b(w2n op)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Decl U P(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)Nib Sponge Pl Bounds KeyBo Base Room EqQ Balance(Heads q History OnQ TimeQ) (fun Eq=>proj1(Metered(or_introl Eq)))IsBalance Fetch Body Cut Ga). }
destruct(N.eq_dec(w2n op)93)as[TempStore|NotTempStore].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite TempStore in Fetch.
exact(ordinary_tstore_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Decl M0 Site Bounds KeyLog(Names _ _ At)Base Room EqQ(proj1 Self) (Heads q History OnQ TimeQ)Fetch Body Cut Ga). }
destruct(classic(List.In(w2n op)Yoi))as[IsLog|NotLog].
{ pose proof(proj1(Metered(or_intror(or_introl IsLog))))as Ready.
assert(BK:w2n bs+80<=w2n(YE bs)).
{ pose proof(proj1(proj1 Ga))as(hp&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
apply Yk3;lia. }
exact(ordinary_log_dispatch _ q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op lower M0 Site IsLog EqQ(Heads q History OnQ TimeQ)AtLog Ready Stack Owned Room BK Fetch Body Cut Ga). }
assert(IsStorage:(w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)Ypd).
{ destruct(classic(w2n op=84 \/w2n op=85 \/w2n op=255))as[Is|Outside];[now left|right].
refine(YiME _ Writer _ NotLog _);[|tauto].
unfold YiMA;cbn[List.In];intuition congruence. }
pose proof(Yik4 _ s a b _ lower op 85(Yxx(lower+1))Root Heads StoreReady Edge At Fetch NP Writer Body)as Writes.
pose proof(Yik4 _ s a b _ lower op 255 Yt9 Root Heads DestructReady Edge At Fetch NP Writer Body)as Fields.
destruct Out as(out&Init&Head).
refine(ordinary_storage_dispatch input ctxt s0 k(lower+1)s q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op Decl M0 Site U1 P1(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At)))Nib Sponge Pl Bounds KeyLog Base Room Prefix OnQ HQ EqQ Stack IsStorage _ Writes Fields Fetch Body High PreData Ga).
intros Byte Tables Linked.
refine(Yiky input ctxt s0 k lower s q a b bs pl rows n bo arr tx log buf msg fence first owns _ op Decl Root U1 P1 Query Launch(fun p len R=>Base p len(or_introl R))Prefix OnQ _ Pre Active Storage Site Fetch Body NP Writer Byte(proj1(proj1 Pre))Tables Linked).
exists pc;refine(conj Iter(conj Again(conj _(conj SameQ(conj Pc NC)))));lia. }
assert(Kind:Ynd a(w2n op)).
{ unfold Ynd.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(Metered(or_intror(or_intror Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
exact(ordinary_memory_dispatch input ctxt s0 k s pre a b lower(w2n op)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop Decl M0 U P Root At Past Time Same(Heads pre Hist On Time)Stack Kind Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
intros a b At D E Cut Origin Ga.
destruct(Branches a b At D E Cut Origin Ga)as(Replay&Child).
split.
2:{ intros ep Epi Kind Path Arm Ge.
pose proof(Child ep Epi Kind Path Arm Ge)as Rows.
assert(Sites:ordinary_finish_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep).
{ subst start.
refine(ordinary_returning_sites bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower s a ep b last rv Decl Layout U1 P1 Clean M Root Driver TimeLast At D E Origin Heads Epi Arm Path _).
intros en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as Here.
refine(ordinary_rows_resolve(set_clock k s0)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns _ en(path_mapped _ _ _ _ M Here) (Rows en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts)_).
intros call Reach _.
pose proof(reached_trans _ _ _ _ _ _ Here Reach)as Site.
destruct Out as(out&Init&Head).
pose proof Bounds as(BL&LB&BA&AT&AF).
exact(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Decl U P Nib Sponge Pl ltac:(lia)ltac:(lia)Base ltac:(lia)Bounds(Names _ _ Site) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head Site))) (reached_trans _ _ _ _ _ _ Root Site)Room). }
exact(ordinary_child_arm start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room ep b(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Path)Arm Cut Ge(ordinary_body_from_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room ep Base Bounds(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Path)Sites)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same Gc.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At) (reached_trans _ _ _ _ _ _(YhpS a D)Hit))as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
refine(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Room call z v Ms Base Bounds Ev Gc _).
intro Ne.
destruct(Replay q args x ls rt v z Hit Here Enter Ev Time Same Gc Ne)as[(L&Lim&frames&Head)|Direct];[|exact Direct].
exact(YikF a call bs pl rows n bo arr tx log buf msg fence first frames dir Same L Lim Head).
Qed.
End Driver.
End Qced.
Module Qcee.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaD Qup QXj Qas Qdz Qdv Qcs QfD FrameIterationWork Qa3 QaV QaP QQ QaH Qb4 QJ Qab QcWv QcX2 Qlj Qne QcKc QhK QgQ QfI QcG QN Qcp.
Import QcXB Q5F Qap QaU Qby QT QcX8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcE QoK Q60.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Lemma YilN(start x a ep en z:state 64 HostMemory.HostMemory)r lower:mapped x ->mapped en ->Yb4 start x ->payment_packet start bs tx msg fence first x ->Yim bs pl rows n bo arr tx log buf msg fence first x ->Yav x ->YbW bs tx log bo arr floor ->Yj a=Yj x ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->Yk4 x en ->Yi10 en bs tx msg fence first ->G en ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yq0 ->YiYK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower.
Proof.
intros Mx Me Bank Packet Storage Links Geo Same Epi Kind Entry High Frames Gn Owned Room Cover Run Flow Time Heap Cells.
destruct(Y0N start x ep en Bank Kind Entry High)as(child&rec&parent&prev&kind&pm&rest&Chain&_).
pose proof(Storage child rec _ Chain)as Head.
refine(YiYk start x a ep en z child rec parent prev rest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns lower r Frames(proj2 Gn)Mx Bank Chain Packet Links Geo Head Same Epi Entry Me(proj1(proj1 Gn))Cover Run Flow _).
intros message Link sn mid Reach Eq K Kid Msg Pre Ret Fr LowRec Gap Cursor Reserve Park.
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
assert(Gu:G u).
{ refine(conj(YhJ en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Me(proj1 Gn)Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
destruct(Heap u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as(Move&Keep).
pose proof(Cells u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as Preserve.
assert(Order:forall w:word 64,w2n rec<=w2n w ->Y5t u w).
{ intros w Bound.
destruct Bank as(ev&slot&tail&root&stack&Ex&_).
destruct(proj1 Ex)as(_&_&_&base&h&cap&fp&top&_&_&_&_&_&_&_&S0&F0&_&Ord&_).
destruct Cursor as(sp&Ptr&Limit0).
rewrite(proj1(proj2 High))in Ptr by(cbn;tauto).
rewrite S0 in Ptr;injection Ptr as<-.
exists fp,top;split;[rewrite FpStep,(proj1(proj2 High))by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High))by(cbn;tauto);exact S0|lia]. }
split;[intros w Bound _;exact(proj2(Preserve w ltac:(lia)(Order w Bound)))|].
split;[exact(proj1(Preserve rec LowRec(Order rec(N.le_refl _))))|split].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p q I base size Rel w Cell.
destruct Reserve as(O&R&Seg).
destruct(Seg p q I base size Rel)as(Held&Above).
refine(Keep O(Pass O R)base size w Held _ Cell).
destruct Geo as(_&_&_&Tx&_).
destruct R as(h&os&fs&ws0&_&_&_&_&TF&FM&_);lia.
Qed.
End Driver.
End Qcee.
Module Qcef.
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
Import SourceSemantics Parameters.
Import asm.
Import Qc0E Qc0F QcE Qas Qcs Qap QfB QaG Qbu QJ Qab QcWv QcWx QoK Qk4 QcQq QcQp QfJ QN Qa2 QXj Qup QfD QfI QbZ9 Qe5 QcD Qtd.
Import HostMemory.
Open Scope N_scope.
Import ListNotations.
Import QbB0.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Lemma YilO(start x ep en:S)bs pl rows n bo arr tx log buf msg fence first child rec parent prev:Yb4 start x ->eval ep Yl5=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->Yk4 x en ->payment_packet start bs tx msg fence first x ->Yim bs pl rows n bo arr tx log buf msg fence first x ->YGz en child rec parent prev -> (forall w q,Yay x w q ->Yay en w q) ->forall mid:S,(forall a,w2n child+280<=w2n a ->memory mid a=memory en a) -> (forall w q,Yay mid w q ->Yay en w q) ->forall previous,Y3R msg mid[(parent,previous)].
Proof.
intros Bank Kind Entry High(Full&Floor&Own&Order)Storage Facts Carry mid Words Back previous.
destruct(Y0N start x ep en Bank Kind Entry High)as(kid&slot&pr&last&tag&pm&tail&Chain&_&_&_&_&_&Ahead&Fr&_&Child&Key&Saved&_).
pose proof Facts as(_&_&_&_&_&_&_&_&_&_&Kid&K&S0&_).
unfold YF in Child;rewrite Kid in Child;injection Child as<-.
rewrite K in Key;injection Key as<-;rewrite S0 in Saved;injection Saved as<-.
destruct(Storage child rec _ Chain)as((ws&item&_&_&Cache&_) &_&Gap&_).
pose proof(proj2(proj1(Ygt start x bs tx msg fence first Full Floor Own))child rec _ Chain)as All.
destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_).
pose proof(Packets parent last(or_introl eq_refl))as Before.
intros w q Curr p r[Eq|[]]b len Alloc;injection Eq as<- <-.
destruct(live_cache_unique en ws item w q(Carry ws item Cache) (Back w q Curr))as[-> ->].
refine(Gap All ws item Cache parent last(or_intror(or_introl eq_refl))b len _).
refine(YgRk x mid parent last Fr Before _ b len Alloc).
intros a A Low.
destruct Cache as(hp&H&_).
destruct(Yf9R x parent last hp a(YfC x parent last Before)Fr H A)as[Low0|[Older _]];[lia|].
exact(eq_trans(Words a ltac:(lia))(proj1 High a Low)).
Qed.
End Qcef.
Module Qceg.
Import QcXJ.
Import QcdQ QcdR Qtx QcWr QMm QcWs SiteTracker.
Import Qce2 QcSh QcXV QiV QcKc Qb2 QfL Qced QbJ QhO QkD Qmg QceK Qn6 QcbK QcdG QoX Qap QceL QceN QceI QceO Qdl QY.
Import QceR QceS BBCopy Qaz.
Import Qcec Qcda QcJ Qa3 QaP.
Import SourceSemantics.
Import QcdP Qdv Qas QaD QcdJ QfJ Qceb QN.
Import FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfL QaG QQ QaH Qab Qlj QcG QN Qby.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbp QaP Qa3 QY Qab Qap QgQ.
Import HostMemory.
Import QcbK QAm Qx9 QSE.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdK QcdM QaD QfL Qas QT Qdv QQ Qac QJ QcSm QcSj QcSk Qne QcG QN.
Open Scope N_scope.
Import alignment.
Import QcdN QcdH QcdO QcWo Q60 QcX8 Qup Qaz Qcee QcWv Qcef Qcdz QcD.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
  Definition ordinary_head_inputs(s:S) := (forall u,live_history G s u ->Yam Yap u=true ->lower+1<=clock u ->ordinary_storage_entry start s u bs pl rows n bo arr tx log buf dir msg fence first owns G) /\ YkT s(lower+1)G.
Lemma ordinary_head_adapter s:mapped s ->YbW bs tx log bo arr floor ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet -> (forall en,reached driver s Qcs.finish_body en ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yq0) -> (forall en,reached driver s Qcs.finish_body en ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first)) -> (forall en,reached driver s Qcs.finish_body en ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(Yikp start bs)) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n(YE bs)+59<=w2n tx ->ordinary_head_inputs s ->ordinary_cache_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M Bounds Owned Room Publish Heap LowKeep Base InputGap(Heads&Meter).
split.
{ intros u Hist On Cut;exact(proj1(proj1(proj1(Heads u Hist On Cut)))). }
split.
2:{ intros a b op At Fetch NP Stack Body Cut Origin Ga Edge pre Prefix Hist On Time Same.
split;[intro;exact(Heads pre Hist On ltac:(lia))|].
intros Kind;apply(Meter pre Prefix On Time Hist a op Same At Fetch);tauto. }
intros a b At D E Cut Origin Ga.
pose proof Origin as(pre&Prefix&On&Tick&Eq&Hist).
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre(eq_sym Eq)Ga)as Pre.
destruct(Heads pre Hist On Tick)as(Active&Storage&Query&sel&Cover&Clear&Incl).
pose proof Active as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &_) &_&_&Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_&_&_&_&_&_&Caller&_).
pose proof(proj1 X)as(EvHead&Cur&_).
assert(Chain:YaC pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
split.
2:{ intros ep Epi Kind Path Arm Ge en r z Here Edge Entry Run Flow End Gn Stack child slot parent prev Layout.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Data.
pose proof(Ycc pre a Eq Caller)as Ca.
destruct(YiNs a ep bs pl rows n bo arr tx log buf msg fence first _ floor Ma Bounds Ca Data Epi)as(Links&Protected&_).
pose proof(Ycc ep en Entry Links)as Cen.
pose proof(Yi12 start pre a ep en bs tx msg fence first(proj1 Ma)Eq(proj1(proj1 Active)) (Yi14 bs tx msg fence first pre(proj2(proj1 Active)))Epi Kind Entry Protected)as Frames.
assert(Child:Ybi en child msg).
{ destruct(Journal Prefix Pre a Eq)as(_&_&_&_&Warm&_&_).
destruct Warm as(kid&idx&aa&ak&Fc&_&_& (Ev&_) &_&_&L).
pose proof(proj1 Layout)as(_&_&_&_&_&_&_&_&_&_&Act&_).
unfold YF in Ev.
change(FLOOKUP(globals(Yj en))(strlit "ev")=Some(ValWord child))in Act;rewrite Entry in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 Protected))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as<-.
exact(YoC ep en kid msg(f_equal memory Entry) (YiZw a ep bs pl rows n bo arr tx log buf msg fence first _ floor kid Ma Bounds Ca Data Epi Fc L)). }
pose proof(Yti pre a dir(w2n tx)Eq(Y7j _ _ _ _ _ Cover))as Limit.
pose proof(YiY3 bs pl rows n bo arr tx log buf dir msg fence first a ep _ floor ws packet(w2n stop-w2n packet)Ma Ca Bounds Data(proj2(proj1 Ga))Limit Epi)as Seed.
pose proof(YI _ _ _ _ Epi Ma)as Mep.
pose proof(YiY2 bs pl rows n bo arr tx log buf dir msg fence first ep en Mep Entry Seed)as SeedEn.
assert(Sizes:forall b len,owns b len ->88<=w2n b/\24<=len).
{ destruct(proj1(proj1 Ga))as(hp&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
intros b0 len O;destruct(Fit b0 len O)as(Low&Size&_);auto. }
assert(Reads:YfH dir(w2n arr+128) (w2n tx)owns en).
{ apply(Yo8 _ _ _ _ ep en Entry).
refine(YiZY dir tx(w2n arr+128)owns a ep bs pl rows n bo arr log buf msg fence first _ floor Ma Ca Bounds Data Epi Sizes(Yo8 _ _ _ _ pre a Eq(YPA pre _ _ _ _ _ Incl Cover))). }
pose proof(YpL pre a en(Ynq pre a Eq) (YpL a ep en Protected(Ynq ep en Entry)))as Through.
assert(Order:Y5t en child).
{ pose proof(proj1 Layout)as(_&_&_&_&_&_&_&_&_&_&Act&_).
unfold YF in EvHead,Act.
rewrite(proj1(proj2 Through))in Act by(cbn;tauto).
rewrite EvHead in Act;injection Act as<-.
destruct(proj1 X)as(_&_&_&base&h&cap&fp&top&_&_&_&_&_&_&_&S0&F0&_&Ord&Above).
exists fp,top;split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact F0|].
split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact S0|exact(conj Ord Above)]. }
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Here))as FinishAt.
assert(Mpre:mapped pre)by(change(mapped(Yj pre));rewrite<-Eq;exact Ma).
pose proof(YilN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start pre a ep en z r lower Mpre(path_mapped _ _ _ _ M FinishAt) (proj1(proj1 Active)) (proj1(proj2 Active))Storage Caller Bounds Eq Epi Kind Entry Through Frames(conj(proj1 Gn)Cen)Owned Room Base Run Flow ltac:(lia) (Heap en FinishAt) (Publish en FinishAt))as Packed.
pose proof(epilogue_cache_clear start a ep bs pl rows n bo arr tx log buf dir msg fence first floor packet _ Ma Ca Bounds Data Limit(proj1(proj2 Ga))(proj2(proj2 Ga))Epi)as(Gap&Carry).
assert(Live:forall w q,Yay pre w q ->Yay en w q).
{ intros w q Initial;change(Yay(Yj en)w q);rewrite Entry.
apply Carry;change(Yay(Yj a)w q);rewrite Eq;exact Initial. }
pose proof(YilO start pre ep en bs pl rows n bo arr tx log buf msg fence first child slot parent prev(proj1(proj1 Active))Kind Entry Through(proj1(proj2 Active))Storage(proj1 Layout)Live)as EntryGap.
refine(child_rows_at_entry start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en child slot parent prev r z Run End Reads Bounds SeedEn Sizes(proj1 Layout)Frames Order Owned Room(proj1 Gn) (Publish en(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Here)))Base InputGap Cen Child Packed EntryGap(proj2(proj2 Gn)) (Heap en FinishAt) (LowKeep en FinishAt)_).
intros site x args ls Lex Call.
pose proof(proj1 Layout)as(_&_&_&_&_&_&_&_&_&_&Act&_&_&_&Fr&_).
assert(Ae:YF ep child)by(change(YF(Yj ep)child);rewrite<-Entry;exact Act).
exact(YikL ep(set_locals ls(dec_clock x))bs pl rows n bo arr tx log buf dir msg fence first floor Mep Bounds Links(proj1(proj2 Ge))Gap Seed(Yfey ep x _ eq_refl(@YiYF HostMemory.HostMemory ep child site x args Mep Ae Fr(reached_trans _ _ _ _ _ _ Here(Y8 _ _ _ _ Lex))Call))). }
intros q args x ls rt v z Hit Here Enter call Ev Time Same Gc Ne.
right;exact(YikF pre call bs pl rows n bo arr tx log buf msg fence first _ dir(eq_trans Same Eq)Caller(Y7j _ _ _ _ _ Cover) (Storage ev rec tail Chain)).
Qed.
End Driver.
End Qceg.
Module Qceh.
Import Qkd Qaf.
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
Import Qbe QT Qap QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qay Qa7 Qum QkZ QbM.
Import QaF QbS.
Import FrameIterationWork Qf0 QaP.
Import Qa3.
Import Qlx QanS QbqD Qbp Qb7 Qcj QaH QJ Qab QgQ.
Lemma YilP {F}(s t:state 64 F)k:code s=Yi ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->clock t<clock s.
Proof.
intros C E W.
destruct(Yahs _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YMn _ _ _ _ _ Body B)as(mid&j&h&Select&J&Finish&H& ->).
destruct(Yaht _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- pose proof(evaluate_clock _ _ _ _ Select)as Pre;change(clock mid<=clock s)in Pre.
assert(On:eval mid(Cmp NotEqual(Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite D;reflexivity).
destruct(Yaph _ _ _ _ _ _ On Finish H)as(q&Selected&Q&_).
destruct(YMn _ _ _ _ _ Selected Q)as(u&a&rest&Skip&A&Remaining&R&_).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YMn _ _ _ _ _ Remaining R)as(z&c&d&Epi&Cost&Branch&U&_).
pose proof(Y2O _ _ _ _ _ Epi)as Pos.
destruct(YCb _ _ _ _ _ Epi Cost)as(vs&p&ls&sh&rv&last&g&Args&L&Run&G& -> &_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock mid-1)in Le.
pose proof(evaluate_clock _ _ _ _ Branch)as End;change(clock fin<=clock last)in End.
change(clock fin<clock s);lia.
- pose proof(evaluate_clock _ _ _ _ Finish)as End;change(clock fin<=clock u)in End.
pose proof(Y2O _ _ _ _ _ Call)as Pos;change(clock s<>0)in Pos.
destruct(YVI _ _ Call)as(byte&Byte).
destruct(YhL(Ybp(YaZ s)pc)u _ n C Byte Call N)as(z&q&Q& [(rv&Run& -> &_)|(exn&l&Run&Handler&_)]).
+pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le.
change(clock fin<=clock z)in End;change(clock fin<clock s);lia.
+pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le.
pose proof(evaluate_clock _ _ _ _ Handler)as L;change(clock u<=clock z)in L.
change(clock fin<clock s);lia.
Qed.
Lemma YilQ {F}(s t x:state 64 F)rv:code s=Yi ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->Qbp.driver_prefix s x ->Yam Yap x=true ->clock t+2<=clock x.
Proof.
intros C E Prefix Guard.
destruct(Yaz YA driver s)as(k&K).
destruct(Yai4 _ _ _ _ E K)as(fin&j&Trace&_).
destruct(Yh3B s fin x j Trace Prefix)as(n&T).
inversion T as[st Off|st y last h rest On Run Work More];subst.
- unfold Yam in Guard;rewrite Off in Guard;discriminate.
- pose proof(Yck s x Prefix)as At.
destruct(Yfo x Guard)as(w&G&NZ&Tick).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G NZ Tick))as Inside.
pose proof(YDr _ _ _ _ Inside)as Clock;rewrite E,Run in Clock;cbn[snd]in Clock.
pose proof(YilP _ _ _(YN _ _ C _ _ Inside)Run Work)as Lt.
change(clock y<clock x-1)in Lt;lia.
Qed.
End Qceh.
Module Qqg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QlL QgZ QeD Qeb Ql2 QcE FrameIterationWork Qa3 Qcj Qbp QaP QQ QaH Qb7 Qai Qay QJ QgQ Qmg QN QG Qao Qar QT QcXC QaI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcdG Qceg Qx9 Qa2.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qik QqC Qad.
Definition ordinary_range_debits(start:state 64 HostMemory.HostMemory)lower:=forall head x y,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->Yrj head(clock y) ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->YgEm(dec_clock x)y j ->YDk y base/\YGX x y credit.
Definition ordinary_range_roots(start:state 64 HostMemory.HostMemory)lower:=forall head,reached QG.entry_call start driver head ->lower<clock head ->YlF(Qb7.Ydf head).
  Import Qceh Qol Qaf.
  Lemma ordinary_prefix_meter s(G:S->Prop)x cut:live_history G s x ->cut<clock x ->YkT s cut G ->forall Inv,YkT s(clock x-1)Inv.
Proof.
intros Hist T Fuel Inv z P On Time _.
exact(Fuel z P On ltac:(lia) (YiZL G s x Hist z P ltac:(lia))).
Qed.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Variables(s0:S) (k:N).
Local Abbreviation start:=(set_clock k s0).
Local Abbreviation G:=(Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Entry s x:=(ordinary_storage_entry start s x bs pl rows n bo arr tx log buf dir msg fence first owns G).
Definition ordinary_entries(s:S) :=forall x,live_history G s x ->Yam Yap x=true ->lower+1<clock x -> (forall Inv,YkT s(clock x-1)Inv) ->Entry s x.
Theorem ordinary_meter_heads input ctxt s finish out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->mapped start ->reached QG.entry_call start driver s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(driver,s)=(Some(panSem.Return out),finish) ->lower<=clock finish ->G s ->ordinary_entries s ->ordinary_range_roots start(lower+1) ->ordinary_range_debits start(lower+1) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros D M Root U P RunDriver EndDriver Live Build Roots Due.
assert(Block:forall x:S,G x ->YgBx x).
{ intros x(((hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_) &_) &_).
exists bs;split;[exact Bs|change(w2n Yy)with scratchStart in Hi;lia]. }
assert(Move:Yia5 start s(lower+1)G(Yb4 start)).
{ intros x y Pfx On Run Next Time Hist A B Prev.
exact(Due s x y Root Pfx On Run Next Time Prev). }
enough(Fuel:YkT s(lower+1)G).
{ split;[|exact Fuel].
intros x Hist Guard Time.
pose proof(YilQ s finish x out(YN _ _(proj1 M)_ _ Root)RunDriver(YUj G s x Hist)Guard)as Tick.
exact(Build x Hist Guard ltac:(lia) (ordinary_prefix_meter s G x(lower+1)Hist ltac:(lia)Fuel)). }
intros last Past On End History.
pose proof(Yas _ _ _ _(Yck s last Past))as Limit.
pose proof(Roots s Root ltac:(lia))as Seed.
assert(Prev:Yrj s(clock last-1)).
{ refine(Yia6 input ctxt s0 k s(lower+1)G(clock last-1)D M Root _ _ Seed ltac:(lia)_ _ Move).
- intros p w f args b ls sh C0 S0 A E B;exact(U p w f args b ls sh C0 S0 A E ltac:(lia)).
- intros tag w sp fp S0 B;exact(P tag w sp fp S0 ltac:(lia)).
- intros x Prefix Guard Time.
pose proof(YiZL G s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E L Succ];subst x.
+destruct(Block s Live)as(w&WordAt&Small);exists w;exact(conj WordAt Small).
+exact(Block b(Succ Guard)).
- intros c Le Fuel x H Guard T.
exact(proj1(proj1(proj1(Build x H Guard ltac:(lia) (ordinary_prefix_meter s G x c H T Fuel))))). }
exact(YXc s _ G Prev last Past On ltac:(lia)History).
Qed.
End Driver.
End Qqg.
Module Qqc.
Import Qccg Qcch Qcci Qft Qccj Q5b Qhb Qp2 Qcck QfJ Qccn Qlp QrE Qcco QjV Qdl Qccy QbD QfK Qba QaV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QfL QeJ Qas Qdv Qb1 QdM QaF FrameIterationWork Qa3 QbJ QaG QaP QaH Qbu QhV Qb4 QoY Qct QJ Qab Qaj Qcd6 Qlj QhK QgQ Qk4 QcG QkS QN Qat QG Qa2 Qcp.
Import BBCopy QbD.
Import Qlp QfJ Qdl QjV Qim Qi4 QaD Qtw Qah QQ Qap Qp7 QcdE Qzq QiD QdZ Qan QkD Qp6 Qai Qb3 QY QcbL QhO QdN Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD QeJ Qas Qdv Qan QaF FrameIterationWork Qa3 QaG QaP QQ QaH Qai Qb4 QJ Qaj QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qim Qi4 QcG QN QG Qa2 Qcp.
Import QpX Qn4 QcJ QfI Qn8 Qah QgZ Qbp QT Qq6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcdB Qp5 QcbL Qtw QG Qap Qab QcK.
Import SourceSemantics.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Theorem YDW input ctxt s0 k head lower stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg0 start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->bytes=w2n stop-w2n packet ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Yjv head msg owns ->YikB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start(out&Init&In)U P Nib Sp Pl Bounds Size Room Base Query a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne Outside wide Why Incl.
assert(Kind:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/(w2n op=244 \/w2n op=250) \/w2n op=255 \/w2n op=85 \/w2n op=84 \/w2n op=71 \/w2n op=49 \/w2n op=63 \/w2n op=59 \/w2n op=60).
{ clear -Writer Ne Outside.
cbn[Yf2 Yoi List.In]in Writer,Outside.
repeat destruct Writer as[W|Writer];try contradiction;rewrite<-W in*;try contradiction;tauto. }
destruct Origin as(pre&Prefix&On&Cut&Eq&History&Heads&Storage&Copy&Limit&sel&ReadSel&Clear&Pick).
destruct Heads as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaK _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(YgR a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya9(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&Jcap).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(YfR pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Ygt start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yib pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof Bounds as(BL&LB&BA&AT&AF).
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&SizeM&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(YvM input ctxt s0 k a bs tx log D M(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At))Bs Ts Jname Fit)as Gap.
assert(Order:Yaj bs tx)by(split;[apply Yk3|];lia).
assert(Small:scratchStart<=w2n rec).
{ destruct(proj2 Live)as(p0&r0&_&Low&_&_&Cr&_).
rewrite(proj1(proj2(proj1 Entry)))in Cr;now injection Cr as<-. }
assert(Target:YiQ bs tx msg fence first pre ev).
{ destruct(classic(YtC pre ev rec tail))as[Saved|Fresh].
- exact(Yuz pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuM head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (YuQ head bs msg pre ev rec tail(proj1 Targets)Chain Fresh)). }
destruct Kind as[Paid|Kind].
{ assert(BufA:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Eq).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Ygt start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaC a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yhj pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yijl(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At))Fetch E Xa Fr Space(proj2 Links)U P BufA(Yfh bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old Ca Nest Res(Yta pre a bs tx msg fence first ev Eq Log) (YzZ pre a msg Eq Pack)(YDa pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At)))Nib Sp Pl)as Handler.
unfold Y0t;rewrite Size.
destruct Paid as[Q|Q];rewrite Q in Handler|- *;cbn[Yii6];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_create")=Yh(Yax 240))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_create2")=Yh(Yax 245))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[Paid|Kind].
{ assert(BufA:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Eq).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Ygt start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaC a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yhj pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yijm(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At))Fetch E Xa Fr Space(proj2 Links)U P BufA(Yfh bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old Ca Nest Res(Yta pre a bs tx msg fence first ev Eq Log) (YzZ pre a msg Eq Pack)(YDa pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At)))Nib Sp Pl)as Handler.
unfold Y0t;rewrite Size.
destruct Paid as[Q|Q];rewrite Q in Handler|- *;cbn[Yii6];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_call")=Yh(Yax 241))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_callcode")=Yh(Yax 242))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[Quiet|Kind].
{ assert(BufA:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Eq).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Ygt start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaC a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yhj pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yijn(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At))Fetch E Xa Fr Space(proj2 Links)U P BufA Quiet Time Bl Gap End Old Ca Nest Res(Yta pre a bs tx msg fence first ev Eq Log) (YzZ pre a msg Eq Pack)(YDa pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At)))Nib Sp Pl)as Handler.
unfold Y0t;rewrite Size.
destruct Quiet as[Q|Q];rewrite Q in Handler|- *;cbn[Yii6];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_delegatecall")=Yh(Yax 244))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:Ypj(strlit "op_staticcall")=Yh(Yax 250))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[IsDestruct|Kind].
{ assert(Fetch255:eval a Yar=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Ygt start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaC a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(Yhj pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
unfold Y0t;rewrite IsDestruct;cbn[Yii6];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(Ya2 a(w2w op)))).
assert(Name:Ypj(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg.
destruct(Yijo input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At))Fetch255 E Xa Fr Space(proj2 Links)U P(proj2(proj1 Live)) (Yfh bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old Ca Nest Res(Yta pre a bs tx msg fence first ev Eq Log) (YzZ pre a msg Eq Pack)(YDa pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At)))Nib Sp Pl call z res Site eq_refl Run Good Reg)as(Rz&Stack).
rewrite<-Size in Rz.
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space Stack)))]. }
destruct Kind as[IsStore|[IsSload|[Self|Kind]]].
{ assert(Fetch85:eval a Yar=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
unfold Y0t;rewrite IsStore;cbn[Yii6];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(Ya2 a(w2w op)))).
assert(Name:Ypj(strlit "op_sstore")=Yh guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg.
destruct(Yijp input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak((ev,rec)::tail)ws dir floor packet stop wide sel D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At))Fetch85 E Xa Fr Space(proj2 Links)U P(proj2(proj1 Live)) (Yfh bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At)))Nib Sp Pl call z res Site eq_refl Run Good Reg)as(Rz&Stack).
rewrite<-Size in Rz.
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space Stack)))]. }
{ assert(Fetch84:eval a Yar=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
assert(BufA:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Eq).
unfold Y0t;rewrite IsSload;cbn[Yii6];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(Ya2 a(w2w op)))).
assert(Name:Ypj(strlit "op_sload")=Yh guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg|-*.
destruct(Yijs input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak ws dir floor packet stop wide sel D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At))Fetch84 E Xa Fr Space(proj2 Links)U P Time BufA Old(proj2(proj1 Live)) (Yfh bs tx msg fence first pre a ev Eq Target)Gap Bounds Room(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) (YiZO sel pre a Eq Clear) (Yo8 _ _ _ _ pre a Eq ReadSel)call z res Site eq_refl Run Good Reg)as(St&Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )]. }
{ unfold Y0t;rewrite Self;cbn[Yii6];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(Ya2 a(w2w op)))).
assert(Name:Ypj(strlit "op_selfbalance")=Yh guestFn_op_selfbalance)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg|-*.
assert(O:Yg0 start(Yh guestFn_op_selfbalance)call).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ In(reached_trans _ _ _ _ _ _ At Site))). }
destruct(Yijt bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun p len R=>Incl p len(Base p len R))Room input ctxt s0 k lower call z ev rec res D U P O Nib Sp Pl Bounds ltac:(lia)Entry Fr Space(Yfg a call _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1 Handles)) (Yfh bs tx msg fence first pre call ev Eq Target)Reg Run Good Tz)as(St&Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1 St))))]. }
assert(Whole:forall f,(Ypj f=Yh guestFn_op_balance \/Ypj f=Yh guestFn_op_extcodehash \/Ypj f=Yh guestFn_op_extcodesize) \/ (Ypj f=Yh guestFn_op_extcodecopy/\w2n op=60) ->forall ls rt r z,QJ.entry_call(Ya2 a(w2w op))f nil(Ypj f)ls rt ->let call:=set_locals ls(dec_clock(Ya2 a(w2w op)))in reached Yz a(Ypj f)call ->evaluate(Ypj f,call)=(r,z) ->Yah r ->lower<=clock z -> (YbK call bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes/\Yav call) /\Ycs call -> (YbK z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes/\Yav z) /\Ycs z).
{ intros f Body ls rt res z Enter call Site Run Good Tz((Reg&Cl) &_).
assert(Ba:Yco a root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak a)by exact(conj Nest(conj(conj Xa(conj Res(fun _ _=>eq_refl)))(conj(conj(proj1 Entry)(proj2 Links))Handles))).
destruct(Ygj a a call root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak eq_refl Ba)as(_& (Xc&Rc&_) &LF&Ic).
assert(Bc:Yco call root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak call)by exact(conj Nest(conj(conj Xc(conj Rc(fun _ _=>eq_refl)))(conj LF Ic))).
rewrite Size in Reg|-*.
pose proof(Yo8 dir _ _ _ pre call Eq Limit)as Read.
assert(O:Yg0 start(Ypj f)call).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ In(reached_trans _ _ _ _ _ _ At Site))). }
destruct Body as[Body|(Body&Byte)].
- destruct(YikC bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide ev rec input ctxt s0 k lower call root stack tail l aa ak(Ypj f)z res D U P Nib Sp Pl Bounds Order ltac:(lia)O Room(fun x len R=>Incl x len(Base x len R))Body Bc Run Good Tz(conj(conj Reg(conj Cl(YPA call dir _ _ _ wide Incl Read)))(proj1(proj1 Xc))))as((Rz&Cz&_) &St).
split;[exact(conj Rz Cz)|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(BufC:Yad call ev)by(change(Yad(Yj a)ev);now rewrite Eq).
assert(CopyC:YeD call)by(exact(Copy(or_introl Byte))).
destruct(Yik3 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide ev rec input ctxt s0 k lower call root stack tail l aa ak(Ypj f)z res D U P Nib Sp Pl Bounds Order ltac:(lia)O Room(fun x len R=>Incl x len(Base x len R))Body CopyC BufC Bc Run Good Tz(conj(conj Reg(conj Cl(YPA call dir _ _ _ wide Incl Read)))(proj1(proj1 Xc))))as((Rz&Cz&_) &St).
split;[exact(conj Rz Cz)|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
unfold Y0t;destruct Kind as[Byte|[Byte|[Byte|Byte]]];rewrite Byte;cbn[Yii6];cbv zeta.
- apply(Whole(strlit "op_balance"));left;left;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodehash"));left;right;left;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodesize"));left;right;right;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodecopy"));right;split;[vm_compute;reflexivity|exact Byte].
Qed.
End Driver.
Lemma YW5 {F}(head:state 64 F)msg(small large:word 64->N->Prop):Yjv head msg small ->(forall b len,small b len ->large b len) ->Yjv head msg large.
Proof.
intros Root Ext key K;destruct(Root key K)as(Fit&Query).
split;[exact Fit|intros a W].
destruct(Query a W)as(p&len&R&C);exists p,len;exact(conj(Ext p len R)C).
Qed.
End Qqc.
Module Q1a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfL FrameIterationWork QQ QaH Qac Qb4 QJ QcG QkS QN Qby Qcp.
Import Qbp Qb7 QaP Qa3 Qt4 QbS QaC Qct Qaf Qab Qap QgQ Qlj Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
  Theorem YilR(s:state 64 F)lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->Y0s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->forall x,Qbp.driver_prefix s x ->Yam Yap x=true ->lower<=clock x ->live_history L s x/\L x.
Proof.
intros M Owned Room Init(Finish&Other)iterState Past.
assert(Gf:forall x y,Yj y=Yj x ->G x ->G y).
{ intros x y E(R&W);split;[exact(YgR x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y E W). }
assert(Lf:forall x y,Yj y=Yj x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya9(Yj y)ev rec);now rewrite E]]]]. }
induction Past as[|pre y Prefix IH On0 Iter];intros On Cut.
- split;[exact(Yi1B L s)|exact(Lf s(Ydf s)eq_refl Init)].
- destruct(Yfo _ On0)as(w0&Guard0&NZ&Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1<=clock pre)by lia.
destruct(IH On0 ltac:(lia))as(History&Old).
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
enough(NextLive:L y)by exact(conj(history_next L s pre y History Prefix On0 Iter Old(fun _=>NextLive))NextLive).
destruct(YbN6 driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+assert(Origin:Yd4 L s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
destruct(Finish _ _ Site Done End Cut Origin(Lf _ _ Frame Before))as(Z& [Stop|Next]).
*exfalso;destruct(Yfo _ On)as(w&Guard&Pos&_).
pose proof(YcJ(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
*eapply(Lf fin);[reflexivity|exact Next].
+set(a:=Ybp(YaZ(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YVI a out Body)as(op&Fetch).
assert(Origin:Yd4 L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
assert(Next:L out).
{ destruct(classic(Ye6 a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Cut Origin La)].
destruct La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YH0 a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split;[exact(Yi1D bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a out hp Ma Owned Room Dom Byte Ptr K W Ga)|exists ev,rec;auto]. }
eapply(Lf out);[reflexivity|exact Next].
Qed.
End Driver.
End Q1a.
Module Q0O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgl Qdz QKF QU FrameIterationWork QQ QaH Qac Qb4 Qlj QcSQ QcG QN Qcp.
Import Qne QMd QsB Qup QcSW QfJ QcSh Qdv Qab QcSj Qb3 QaD Qas QcSk Qe9 QcSm QcWo QzU QcWr QMm QJ QaG QcWs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
  Definition YilS(s:state 64 F)lower:=forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Yd4 L s a lower ->L a ->forall ep,evaluate(Qdz.epilogue_call,a)=(None,ep) ->lower<=clock ep ->forall frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames ->YAP a dir(w2n tx).
Theorem YilT s lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbW bs tx log bo arr floor -> (forall a,Yd4 L s a lower ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) ->YilS s lower -> (forall a,reached driver s Ybo a ->YbC a log ->YGc a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybo) ->YiND bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->Y0s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M Owned Room Cover Bounds Storage Sites Publish(Child&Dispatch).
split;[|exact Dispatch].
intros a b At Done E Cut Origin(Ga&Sa).
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(YeuV a b Done E)as(ep&_&Epi&Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_&Run)|(_&_&Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct(Storage a Origin)as(frames&Head).
pose proof(Sites a b At Done E Cut Origin(conj Ga Sa)ep Epi Time frames Head)as Keep.
destruct(YiNs a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)as(Links&Protected&Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_&_&_&address&lo&prior&Low&State&Floor&Gap).
assert(Active:Yks a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros p R;exact(N.le_trans _ _ _ Low(Floor p R))]. }
exact(YiNz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep frames Cover Room Ma(proj2 Ga)Bounds Head Epi(YiO5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep(fun b len K=>Cover b len(or_introl K)) (YiO7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep address Ma(proj2 Ga)Bounds Active(proj2(proj1 Ga))Keep)) (proj1 Ga)). }
destruct Exit as[(_&Run)|(Kind&Path&Arm)].
- split;[|left;exact(YbMy ep b Run)].
exact(YiMu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep b(YI _ _ _ _ Epi Ma)Owned Room Run Ge).
- assert(Restore:YiXu ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygx).
{ intros q args site ls rt rv z Hit Here Enter call Ev TimeZ Reg Lnk Different.
pose proof(YiY3 bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed.
destruct Sa as(ev&rec&Fr&_&_&Act&_).
assert(Ae:YF ep ev).
{ unfold YF;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(YiY4 bs pl rows n bo arr tx log buf dir msg fence first ep call floor(YI _ _ _ _ Epi Ma)Bounds Seed(Yfey ep site call eq_refl(@YiYF F ep ev q site args(YI _ _ _ _ Epi Ma)Ae Fr Hit Here))). }
assert(Names:YbC a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yi0w a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybo Ygx ep Path(Publish a At Names))as All.
exact(Child a b At Done E Cut Origin(conj Ga Sa)ep Epi Kind Arm Ge Protected Path(YiXv ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygx(YI _ _ _ _ Epi Ma)Cover Room Bounds Restore)All).
Qed.
End Driver.
End Q0O.
Module Qcei.
Import QY Qah Qn8 QcXW QcRB QbD Qab Qbp QcQK QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD QeJ Qf3 Qas Qb2 Qgl QU Qdv QfD Qan QaF FrameIterationWork Qa3 QaG QmE QaP QQ QaH Qb7 Qai Qb4 Qaj Qqt Qmg QhK Qo1 Qn6 QqK Qim Qi4 Qjx QcG Qb0 QaR QN Qgn QG Qaz Qcp.
Import QpX Qn4 Qoz QcQK QcRB QgQ Qbp Qbu Qa2 QbL QfI QcU5 QpB QfJ QJ QcJ Q1a Qlj QnZ QcSW QWu Q0O Qne Qzq QdZ Qh4 Qb3 Qdz Qcs QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
  Theorem YilU input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->code start=Yi ->reached QG.entry_call start driver s ->Yis start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall x,reached driver s Yce x ->YbC x log) ->Y7 s bs tx msg fence first owns ->Yjv s msg owns -> (Yoy(Ydf s) ->Yp2 s bs msg(Ydf s)) -> (forall child,YF s child ->Ybi s child msg) -> (forall ev,YF s ev ->Ybw s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Yny owns s ->YBj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower -> (lower+1<=clock s ->YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf s)) ->YkT s lower L -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 L s a lower ->L a -> (List.In(w2n op)Yf2 ->YiGr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->Ybe start pl ->Yg0 start driver s -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->L s -> (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<=clock b ->Yd4 L s a lower ->L a ->forall ep,evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->evaluate(Ygx,ep)=(None,b) ->G ep ->YiNB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) ->YilS bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower ->forall x,Qbp.driver_prefix s x ->Yam Yap x=true ->lower<=clock x ->live_history L s x/\L x.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch Nib Under SubR Init Inputs Restore.
pose proof Dispatch as Dispatch0;clear Dispatch.
assert(Dispatch:(forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 L s a(lower+1) ->L a -> (List.In(w2n op)Yf2 ->YiGr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower))).
{ intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O.
exact(Dispatch0 a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Yms _ _ _ _ O)). }
assert(Map:mapped start)by exact(conj Code(YQ _ _ _ D)).
pose proof(YiNQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
pose proof(Yia4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch)as Step.
destruct(Ycd _ _ _ U P)as(Up&Sp).
assert(Earlier:YiNL start s(lower+1+1)bs tx msg fence first(payment_history L s)).
{ intros x y j Past On Run Next Lx Ly Time;exact(Step x y j Past On Run Next Lx Ly ltac:(lia)). }
destruct(Seeds lower(N.le_refl _))as(Ready&Auth&Prologue&Seed&Light&LaunchReady&Layout&Clean).
assert(Heads:forall x,live_history L s x ->Yam Yap x=true ->lower+1+1<=clock x ->YhM start s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(proj2(Yia2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s(lower+1)D Up Sp(fun h B=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _ _ _ Earlier _)).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intro T;exact(Entry ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Cut&Same&Hist)Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(EarlierTime:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia) (ex_intro _ pre(conj Past(conj On(conj EarlierTime(conj Same Hist)))))Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
assert(Ext:forall x,live_history L s x ->Yam Yap x=true ->lower+1<=clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x).
{ intros x0 Hist0 On0 Time0.
refine(Y0x input ctxt s0 k s(lower+1)bs pl rows n bo arr tx log buf msg fence first L D At _ _ Entry(fun x Hist On Time=>proj1(proj2(Heads x Hist On Time))) (YiSc input ctxt s0 k s(lower+1)bs pl rows n bo arr tx log buf msg fence first L D At Up Sp(N.le_trans _ _ _ Sponge Low)_ _(YiSf start s lower bs pl rows n bo arr tx log buf msg fence first L Map Fuel _ _))x0 Hist0 On0 Time0).
1,3:exact(proj1 Geo).
1,2:destruct Geo as(_&A&B&C&_);lia.
- intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e&r&tail&root&stack&Exec&_&_&_&_&Buf&_).
change(Yad(Yj a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YF in E,Active.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in Active;injection Active as<-;exact Buf.
- refine(YiWj input ctxt s0 k s lower lower bs pl rows n bo arr tx log buf msg fence first floor owns _ D At(N.le_refl _)Up Sp Bound Geo(N.le_trans _ _ _ Sponge Low)Query0 Journal _ Heads Light LaunchReady _(YiXn input ctxt s0 k lower lower s bs pl rows n bo arr tx log buf msg fence first floor _ D Layout Up Sp Clean At(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))).
+intros z((R&Link) &_).
exact(conj(proj1 R)(conj(YeA z bs tx msg fence first _ owns(proj1 R)Sub)Link)).
+intros x Past On Time X Hx a u op Same Path Fetch No W Call T.
exact(Pass x Past On ltac:(lia)X Hx a u op Same Path Fetch No W Call ltac:(lia)). }
assert(Chained:forall x,live_history L s x ->Yam Yap x=true ->lower+1<=clock x ->exists ev rec tail,YaC x ev rec tail).
{ intros x Hist On Time.
destruct(proj1(proj1(proj2(Yia2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Step Dispatch)x Hist On Time)))as(ev&rec&tail&root&stack&Exec&_&Spill&_).
pose proof(proj1 Exec)as(E&Cur&_);exists ev,rec,tail;exact(conj E(conj Cur Spill)). }
assert(Stored:forall a,Yd4 L s a lower ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x&Past&On&Time&Same&Hist).
destruct(Chained x Hist On Time)as(ev&rec&tail&Chain).
exists((ev,rec)::tail);exact(Yf0 bs pl rows n bo arr tx log buf msg fence first x a _ Same(Ext x Hist On Time ev rec tail Chain)). }
assert(Sites:Y0s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower).
{ refine(YilT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower M Own Room SubR Geo Stored Restore _ _).
- intros a Hit Names.
refine(YHW input ctxt s0 k lower Ybo a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U P Nib Sponge Low Arr Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ At Hit)Room).
+split;reflexivity.
+destruct Under as(o&Reach&Dr);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Dr Hit)).
- refine(YiNI input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns driver s s D U P Digit Nib Sponge Low Floor Arr Under At _ Room SubR Bound Geo Empty Target _);[constructor|].
refine(YiXr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance _(conj Fuel(conj Step(conj Inputs Dispatch0)))).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
exact(YilR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower M Own Room Init Sites).
Qed.
End Driver.
End Qcei.
Module Qcej.
Import QcXU Qbp Qa3.
Import Q2V SiteTracker QcST.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qup Qas QZ QjO Qcs FrameIterationWork Qa3 QaP QaH Qac QJ Qab QcWv QcX2 Qlj Qne QhK QgQ QfI QcG QN Qcp.
Import QcXB Q5F Qap Qby QaG QT QcX8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QqG QcXO Qtd QXe Q4s QR9 Qbxf.
Local Opaque guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Lemma YilV lower fin child rec parent prev:YGz fin child rec parent prev ->Yl fin parent 216=panSem.Word(n2w 0) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yl mid parent 216=panSem.Word(n2w 0)) ->YiZv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns fin lower ->YiZj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns fin lower.
Proof.
intros Facts Zero Room Rows.
destruct Facts as(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38).
intros site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Reg.
destruct(YB9 f)eqn:Kind;try exact Logic.I.
- apply YhHD in Kind;subst f;intros ev Active.
destruct(Yg6j fin x site args rec parent prev hp ew H1 H3 H5 H7 H11(or_introl Zero)H10 H9 H15 H16 H17 H31 H32(fun sn mid A B C R=>match H33 sn mid A B C R with conj Pl(conj Room(conj Heap _))=>conj Pl(conj Room Heap)end)H34 H35 Lex Here)as(Parent&_&Write).
unfold YF in Parent,Active;rewrite Parent in Active;injection Active as<-;exact Write.
- apply YhHE in Kind;subst f.
exact(Yeu3 x z args body ls rt r(path_mapped _ _ _ _ H1(Y8 _ _ _ _ Lex))Enter Eval End(Yg6R fin x site args rec parent H1 H3 H4 H7 H25 H30 Lex Here)).
- intros Choice ev Active;destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret.
+apply bool_decide_spec in Ret;subst f;intro Nonliteral;left.
refine(YiZo fin x site args rec parent ev H1 H3 H5 H7 Zero H31(fun ds a T E R=>proj1(H32 ds a T E R))_ H34 Lex Here Active Nonliteral).
exact Room.
+refine(Rows site f args x body ls rt r z _ Lex Here Enter Eval End Cut Reg ev Active).
unfold YiZh in Choice;rewrite Ret in Choice;cbn in Choice.
apply orb_true_iff in Choice as[T|T];apply bool_decide_spec in T;auto.
Qed.
End Driver.
End Qcej.
Module Qcek.
Import QceY QcXU Qia Qcej Qlx QaU QbL Qbp Qa3.
Import Q2V SiteTracker QcST.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qup Qas QZ Qgl Qdz QU Qcs QfD FrameIterationWork Qa3 QaV QaP QQ QaH Qb4 QJ Qab QcWv QcX2 Qlj Qne QhK QgQ QfI QcG QY QN Qcp.
Import QG QcXB Q5F Qap QaU Qby QT QcX8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QqG Qtd Qai.
Local Opaque guestAst.
Import QcXU QM9 Qd2 QqG Qa3 Qbp.
Lemma actual_child_path {F}(mid ep:state 64 F):Ya mid(strlit "done")(n2w 1) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo mid Ygx ep.
Proof.
intros Done Epi Kind.
assert(On:eval mid YzP=Some(ValWord(n2w 1)))by(cbn[YzP Ybo YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(Phase:reached Ybo mid YIp mid).
{ change(reached(If YzP YIp panLang.Skip)mid YIp mid).
eapply reached_child;[apply reached_root|exact(branch_run YzP YIp panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybo mid(Seq Qdz.epilogue_call YWR)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Ch:reached Ybo mid YWR ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
eapply reached_child;[exact Ch|];exact(branch_run Yl5 YoO Ygx ep(n2w 0)Kind).
Qed.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition finish_rows_inputs(start s ep:state 64 HostMemory.HostMemory)lower:=forall pre,live_history L s pre ->Yam Yap pre=true ->lower+1<=clock pre ->YhM start s bs pl rows n bo arr tx log buf msg fence first L pre ->forall en r z,reached Ygx ep Qcs.finish_body en ->child_run YI4(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->Yj en=Yj ep ->Yk4 pre en ->mapped en ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower+1<=clock z ->G en ->forall child rec parent prev,YGz en child rec parent prev ->Yl en parent 216=panSem.Word(n2w 0) ->YiZv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Lemma YilW input ctxt s0 k lower head a ep b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(lower+1) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YwX start lower ->mapped head ->reached QG.entry_call start driver head ->reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower+1<=clock b ->Yd4 L head a lower -> (forall u,live_history L head u ->Yam Yap u=true ->lower+1<=clock u ->YhM start head bs pl rows n bo arr tx log buf msg fence first L u) ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->evaluate(Ygx,ep)=(None,b) ->finish_rows_inputs start head ep lower ->YiZl bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head ep lower.
Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Kind Arm Rows pre Hist On Cut Head en r z Here Edge Entry Through Men Body Flow Low Ge.
destruct(Ycd _ _ _ U P)as(Up&Sp).
destruct(YilK input ctxt s0 k lower head a ep b en z r L D Layout Up Sp Clean M Root Hit Done Run Time Origin(fun u H O T=>proj1(proj1(Heads u H O T)))Epi Arm Edge Body)as(Stack&child&rec&parent&prev&Facts&Zero&Room).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Hit(reached_trans _ _ _ _ _ _(actual_child_path a ep Done Epi Kind)Here)))as Visit.
assert(End:lower+1<=clock z).
{ pose proof(YaP _ _ _ _ Here)as T;rewrite Arm,Body in T;cbn[snd]in T;lia. }
split;[|exact Stack].
exact(YilV bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower en child rec parent prev Facts Zero Room(Rows pre Hist On Cut Head en r z Here Edge Entry Through Men Body Flow End Ge child rec parent prev Facts Zero)).
Qed.
End Driver.
End Qcek.
Module Qcel.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac Qaq QN QT Qgu Qdx Qbf Qaj Qab QQ QJ.
Open Scope N_scope.
Import QPs Qfz QpI SiteTracker Qac.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Import Q9h QjO.
Definition YilX f:=bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt") ||bool_decide(f=strlit "state_restore") ||bool_decide(f=strlit "create_finish").
Definition YilY(p:prog 64):bool:=match p with|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&Yfm YecA(YFY YilX)h|_=>base_leaf p end.
Example creation_checked:Yfm YilY(YFY YilX)YcH=true.
Proof. vm_compute;reflexivity. Qed.
Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yj y=Yj x ->P x ->P y.
Hypothesis store:forall de dv,Yec9(panLang.Store de dv)=true ->ProofBatch0063.Qfz.Yyn root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,YilX f=true ->YJ site f args ->Yhc root start P site f args.
Local Lemma checked_finish_phrase leaf q: (forall p,leaf p=true ->ProofBatch0063.Qfz.Yyn root start P p) ->Yfm leaf(YFY YilX)q=true ->ProofBatch0063.Qfz.Yyn root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Route))as Ms.
refine(YEx q s P leaf(YFY YilX)Ms(fun x y _=>transfer x y)_ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(Yqu _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(Yqu _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M(Y8 _ _ _ _ Path)))as C.
destruct En as(vs&_&Lookup&_);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D&_&B&_).
exact(transfer x t(Yb3 5 f Read vs body ls rt Lookup(set_locals ls(dec_clock x))t o C R)D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.Qfz.Yyn root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(transfer x z);[|exact D|exact B|exact L].
exact(YdJ _(Yb3 5)p Read x z r(proj1(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)))E).
Qed.
Theorem YilZ:ProofBatch0063.Qfz.Yyn root start P YcH.
Proof.
refine(checked_finish_phrase YilY _ _ creation_checked).
intros p Test.
assert(Cases:base_leaf p=true \/exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args/\ tag=strlit "EvmErr" /\f=strlit "create_finish" /\Yfm YecA(YFY YilX)h=true).
{ destruct p;try(left;exact Test).
destruct o as[[[a|] [[tag[key h]]|]]|];try(left;exact Test).
cbn[YilY]in Test;apply andb_true_iff in Test as[T H];apply andb_true_iff in T as[T F0].
apply bool_decide_spec in T,F0;right;exists tag,key,h,m,l;auto. }
destruct Cases as[B|(tag&key&h&f&args& -> &Tg& -> &H)].
- exact(lexical_read p B).
- subst tag;apply ProofBatch0078.Q9h.lexical_handled_call;[exact framed|reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase YecA h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[Yec9]in S;try discriminate S;now apply store.
Qed.
End Effects.
End Qcel.
Module Qcem.
Import Qab Qcel QjO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcK Q2V QPs Qcs QbQ QbP QaV Qzp QQ Qrv Qka Qac Qaq QJ QaU Qaj Qlj Qne QcKc Qfz QcG QN QT5 QoD SiteTracker QcI Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Definition Yila(en:state 64 F)lower(watch:word 64):=forall site f args x body ls rt r z,(f=strlit "state_restore" \/f=strlit "create_finish") ->lreach Qcs.finish_body en site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->G call ->memory call watch=memory en watch ->G z/\memory z watch=memory call watch.
Theorem Yilb(en z sn mid:state 64 F)r lower watch:mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=scratchStart ->Yi10 en bs tx msg fence first ->Yila en lower watch ->evaluate(Qcs.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en ->lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->evaluate(YcH,sn)=(None,mid) ->memory mid watch=memory en watch.
Proof.
intros M EmptyAtEntry Owned Room BelowWatch(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Other Run Flow Cut Init Path Same0 Prefix.
set(Hold:=fun x:state 64 F=>G x/\memory x watch=memory en watch).
set(step:=fun x y=>Hold x ->Hold y).
assert(Scratch:forall p x y o,mapped x ->Yetp x y ->evaluate(p,x)=(o,y) ->step x y).
{ intros p x y o Mx Effect E(Rx&Same).
split;[exact(YiN3 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p x y o Mx Owned Room Effect E Rx)|].
exact(eq_trans(proj2 Effect watch BelowWatch)Same). }
set(P:=fun x:state 64 F=>exists y,mapped y/\Hold y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Hold x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->Hold x).
{ intros x(y&My& ((Ry&W) &Same) &E&D&B);injection E as Mem Gl.
split;[|now rewrite Mem].
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
refine(Yi1D bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h My Owned Room D B Ptr _ _(conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcs.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.Qfz.Yyn Qcs.finish_body en P YcH).
{ refine(YilZ Qcs.finish_body en P M Move _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros de dv H x o y Lex Px E Out;pose proof(Y8 _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
split.
2:{ destruct(YfQo en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev&Ev&Fr).
destruct(Yse _ _ _ _ _ At EmptyAtEntry)as(empty&Name).
intros a Low;cbn[Yec9]in H;destruct(Ykr de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&m&Dst&Val&Write& ->)];[reflexivity|].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YZD _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(YdhM _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);refine(YEB _ _ _ _ _ _ _ Write).
rewrite(Yd9U x de k ev dst Off Ev Dst);cbn;split;[apply(Yrv ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Y8 _ _ _ _ Lex)as At.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YI _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
intros R;assert(Choice:YRC x f args \/step(set_locals ls(dec_clock x))y).
{ assert(Cases:YB9 f=finish_local \/f=strlit "state_restore" \/f=strlit "create_finish").
{ unfold YilX in Pick;repeat rewrite orb_true_iff in Pick.
destruct Pick as[[[H|H]|H]|H];apply bool_decide_spec in H;subst f;auto;left;reflexivity. }
destruct Cases as[Local|Mut].
- left;unfold YRC;rewrite Local;exact(YfQo en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- right;intros(Rg&Same).
destruct(Other site f args x body ls rt o y Mut Lex Here Enter Body End(Time _ _ _ _ Inside Body)Rg Same)as(Gy&W).
exact(conj Gy(eq_trans W Same)). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Scratch body(set_locals ls(dec_clock x))y o Mx(Yeu1 x y f args body ls rt o Mx(Yse _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
assert(Ps:P sn).
{ apply(Move en sn);[exact(f_equal(@Yx F)Same0)|exact(f_equal(@memaddrs 64 F)Same0)|exact(f_equal(@be 64 F)Same0)|exact(Intro en M(conj Init eq_refl))]. }
exact(proj2(Get mid(Plan sn None mid Path Ps Prefix I))).
Qed.
End Body.
End Qcem.
Module Qcen.
Import Qcem QcWv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qas Qgl Qdv QcK Qb3 Q2V Qcs QbQ QbP QQ Qac QJ QcWo QcWp QcWn QMd QcKb Qne QcKc QcG QY QN Qau SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import extra.
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Theorem Yilc initial(ep en:state 64 F)lower base len watch:mapped initial ->reached QG.entry_call initial Ygx ep ->mapped ep ->reached Ygx ep Qcs.finish_body en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbW bs tx log bo arr floor ->YiXu ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygx ->YGc ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ygx ->Yi10 en bs tx msg fence first ->88<=w2n base ->24<=len ->w2n base+len<=w2n tx ->YD base len watch ->YiYL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower watch ->Yila bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Low Size High Cell Create site f args x body ls rt o y Pick Lex Here Enter call Body End Time R Same.
pose proof(Y8 _ _ _ _ Lex)as At.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct Pick as[->| ->].
- split.
+exact(YiXv ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygx M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+exact(YiXw ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygx M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R base len Low Size High watch Cell).
- assert(Other:YiN7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y(strlit "create_finish")args).
{
destruct(Yi0z en x site args rec kid bs tx msg fence first body ls rt(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac&Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+pose proof(Ybz _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(YiN8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns initial site x body ls rt(strlit "create_finish")args o y lower M0(reached_trans _ _ _ _ _ _ Root Hit)Here Time Mx Owned Room(Yse _ _ _ _ _ At Empty)Enter Body End(Yi0w ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ygx body _ Inside All)Other R).
+exact(Create site args x body ls rt o y Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End Qcen.
Module Qceo.
Import Qae.
Import QgQ QcXT QiV Qcem Qcen QcWv Qq1 QcXJ Q9b QhK Qup Qa4.
Import SourceSemantics.
Import QaP Qbp Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaD Qas Qgl Qdz QU Qdv Qb3 Qcs QfD FrameIterationWork QQ QaH Qac Qb4 QJ Qab QcSh QcSm QcSj QcSk QkD Qlj Qne QfJ QcJ QcG QN Qau Qcp.
Import QnZ QcWn QcKc QbP QbQ QY QcWq QcWo QcWr QMd QcWs QMm QG QaG.
Import QcWt SiteTracker.
Import Qaz QcWu Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Theorem creation_covered start s lower(sel:word 64->N->Prop):mapped start ->reached QG.entry_call start driver s -> (forall a,reached driver s Ybo a ->YbC a log ->YGc a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybo) -> (forall base len,sel base len ->88<=w2n base/\24<=len) ->(forall base len,sel base len ->owns base len) ->mapped s ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n arr+128 -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbW bs tx log bo arr floor -> (forall a,Yd4 L s a lower ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) ->finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel -> (forall x,live_history L s x ->Yam Yap x=true ->lower+1<=clock x ->YhM start s bs pl rows n bo arr tx log buf msg fence first L x) ->forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower+1<=clock b ->Yd4 L s a lower ->L a ->YfH dir(w2n arr+128) (w2n tx)sel a ->forall ep,evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo a Ygx ep ->evaluate(Ygx,ep)=(None,b) ->G ep ->Yia0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s ep lower.
Proof.
intros M0 Root Publish Sizes Incl M Room KeyBound Cover Bounds Storage Body Heads a b At Done E Cut Origin(Ga&Sa)Read ep Epi Kind Path Arm Ge pre Hist On T Ready en r z HereEn Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero Kid ReadsEn Packet sn mid Lex E0 K Ch R0 Cost.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Storage a Origin)as(frames&Head).
pose proof(Y7j _ _ _ _ _ Read)as Keep.
destruct(YiNs a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)as(Links&Protected&Move).
assert(Frames:Yi10 en bs tx msg fence first).
{ destruct Origin as(x&Past&Enabled&Tick&Same&H).
pose proof(proj1(Heads x H Enabled Tick))as(Bank&Keys).
exact(Yi12 start x a ep en bs tx msg fence first(proj1 Ma)Same Bank(Yi14 bs tx msg fence first x Keys)Epi Kind Entry Protected). }
pose proof(reached_trans _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:empty_word a)by(destruct Sa as(_&_&_&_&_&_&_&Empty&_);exact Empty).
assert(Cov:YfH dir(w2n arr+128) (w2n tx)sel en).
{ apply(Yo8 _ _ _ _ ep en Entry).
exact(YiZY dir tx(w2n arr+128)sel a ep bs pl rows n bo arr log buf msg fence first frames floor Ma(proj2 Ga)Bounds Head Epi Sizes Read). }
enough(C:YfH dir(w2n arr+128) (w2n tx)sel mid).
{ destruct C as(h0&ps&rs&zs&ix&Ptr&Fr&RegionSpan).
exists h0,ps,rs,zs,ix;split;[exact Ptr|split;[exact Fr|]].
intros p len Piece;destruct(RegionSpan p len Piece)as(Pick&RegionBounds).
exact(conj(Incl p len Pick)RegionBounds). }
destruct(YiJY en sn mid Men E0 R0)as(Dom&Grow).
destruct(evaluate_invariants _ _ _ _ R0)as(_&_&Byte&_).
assert(Ms:mapped sn)by(change(mapped(Yj sn));now rewrite E0).
refine(YPz dir tx(w2n arr+128)sel en mid Men Cov _ Dom(eq_trans Byte(f_equal be E0))_ _ _).
- intros h H.
destruct(proj1(proj1 Gn))as(hp&_&_&_&Ptr&_&Max&_).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top&Stop&Gt&_).
exists top;auto.
- rewrite<-(f_equal globals E0:globals sn=globals en).
refine(YbU _ _(YbM _ 18)_ _ sn mid _(proj1 Ms)R0);vm_compute;reflexivity.
- rewrite<-(f_equal globals E0:globals sn=globals en).
refine(YbU _ _(YbM _ 18)_ _ sn mid _(proj1 Ms)R0);vm_compute;reflexivity.
- intros base len Pick LowBase High p Cell.
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp&_&_&_&_&_&Max&_&Tx&Fence&Msg&Fit&_).
change(w2n hp<=scratchStart)in Max;unfold YD in Cell;lia. }
refine(Yilb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z sn mid r lower p Men(Yse _ _ _ _ _ ToEn Empty) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Below Frames _ Run Flow ltac:(lia)Gn Lex E0 R0).
assert(Restore:YiXu ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygx).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(YiY3 bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed0.
pose proof Sa as(ev&slot&Fr&_&_&Act&_).
assert(Ae:YF ep ev).
{ unfold YF;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(YiY4 bs pl rows n bo arr tx log buf dir msg fence first ep call floor(YI _ _ _ _ Epi Ma)Bounds Seed0(Yfey ep site call eq_refl(@YiYF HostMemory.HostMemory ep ev q site args(YI _ _ _ _ Epi Ma)Ae Fr Hit Here0))). }
assert(Names:YbC a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yi0w a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybo Ygx ep Path(Publish a At Names))as All.
refine(Yilc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ep en lower base len p M0(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Path)) (YI _ _ _ _ Epi Ma)HereEn(Yse _ _ _ _ _ ToEn Empty) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Cover Bounds Restore All Frames(proj1(Sizes base len Pick)) (proj2(Sizes base len Pick))High Cell _).
exact(proj2(Body a b At Done E ltac:(lia)Origin(conj Ga Sa)ep Epi Kind Path Arm Ge en r z HereEn Edge Entry Run Flow ltac:(lia)Gn Frames)base len p Pick LowBase High Cell).
Qed.
End Driver.
End Qceo.
Module Qcep.
Import QfL Qap.
Import QcZT QcZU QcX1 Q5F Q9o QcSh QfI QfJ QcKc QiV Qlj Qa3 QaP Qtd QgQ QfD SiteTracker QjO QU QaQ QBa Qct Qas.
Import Qbp QhK QXj Qup QcX4 Qbh4 Qdz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qdv Qcs Qaa QaG Qcj QQ QaH Qac Qb4 QJ Qab QcX8 Q60 QhO QcG QkS QN Qaz Qcp Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Theorem Yild start head lower:mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yq0 u v/\Yav v)) ->forall a ep en z result child rec parent prev,Yd4 L head a lower ->L a -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x) ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->reached driver head Qcs.finish_body en ->mapped en ->Yav en ->evaluate(Qcs.finish_body,en)=(result,z) ->lower<=clock z ->YGz en child rec parent prev ->forall sn mid,lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->evaluate(YcH,sn)=(None,mid) ->lower<=clock mid ->YiYZ en mid child rec parent prev[]bs tx msg fence first/\YiYc en mid bs tx msg child.
Proof.
intros M Owned Room Bound Geo Setter a ep en z result child rec parent prev(x&Past&On&Tick&Same&Hist)Ga Heads Storage Epi Test Entry Site Me Links Run Time Facts sn mid Path Eq Kind Pre Cut.
pose proof(Heads x Hist On Tick)as Active.
pose proof Active as((Bank&Keys) &Packet&_&Journal).
pose proof(path_mapped _ _ _ _ M(Yck head x Past))as Mx.
assert(Ma:mapped a)by(change(mapped(Yj a));now rewrite Same).
assert(Lx:L x).
{ destruct Ga as((R&W) &ev&slot&Fr&Small&Gap&Stack).
split;[split;[exact(YgR a x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Same)R)|exact(Ycc a x(eq_sym Same)W)]|].
exists ev,slot;refine(conj Fr(conj Small(conj Gap _))).
change(Ya9(Yj x)ev slot);rewrite<-Same;exact Stack. }
assert(High:Yk4 x en/\Yk4 a ep).
{ destruct Bank as(ev&slot&tail&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(A&C&_).
pose proof(Storage x Hist On Tick ev slot tail(conj A(conj C Spill)))as Head.
destruct(YiNs a ep bs pl rows n bo arr tx log buf msg fence first _ floor Ma Geo(proj2(proj1 Ga)) (Yf0 _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)Epi)as(_&Protected&_).
exact(conj(YpL x a en(Ynq x a Same) (YpL a ep en Protected(Ynq ep en Entry)))Protected). }
destruct High as(High&Protected).
destruct(Y0N start x ep en Bank Test Entry High)as(kid&slot&par&prev0&kind&pm&tail&Parent).
pose proof Parent as(Chain&_&_&Fc&Low&Gap&Ahead&Fr&RoomP&Act&Cur&Link).
destruct Facts as(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&_).
unfold YF in Act;rewrite Act in H2;injection H2 as<-.
rewrite Cur in H3;injection H3 as<-.
rewrite(proj1 Link)in H4;injection H4 as<-.
destruct(Yiel en sn slot kid par prev0 kind pm Path Cur Act Link)as(Ch&Tag&Msg).
unfold Ya in Tag,Kind;rewrite Tag in Kind;injection Kind as ->.
assert(Output:holds(suspended_output par slot)(memory x)).
{ refine(holds_local _(memory en)(memory x)_ H26).
intros q[(i&I& ->)|(i&I& ->)];symmetry;apply(proj1 High);change(w2n Yy)with scratchStart;destruct Fr as(_&End&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yq by(cbn in I;lia);lia. }
destruct(YiYU start x a ep en kid slot par prev0 tail(n2w 2)pm bs pl rows n bo arr tx log buf msg fence first floor Mx Bank Parent Packet(Journal Past Lx x eq_refl)Geo(Storage x Hist On Tick kid slot _ Chain)Same Epi Entry Output)as(Park&Ready).
pose proof(Yi12 start x a ep en bs tx msg fence first(proj1 Ma)Same Bank(Yi14 bs tx msg fence first x Keys)Epi Test Entry Protected)as Frames.
assert(Effect:YiYd en bs tx msg fence first kid slot par prev0 pm lower).
{ refine(YiYs start x en bs pl rows n bo arr tx log buf msg fence first floor kid slot par prev0 pm tail lower Me Bank High Parent Links Geo Ready Park Frames _).
intros s t _ _ _ _ _ _ _ Ret.
exact(Yiej bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head lower M Owned Room Bound Geo Setter x a ep en z result kid slot par prev0 pm tail Past Lx Active Same Epi Entry Me High Site Parent Run Time t Ret). }
destruct(Effect sn mid(Y8 _ _ _ _ Path)Eq Tag Ch Msg Pre Cut)as((Words&Kept&Move&Parked) &Reads&_).
split;[|exact Reads].
split;[exact Words|split;[exact Kept|split;[exact Move|]]].
intros p r[I|[]];injection I as Eq1 Eq2;subst p r;exact(Parked par prev0(or_introl eq_refl)).
Qed.
End Driver.
End Qcep.
Module Qceq.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import FrameIterationWork Qa3 Qdc Qbp QaP QaH QJ QfF QN.
Import Qev Qag Qb5 QgQ Qab Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example directory_checks:forallb(entry_ok(strlit "bal_accounts")Yht)(functions guestAst)=true/\ keeps_key(strlit "bal_accounts")Yht YR=true/\ forallb(entry_ok(Yag false)Yht)(functions guestAst)=true/\ keeps_key(Yag false)Yht YR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qtx QlT QdO.
  End Qceq.
Module QX0.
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
Import QXk QZ Qat QaL Qbg Qwm QaT.
Open Scope N_scope.
  Definition YAF {F}(s:state 64 F)bs v:=exists tab nodes next(i:word 64),Yl s bs 32=panSem.Word tab/\ Yan s tab 40 nodes/\Yan s tab 64 next/\ 0<w2n i<w2n next/\YfZ s nodes i 24(n2w 20*n2w 8)%w/\YfZ s nodes i 8 v.
Lemma Yile(P:table_instance->Prop) (xs:list table_instance):exists ys,forall q,List.In q ys<->List.In q xs/\P q.
Proof.
induction xs as[|r xs(ys&Y)].
- exists nil;intros q;cbn;tauto.
- destruct(classic(P r))as[Yes|No].
+exists(r::ys);intros q;cbn;rewrite Y;split.
*intros[<-|[I Q]];auto.
*intros([E|I] &Q);auto.
+exists ys;intros q;rewrite Y;cbn;split;[tauto|].
intros([<-|I] &Q);[contradiction|auto].
Qed.
Theorem Yilf {F}(s:state 64 F)hp owns bs tx arr old others later:Yh7 s hp owns bs tx arr old others ->YtT s hp bs later old others ->exists prior,YtT s hp bs later old prior/\ (forall q,List.In q prior ->List.In q others/\Yaw q=32/\ YaB s hp q/\YAF s bs(Yo q)) /\ (forall q,List.In q prior ->Yau owns q/\Yau(YEz bs arr)q) /\ (forall r q,List.In r prior ->List.In q prior ->Yo r<>Yo q ->Yau(YV r)q).
Proof.
intros(_&_&_&_&_&_&_&_&Group&_&Gap&_)Prior.
destruct(Yile(fun q=>Yaw q=32/\YaB s hp q/\ YAF s bs(Yo q))others)as(prior&Pick).
exists prior;split.
- intros bw Slot;destruct(Prior bw Slot)as((nodes&next&Ns&Nx&Targets) &Links).
split;[|exact Links].
exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i v Index Tag Value.
destruct(Targets i v Index Tag Value)as((q&I&Addr&Width&Ready) &Low).
split;[|exact Low];exists q;split;[|auto].
apply Pick;refine(conj I(conj Width(conj Ready _))).
rewrite Addr;exists bw,nodes,next,i;auto 8.
- split;[intros q;apply Pick|split].
+intros q I;apply Pick in I.
pose proof(in_or_app old others q(or_intror(proj1 I)))as J.
exact(conj(proj2(proj1 Group q J))(Gap q J)).
+intros r q I J E;apply Pick in I;apply Pick in J.
exact(proj2 Group q r(in_or_app _ _ _(or_intror(proj1 J))) (in_or_app _ _ _(or_intror(proj1 I)))(fun Eq=>E(eq_sym Eq))).
Qed.
End QX0.
Module QWf.
Import Base Classical.
Import words.
Import panSem.
Import Q9B QX0 QQf QcC Qat.
Open Scope N_scope.
  Lemma Yilg {F}(s:state 64 F)bs arr hp q c len:Yhac s bs arr ->YAF s bs(Yo q) ->YaB s hp q ->YV q c len ->w2n arr+128<=w2n c.
Proof.
intros((bw&Slot&ns&nx& (_&Nodes) & (_&Next) &Values) &_) (tab&ns0&nx0&i&Row& (_&Nodes0) & (_&Next0) &It&Leaf&Value)Ready Seg.
rewrite Slot in Row;injection Row as<-.
rewrite Nodes in Nodes0;injection Nodes0 as<-.
rewrite Next in Next0;injection Next0 as<-.
exact(N.le_trans _ _ _(Values i _ It Leaf Value) (YtX s hp q c len(YaQ s hp q Ready)Seg)).
Qed.
End QWf.
Module Qcer.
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
Import QXk QZ Qa9 Qb9g Qabz Qat Qks QlC Qaa Qau Qdr QT.
Open Scope N_scope.
  Theorem Yilh {F}(s t:state 64 F)hp stop bs tx old others rows peers outer:YtT s hp bs tx old others ->Yl s bs 32=panSem.Word(Yo outer) ->Yl t bs 32=Yl s bs 32 ->List.In outer old ->YaB s hp outer -> (forall r,List.In r rows ->Yo r=Yo outer ->r=outer) ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->Ycf(YV outer)s t -> (forall r,List.In r others ->Yaw r=32 ->YaB s hp r ->w2n(Yo r)<w2n tx ->List.In r peers/\Ycf(YV r)s t) ->YtT t stop bs tx rows peers.
Proof.
intros Prior Slot Field I Ready Unique Grow Dom Byte Keep Carry bw Name.
rewrite Field,Slot in Name;injection Name as<-.
destruct(Prior _ Slot)as(Entries&Links).
split.
- refine(YeHv t _ _ _ _ _(Y50 s t hp outer _ _ Ready Entries Dom Keep)).
intros v((q&J&Addr&Width&Good) &Low).
destruct(Carry q J Width Good ltac:(now rewrite Addr))as(Hit&Same).
split;[|exact Low].
exists q;refine(conj Hit(conj Addr(conj Width _))).
destruct Good as(Base&Key&Stride&Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(Ygu s t hp stop _ _ _(table_lanes q)_ Contents Grow Key eq_refl Dom Byte Same).
- intros r J Eq;rewrite(Unique r J Eq).
destruct(Links outer I eq_refl)as[Zero|(pos&next&live&tag&slots&root&P&Linked)].
+left;unfold YeB,Yl in*.
destruct Ready as(Base&Key&Stride&Contents).
destruct(Yh1 s hp _ _ _ _ Contents Base Stride(Yo outer)88(or_introl(conj eq_refl eq_refl)))as(_&_&End).
rewrite<-Zero;apply(Keep(Yo outer)88);[left;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+right;exists pos,next,live,tag,slots,root;split;[exact P|].
destruct Ready as(_&Key&_&_&Al&_).
exact(Yd5x s t outer pos next live tag slots root Al Key Dom Byte Keep Linked).
Qed.
End Qcer.
Module Qces.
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
Import QXk Qcer QZ Qat Qb9f Qwm Qr3 Qc62 Qyg QcC QcF QlC QGa Qzj Qc9i QQ QG QJ Qtz QdB Qab Qa9 QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yili {F}(s:state 64 F)hp(owns:word 64->N->Prop)bs tx arr old others prior:Yh7 s hp(fun b n=>owns b n \/Yc9 prior b n)bs tx arr old others ->owns bs 80 ->owns tx 72 -> (forall r,List.In r prior ->YaB s hp r/\Yau owns r/\Yau(YEz bs arr)r) -> (forall r q,List.In r prior ->List.In q prior ->Yo r<>Yo q ->Yau(YV r)q) ->exists peers,Yh7 s hp owns bs tx arr old peers/\ (forall r,List.In r others ->List.In r peers) /\ (forall r,List.In r prior ->Yaw r=32 ->List.In r peers).
Proof.
intros(H&A&Max&Bs&Ts&Old&Fresh&Ready&Group&ND&Gap&Bounds&K&L&T&_)OB OT Good Pair.
destruct(YhUy s hp owns(old++others)prior Group ND(fun r I _=>conj(YaQ s hp r(proj1(Good r I)))(proj1(proj2(Good r I))))Pair)as(xs&All&Unique&Sub&Cover).
exists(others++xs);split.
- unfold Yh7;rewrite !app_assoc.
refine(conj H(conj A(conj Max(conj Bs(conj Ts(conj Old(conj _(conj Ready(conj All(conj Unique _)))))))))).
+intros spec I;destruct(Fresh spec I)as(q&J&Row).
exists q;split;[apply in_or_app;now left|exact Row].
+split.
*intros r I;apply in_app_or in I as[J|J];[exact(Gap r J)|exact(proj2(proj2(Good r(proj1(Sub r J))))) ].
*exact(conj(fun b n O=>Bounds b n(or_introl O))(conj K(conj L(conj T(conj OB OT))))).
- split;[intros r I;apply in_or_app;now left|].
intros r I Width.
destruct(Cover(Yo r)(ex_intro _ r(conj I(conj eq_refl Width))))as(q&J&Eq&_).
assert(Same:q=r).
{ exact(Yba s hp hp q r(YaQ s hp q(proj1(Good q(proj1(Sub q J))))) (YaQ s hp r(proj1(Good r I)))Eq). }
subst q;apply in_or_app;now right.
Qed.
Import QaT Qb9f QlC Qc9i QGa.
Theorem Yilj {F}(initial s z:state 64 F)ret hp bs tx arr old others hp0 outer sources next:let region:=merge_protected bs tx(YdL(Ydx arr)next)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yh7 s hp region bs tx arr old others ->Yhu s tx hp0 outer sources -> (forall v,YgF sources v ->Y5v others v) ->YtT s hp bs tx old others -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) ->Yb7 s tx ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h rows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\ (forall c k,YdL(Ydx arr)next c k ->R c k) /\ Ycf R s z/\Yj w=Yj z/\Yh7 w h R bs tx arr rows peers.
Proof.
intros region M At Top Directory Members Prior Floor Fields Run.
pose proof(Fields(Build_record_table 32 20 24 8) (Yo outer)ltac:(cbn;tauto) (proj2(proj1(proj2 Directory))))as Bound.
destruct(Yhb1 initial s z ret hp region bs tx arr old others hp0 outer sources M At Top Directory Members Prior Floor ltac:(lia)Run)as(Keep&w&h&rows&peers&Frame&Final).
exists w,h,rows,peers,region.
split;[right;left;split;reflexivity|split;[intros c k J;right;now right|]].
exact(conj Keep(conj Frame Final)).
Qed.
Theorem Yilk {F}(initial s z:state 64 F)ret hp bs tx arr old others hp0 outer sources next(prev:state 64 F)h0 previous prior br:let region:=merge_protected bs tx(YdL(Ydx arr)next)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yh7 s hp(fun b n=>region b n \/Yc9 prior b n)bs tx arr old others ->Yhu s tx hp0 outer sources -> (forall v,YgF sources v ->Y5v others v) ->YtT prev h0 bs tx previous prior ->Yl prev bs 32=panSem.Word(Yo br) ->Yl s bs 32=Yl prev bs 32 ->List.In br previous ->YaB prev h0 br -> (forall r,List.In r old ->Yo r=Yo br ->r=br) ->w2n h0<=w2n hp ->memaddrs s=memaddrs prev ->be s=be prev ->Ycf(YV br)prev s -> (forall r,List.In r prior ->YaB prev h0 r/\Ycf(YV r)prev s/\ Yau region r/\Yau(YEz bs arr)r) -> (forall r q,List.In r prior ->List.In q prior ->Yo r<>Yo q ->Yau(YV r)q) -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) ->Yb7 s tx ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h rows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\ (forall c k,YdL(Ydx arr)next c k ->R c k) /\ Ycf R s z/\Yj w=Yj z/\Yh7 w h R bs tx arr rows peers.
Proof.
intros region M At Top Directory Members Prior Slot Field I Ready Unique Grow Dom Byte Keep Carry Pair Floor Fields Run.
assert(Good:forall r,List.In r prior ->YaB s hp r/\Yau region r/\Yau(YEz bs arr)r).
{ intros r J;destruct(Carry r J)as((Base&Key&Stride&Contents) &Same&Rest).
split;[|exact Rest].
refine(conj Base(conj Key(conj Stride _))).
exact(Ygu prev s h0 hp _ _ _(table_lanes r)_ Contents Grow Key eq_refl Dom Byte Same). }
destruct(Yili s hp region bs tx arr old others prior Top(or_introl(or_introl(conj eq_refl eq_refl)))(or_introl(or_intror(conj eq_refl eq_refl)))Good Pair)as(peers&Final&New&Old).
refine(Yilj initial s z ret hp bs tx arr old peers hp0 outer sources next M At Final Directory _ _ Floor Fields Run).
- intros v V;destruct(Members v V)as(q&J&E);exists q;exact(conj(New q J)E).
- refine(Yilh prev s h0 hp bs tx previous prior old peers br Prior Slot Field I Ready Unique Grow Dom Byte Keep _).
intros r J Width _ _;exact(conj(Old r J Width)(proj1(proj2(Carry r J)))).
Qed.
End Qces.
Module Qcet.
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
Import QXk Qces QX0 QJG QaT QZ Qat Qb9f Qwm Qr3 Qyg QcC QcF QlC QGa Qzj Qc9i QQ QG QJ Qtz QdB Qab Qa9 QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yill {F}(initial s z:state 64 F)ret bs tx arr hp0 outer sources next(prev:state 64 F)h0 previous prior oldTx oldOwn:let region:=merge_protected bs tx(YdL(Ydx arr)next)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yh7 prev h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->YtT prev h0 bs tx previous prior ->Yl s bs 32=Yl prev bs 32 ->memaddrs s=memaddrs prev ->be s=be prev -> (forall br,List.In br previous ->Yl prev bs 32=panSem.Word(Yo br) ->Ycf(YV br)prev s) -> (forall q,List.In q prior ->Yaw q=32 ->YaB prev h0 q ->YAF prev bs(Yo q) ->Ycf(YV q)prev s/\Yau(YdL(Ydx arr)next)q) -> (forall targets,(forall q,List.In q targets ->List.In q prior/\Yaw q=32/\ YaB prev h0 q/\YAF prev bs(Yo q)) ->exists hp old others,Yh7 s hp(fun b n=>region b n \/Yc9 targets b n)bs tx arr old others/\ (forall v,YgF sources v ->Y5v others v)) ->Yhu s tx hp0 outer sources -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) ->Yb7 s tx ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h rows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\ (forall c k,YdL(Ydx arr)next c k ->R c k) /\ Ycf R s z/\Yj w=Yj z/\Yh7 w h R bs tx arr rows peers.
Proof.
intros region M At Prev Prefix Limit Registry Field Dom Byte Outer Targets Group Directory Floor Fields Run.
destruct(Yilf prev h0 oldOwn bs oldTx arr previous prior tx Prev Registry)as(xs&Pr&Sub&Avoid&Pair).
destruct(Group xs Sub)as(hp&old&others&Top&Members).
pose proof Prev as(_&_&_&_&_&Rows&_&R&_&_&_&_&_&_&_&OB&_).
destruct(YA2 _ _ _ Rows(Build_record_table 32 20 24 32)ltac:(cbn;tauto))as(br&I& (_&Slot) &_).
change(Yl prev bs 32=panSem.Word(Yo br))in Slot.
pose proof(Outer br I Slot)as Keep.
pose proof Top as(_&_&_&_&_&_&_&Fresh&_&_&_&Bounds&_&_&_&_&OT).
destruct(Bounds tx 72 OT)as(_&_&End).
assert(Grow:w2n h0<=w2n hp)by lia.
refine(Yilk initial s z ret hp bs tx arr old others hp0 outer sources next prev h0 previous xs br M At Top Directory Members Pr Slot Field I(R br I)_ Grow Dom Byte Keep _ Pair Floor Fields Run).
- intros r J Eq.
refine(Yba s hp hp r br(YaQ s hp r(Fresh r J)) (YaQ s hp br _)Eq).
destruct(R br I)as(Base&Key&Stride&Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(Ygu prev s h0 hp _ _ _(table_lanes br)_ Contents Grow Key eq_refl Dom Byte Keep).
- intros q J;destruct(Sub q J)as(InQ&Width&Ready&Target).
destruct(Targets q InQ Width Ready Target)as(Same&High).
destruct(Avoid q J)as(Low&Gap).
refine(conj Ready(conj Same(conj _ Gap))).
intros b n c k[[(-> & ->)|(-> & ->)]|[(-> & ->)|Hi]]Seg.
+exact(Low bs 80 c k OB Seg).
+destruct Ready as(Base&Key&Stride&Contents).
destruct(Yh1 prev h0 _ _ _ _ Contents Base Stride c k Seg)as(_&_&Bound).
right;lia.
+exact(Low _ _ c k Prefix Seg).
+exact(High _ _ c k Hi Seg).
Qed.
End Qcet.
Module Q50.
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
Import QaD Qbm Qas QB8 QZ QT Qb3 Qwm Qbi QBY QB5 Qlq QaR QN Qat Qaz QvS Qr3 QuJ QdB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc9w QXk QX0 QaT QZ Qat Qwm Qr3 QlC QGa Qzj QQ QG QJ Qtz QdB Qab Qa9 QN QT Qcet Qb8x.
  Definition Yilm(h:word 64)previous(oldOwn:word 64->N->Prop)b k:=w2n h<=w2n b \/oldOwn b k \/exists r,List.In r previous/\YV r b k.
Lemma Yiln {F}(prev:state 64 F)h oldOwn bs oldTx arr previous prior q:Yh7 prev h oldOwn bs oldTx arr previous prior ->List.In q prior ->YaB prev h q ->Yau(Yilm h previous oldOwn)q.
Proof.
intros(_&_&_&_&_&_&_&_&Group&ND&_)J Ready b n c k[Late|[Own|(r&I&Seg)]]S.
- destruct Ready as(Base&Key&Stride&Contents).
destruct(Yh1 prev h _ _ _ _ Contents Base Stride c k S)as(_&_&End).
right;lia.
- exact(proj2(proj1 Group q(in_or_app _ _ _(or_intror J)))b n c k Own S).
- exact(proj2 Group q r(in_or_app _ _ _(or_intror J))(in_or_app _ _ _(or_introl I)) (fun Eq=>Yf16 previous prior r q ND I J(eq_sym Eq))b n c k Seg S).
Qed.
Theorem Yilo {F}(initial start s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X next(prev:state 64 F)h0 previous prior oldTx oldOwn:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yh7 prev h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->YtT prev h0 bs tx previous prior ->Yl s bs 32=Yl prev bs 32 ->memaddrs s=memaddrs prev ->be s=be prev -> (forall br,List.In br previous ->Yl prev bs 32=panSem.Word(Yo br) ->Ycf(YV br)prev s) -> (forall q,List.In q prior ->Yaw q=32 ->YaB prev h0 q ->YAF prev bs(Yo q) ->Ycf(YV q)prev s) -> (forall q,List.In q prior ->YaB prev h0 q ->Yau(YdL(Ydx arr)next)q) -> (forall h old,List.Forall2(YaU s bs)(block_rows++[YaL])old -> (forall r,List.In r old ->YaB s h r) ->forall r,List.In r old ->forall b k,YV r b k ->Yilm h0 previous oldOwn b k) ->Yhu s tx hp0 outer sources ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet) ->Yc3 s bs tx buf arr msg owns X ->Yp5 start s bs tx sources ->Yll s bs bo buf(Yc9 sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ye3 s bs arr ->Yb7 s tx ->Yhf s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) ->Y7 s bs tx msg fence first(YdL(Ydx arr)next) -> (forall r,List.In r sources ->Yaw r=32 ->Yau(YdL(Ydx arr)next)r) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h finalRows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\ (forall c k,YdL(Ydx arr)next c k ->R c k) /\ Ycf R s z/\Yj w=Yj z/\Yh7 w h R bs tx arr finalRows peers.
Proof.
intros owns bytes M At Prev Prefix Limit Registry Field Dom Byte Outer Targets High Blocks Directory Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep Run.
refine(Yill initial s z ret bs tx arr hp0 outer sources next prev h0 previous prior oldTx oldOwn M At Prev Prefix Limit Registry Field Dom Byte Outer _ _ Directory Floor Fields Run).
- intros q I W Ready Target;split;[exact(Targets q I W Ready Target)|].
exact(High q I Ready).
- intros targets Pick.
refine(Yhc0 start s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X(YdL(Ydx arr)next)(Yc9 targets)Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep _ _).
+intros b k(q&J&W&Seg).
destruct(Pick q J)as(_&_& (Base&Key&Stride&Contents) &_).
destruct(Yh1 prev h0 _ _ _ _ Contents Base Stride b k Seg)as(A&B&C);lia.
+intros h old O D r I b k c l(q&J&W&Seg)S.
destruct(Pick q J)as(InQ&_&Ready&_).
destruct(Yiln prev h0 oldOwn bs oldTx arr previous prior q Prev InQ Ready c l b k(Blocks h old O D r I c l S)Seg)as[A|B];[now right|now left].
Qed.
End Q50.
Module QQL.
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
Import Qbm QZ QJG Qbi Q0l QN QVy Qat QbpF QaT QcC QlC QcP QcF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yilp {F}(z sys:state 64 F)bs tx h rows:List.Forall2(YaU z bs)(block_rows++[YaL])rows -> (forall r,List.In r rows ->YaB z h r) -> (forall i,i<=72 ->Yl sys bs i=Yl z bs i) -> (forall r,List.In r rows ->Ycf(YV r)z sys) ->account_snapshot z sys bs tx.
Proof.
intros Rows Ready Slot Keep;split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slot;[exact Name|pose proof(Yh12 spec J);lia]|].
destruct(YA2 _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))as(q&I& (_&Field) &_).
rewrite Name in Field;injection Field as Addr.
assert(r=q).
{ symmetry;refine(YIe origin z hp h r q(YaQ origin hp r R) (YaQ z h q(Ready q I))(eq_sym Addr)_).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Keep q I b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(YA2 _ _ _ Rows YaL ltac:(apply in_or_app;right;now left))as(q&I& (_&Field) &_).
change(Yl z bs 72=panSem.Word(Yo q))in Field.
rewrite Slot,Field in Name by lia;injection Name as Addr.
assert(r=q).
{ refine(YIe z sys h hp q r(YaQ z h q(Ready q I))R(eq_sym Addr)_).
intros a C;exact(Keep q I _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exact(Prev h q(YaQ z h q(Ready q I))Field b len Seg Early).
Qed.
Lemma Y6T {F}(z t:state 64 F)bs tx h rows:List.Forall2(YaU z bs)(block_rows++[YaL])rows -> (forall r,List.In r rows ->YaB z h r) ->account_snapshot z t bs tx ->forall hp old,List.Forall2(YaU t bs)(block_rows++[YaL])old -> (forall r,List.In r old ->YaB t hp r) ->forall r,List.In r old ->forall b k,YV r b k ->w2n b<w2n tx ->exists r0,List.In r0 rows/\YV r0 b k.
Proof.
intros Rows Ready(Snap&Mark)hp old Final End r I b k Seg Early.
destruct(YhSA _ _ _ _ Final I)as(spec&J& (_&Slot) &_).
destruct(YA2 _ _ _ Rows spec J)as(q&Q& (_&Name) &_).
apply in_app_or in J as[J|[<-|[]]].
- destruct(Snap spec J z h q(Ready q Q)Name(fun _ _ _ _ _=>eq_refl))as(Same&Keep).
rewrite Slot in Same;injection Same as E.
assert(r=q).
{ refine(YIe z t h hp q r(YaQ z h q(Ready q Q)) (YaQ t hp r(End r I))E _).
intros a C;exact(Keep _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exists q;auto.
- refine(Mark(fun c len=>exists r0,List.In r0 rows/\YV r0 c len)_ hp r(YaQ t hp r(End r I))Slot b k Seg Early).
intros ht u U Bind c len Piece _.
change(Yl z bs 72=panSem.Word(Yo q))in Name.
rewrite Name in Bind;injection Bind as Addr.
assert(q=u)by exact(Yba z h ht q u(YaQ z h q(Ready q Q))U Addr).
subst u;exists q;auto.
Qed.
End QQL.
Module QtP.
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
Import QcD Qbm Qwm Qbi Q50 Qti QQL QcP QN Qat Qa9.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition target_clear(sys:S)bs tx arr q:= (forall c len,YV q c len ->w2n bs+80<=w2n c/\24<=len/\w2n c+len<=w2n tx) /\ Yau(YEz bs arr)q/\ (exists w prev,Yay sys w prev/\Yau(YV prev)q) /\ (forall u,account_snapshot sys u bs tx ->forall hp old,List.Forall2(YaU u bs)(block_rows++[YaL])old -> (forall r,List.In r old ->YaB u hp r) ->forall r,List.In r old ->Yau(YV r)q).
Theorem YNr(z sys:S)h oldOwn bs oldTx arr previous prior tx w prev q:Yh7 z h oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->Yay sys w prev ->(forall b k,YxA bs prev b k ->oldOwn b k) ->w2n h<=w2n tx ->account_snapshot z sys bs tx ->List.In q prior ->YaB z h q ->target_clear sys bs tx arr q.
Proof.
intros Top Prefix Live More End Seed I R.
pose proof Top as(_&_&_&_&_&Rows&_&Ready&_&_&Gap&_).
pose proof(Yiln z h oldOwn bs oldTx arr previous prior q Top I R)as Away.
assert(Span:forall c len,YV q c len ->w2n bs+80<=w2n c/\24<=len/\w2n c+len<=w2n tx).
{ intros c len Seg;destruct R as(Base&_&Stride&Contents).
destruct(Yh1 z h _ _ _ _ Contents Base Stride c len Seg)as(Beg&Size&Fit).
destruct(Away _ _ c len(or_intror(or_introl Prefix))Seg)as[A|B];change(w2n(n2w 88:word 64))with 88 in*;lia. }
split;[exact Span|split;[exact(Gap q(in_or_app _ _ _(or_intror I)))|split]].
- exists w,prev;split;[exact Live|].
intros b k c len Piece Seg.
destruct(N.lt_ge_cases(w2n bs)(w2n b+k))as[High|Low].
+exact(Away b k c len(or_intror(or_introl(More b k(conj Piece High))))Seg).
+left;pose proof(proj1(Span c len Seg));lia.
- intros u Step hp old O D r J b k c len Piece Seg.
apply(Away b k c len);[|exact Seg].
destruct(N.lt_ge_cases(w2n b)(w2n tx))as[Early|Late];[|left;lia].
right;right;exact(Y6T z u bs tx h previous Rows Ready(Ych z sys u bs tx Seed Step)hp old O D r J b k Piece Early).
Qed.
End QtP.
Module QKQ.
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
Import Parameters.
Import QaD QcD Qup Qbbm Qas QN Qat Qae Qtz Qr3 QeR Qve QJ Qab Qu9 QGa Qzj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YBc {F}(item:table_instance)(seed:word 64->N->Prop)(low:N)(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=exists hp0 outer sources hp old fresh warm, (forall p k,seed p k<->YdL(Ydx arr)item p k \/Yc9 sources p k) /\ Yn t hp0/\Yhu t tx hp0 outer sources/\ Yhf t hp0 sources(Yc9 sources) /\ (forall w q,Yay before w q ->Yau(Yc9 sources)q) /\ (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) /\ (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) /\ Yhe t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\ forall row,List.In row sources ->Yaw row=32 ->low<=w2n(Yo row) /\ Yau(YIv(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row.
Theorem YIs {F}(item:table_instance)low(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:YpN low t before bs pl rows n bo arr tx log buf msg fence first ->exists seed,YBc item seed low t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(h&outer&src&hp&old&fresh&warm&Rows).
exists(fun p k=>YdL(Ydx arr)item p k \/Yc9 src p k).
exists h,outer,src,hp,old,fresh,warm;split;[intros;reflexivity|exact Rows].
Qed.
End QKQ.
Module Qceu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QqW Qzj Qbpj Qb7s QqH Qau Qae.
Open Scope N_scope.
  Definition YMy(buf tx packet p:word 64)k:=w2n buf+64<=w2n p/\(w2n p+k<=w2n tx \/w2n packet+96<=w2n p).
Lemma Yilq(bs arr buf tx packet cut:word 64)item:w2n bs<w2n cut+176 ->Ylg bs arr tx packet item -> (forall p k,YdL cut item p k ->w2n buf+64<=w2n p) ->forall p k,YdL cut item p k ->YMy buf tx packet p k.
Proof.
intros Low Bands Floor p k J;split;[exact(Floor p k J)|].
destruct J as(Seg&H);specialize(Bands p k Seg);lia.
Qed.
Lemma Yilr(buf tx msg packet p:word 64)k:w2n tx+72<=w2n msg ->w2n msg+176<=w2n packet ->YMy buf tx packet p k ->YU tx 72 p k/\YU msg 176 p k/\YU buf 64 p k/\YU p k packet 96.
Proof. unfold YMy,YU;intros;lia. Qed.
Lemma Yils {F}(s t:state 64 F)ws bs pl cut item next hp buf tx packet:Yn s hp ->w2n packet+96<=w2n hp ->w2n buf+64<=w2n tx ->w2n tx<=w2n packet -> (forall p k,YdL cut item p k ->YMy buf tx packet p k) ->YhF t ws bs pl cut(Ygb s t(YdL cut item))next ->YhF t ws bs pl cut(YMy buf tx packet)next.
Proof.
intros H Fit Low High Old Data.
refine(Yxv t ws bs pl cut _ _ next Data _).
intros p k _[Prior|(_&_&From&_)];[exact(Old p k Prior)|].
pose proof(From hp H);unfold YMy;lia.
Qed.
Lemma Yilt {F}(s:state 64 F)ws bs pl cut item buf tx packet:w2n tx<=w2n packet ->YhF s ws bs pl cut(YMy buf tx packet)item ->YhF s ws bs pl cut(fun p k=>YU p k packet 96)item.
Proof.
intros T Data;refine(Yxv s ws bs pl cut _ _ item Data _).
intros p k _(_&Gap);unfold YU;lia.
Qed.
End Qceu.
Module Qcev.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qzj Qb5 Qas QeX Qb3 QbpG QB5 Qlq QaR Qau Qat Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
  Definition Y2p {F} cut(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall p k,YdL cut item p k -> (forall b len,YuN s sources b len ->YU b len p k) /\ forall h ix,Yn s h ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s h ix ->forall b len,YV ix b len ->YU b len p k) /\ Y7 s bs tx msg fence first(YdL cut item) /\ Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h ps rs zs=>YlV X s dir packet h ps rs zs/\ forall p k,YdL cut item p k ->YcP ps rs zs p k).
End Qcev.
Module QG3.
Import Qceu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QqW Qzj Qas Qat.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Q0l QcC.
Import Qcev Qbpj.
Import QcF.
  Definition Yilu {F}(mid:state 64 F)ws bs pl cut(tx:word 64)item:=forall original,YhF mid ws bs pl cut(YdL cut original)original ->forall p k,YdL cut item p k ->w2n p<w2n tx ->YdL cut original p k.
Lemma Yilv {F}(s:state 64 F)ws bs pl cut tx item:YhF s ws bs pl cut(YdL cut item)item ->Yilu s ws bs pl cut tx item.
Proof.
intros(_&_& (_&A) &_&_& (h&R) &_)other(_&_& (_&B) &_&_& (g&Q) &_).
rewrite A in B;injection B as Same.
pose proof(Yba s h g item other(YaQ s h item R) (YaQ s g other Q)Same)as Eq.
subst other;intros p k J _;exact J.
Qed.
Definition Y0M {F}(cut:word 64)(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:=88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\ YhF s ws bs pl cut X item/\ ((forall p k,YdL cut item p k ->YMy buf tx packet p k) /\ Yilu mid ws bs pl cut tx item) /\ Y2p cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Lemma Yilw {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(X:word 64->N->Prop)sources ws item:let High:=YdL cut item in 88<=w2n pl ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) -> (forall p k,High p k ->X p k) ->YhF s ws bs pl cut High item -> (forall p k,High p k ->YMy buf tx packet p k) ->Y2p cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->Y0M cut s s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros High Low W Cover Data Clear A.
split;[exact Low|exists ws,item].
exact(conj W(conj(Yxv s ws bs pl cut High X item Data(fun p k H _=>Cover p k H))(conj(conj Clear(Yilv s ws bs pl cut tx item Data))A))).
Qed.
End QG3.
Module Qcew.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import Qhr Qb9 QbY Qag QU QaX Qai Qaf QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Import extra.
Import Qc45 QqW QcD Qn9 QcC.
  Lemma Yilx input ctxt s0 k lower out pl p s ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->lower<=clock out ->Ya out(strlit "pl")pl ->reached Yaq out p s ->Yay s ws item ->w2n pl+64<=w2n ws.
Proof.
intros D start U P At Cut Pl Path(h&_&_&_&_&Key&_).
destruct(output_payload_world input ctxt s0 k lower out pl D U P At Cut Pl)as(w&W&End).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Yaq out p s C eq_refl Path)),W in Key.
injection Key as<-;lia.
Qed.
Lemma Yily {F}(s:state 64 F)ws bs pl0 pl cut X item:w2n pl+64<=w2n ws ->Yay s ws item ->YhF s ws bs pl0 cut X item ->YhF s ws bs pl cut X item.
Proof.
intros Low(h&_&_&_&_&_&_&_&Older&Ready) (_&Place&Slot&Size&Order&Table&Loc&High).
refine(conj Low(conj Place(conj Slot(conj Size(conj Order(conj Table(conj _ High))))))).
intros b len Seg.
destruct(Loc b len Seg)as[(_&Stop)|Upper];[left|now right].
pose proof(proj1(YKA s h item b len(YaQ s h item Ready)Seg)).
split;lia.
Qed.
End Qcew.
Module Qcex.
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
Import SourceSemantics Parameters.
Import QVC Qb8L Qbok Qc4m Qb86 QaD Qbq5 Qb9 Q3o Qc4l Qev Qas QeN QZ QT QU Qaw Qb3 Qan Qaa Qah Qht Qb84 Qb6r QKz Qb8Q QbLX Qbq3 QQ QHT QB0 Qc1 QSq Qac Qai QbO Qb8a Qbpp Qbpz ProtectedGlobal Qaf QJ QaU Qab QQS QcTj QcTi Qbv Q5t QB5 QfO Qlq QY QMF QaJ QN QOH Qat QG Qaz QBD QuJ Qae Qc5f.
Open Scope N_scope.
  Theorem window_miss_carry(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):let Carry:=fun u=>Yjo b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yq7 false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA s msg ->Ye3 s bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaB s h r ->Yl s bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->Ywo s dir buf tx reserve ->Yru s bs -> (forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry s ->evaluate(Yq7 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros Carry owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Old EndPrefix Block Indexed Span InitialSep Above Cs Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yj v=Yj u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrY u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye5b false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yl g tx 16=Word aw)by(change(Yl(Yj g)tx 16=Word aw);now rewrite En).
assert(Rg:YiB g aw addr)by(change(YiB(Yj g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj g))YaF=Some(ValWord nib));now rewrite En).
pose proof(Yfpj input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init) (YmU s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(YmU m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(reached_trans _ _ _ _ _ _ Full A)as AR.
destruct(Yh2S input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia)(YqR s g bs _ En R0)K88 KBo BoArr)as(RowsM&XM).
assert(SgT:=YHb s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Indexed).
assert(BlockG:forall h r,Yn g h ->YaB g h r ->Yl g bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yn(Yj g)hp)in Hp;now rewrite En in Hp|change(YaB(Yj g)hp r)in R;now rewrite En in R|change(Yl(Yj g)bs 72=Word(Yo r))in S;now rewrite En in S]. }
destruct(YiRU reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(scan_window_frame s g dir buf tx reserve En Span)(YJu s g bs En InitialSep)Read ltac:(lia))as(_&OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
destruct(Yh2n s g b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources En Cs)as(Sl&Ex&Ke&Ka).
destruct(Yh2e input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v fence0 len0 sources b0 D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(conj Sl(conj Ex Ke))Ga Sg Rg ltac:(intros p k1 Seg;specialize(Above p k1 Seg);lia)Read ltac:(lia))as(Sm&Em&Km).
assert(Cm:Carry m)by exact(conj Sm(conj Em(conj Km(Yh2j _ _ _ _ Origin Ka)))).
destruct(Yh2n m a b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources After Cm)as(SlA&Ea&Ka0&Ka1).
destruct(allocation_carry start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret fence0 len0 sources b0 M(Yaa _ _ _ D)AR B Low Hi Align Key SlA Sa(YqR m a bs _ After RowsM)Ea Ka0 Ka1 Above Alloc)as(Sz&_&Ez&Kz&Iz).
exact(Yh2n z t b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit(conj Sz(conj Ez(conj Kz Iz)))).
Qed.
Theorem window_index_carry(reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix fence0 len0 sources(b0:state 64 HostMemory.HostMemory):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u Y=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y u dir packet) /\ Ywo u dir buf tx reserve/\Yru u bs/\load_table(memory u)tx 40=load_table(memory en)tx 40/\YrP en u in let Carry:=fun u=>Yjo b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x(Yh guestFn_idx_start_account)en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBC en bs X ->Reg en X ->aligned 3 buf ->YbA en msg ->Ye3 en bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf -> (forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry en ->evaluate((Yh guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros owns Reg Carry D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable R0 K88 KBo BoArr ArrBuf Above Cen Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X/\(Yj7 en bs tx msg owns X ->Yj7 a bs tx msg owns X) /\YBC a bs X/\YbA a msg).
assert(RegFrame:forall u v Y,Yj v=Yj u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YHb u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(scan_window_frame u v dir buf tx reserve E Span)(conj(YJu u v bs E S)(conj(eq_trans(f_equal(fun z=>load_table(memory z)tx 40)E)W)(YFU en u v OrU(YCR u v E))))). }
assert(Fr:forall a b,Yj b=Yj a ->Pre a ->Pre b).
{ intros a b E(T&Cx&Mk&A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YUu a b bs tx msg owns X E(Cx Ce))(conj(Yeyy a b bs X E Mk)(YmU a b msg E A)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
assert(Move:forall a b,Yj b=Yj a ->Carry a ->Carry b).
{ intros a b E;exact(Yh2n a b b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources E). }
set(Full:=fun u=>Pre u/\Ye3 u bs arr/\Carry u).
assert(Transfer:forall a b,Yj b=Yj a ->Full a ->Full b).
{ intros a b E(T&R&C);exact(conj(Fr a b E T)(conj(YqR a b bs _ E R)(Move a b E C))). }
apply(Move(Yj t)t(eq_sym(Id t))).
refine(YhTG false en buf Full Carry _ Me _ _ t ret KB(Transfer en _(Id en)(conj(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))) (conj R0 Cen)))Run).
- intros a(_&_&Ca);exact Ca.
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(YKo a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
split;[exact Loc|apply(Transfer b _(Id b))].
destruct(Transfer(Yj a)a(eq_sym(Id a))Ta)as(((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa) &RowsA&CarryA).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Own:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals b=globals a).
{ apply fmap_ext;intro g;refine(ProtectedGlobal.globals_check_sound g _(Yuj g 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(YhUJ a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first buf 64 fence0 len0 sources b0 Ma CarryA(or_introl(conj eq_refl eq_refl))Low Hi Own G Dom Byte Words RowsA Above)as(CarryB&RowsB).
split;[|exact(conj RowsB CarryB)].
destruct(YiRP reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhTH a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:Yru b bs).
{ apply(Yezw a b bs Origin);[|exact(Y67 b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 Rq S0 W CW;exact(Adv W CW h r P0 Rq S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFU en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YezN a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(Yh0F start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib))by(rewrite(YiY input ctxt s0 k out a _ D Root OA),<-(YiY input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached(Yh guestFn_idx_start_account)en(Yq7 false)a)in Reach;pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Move b _(Id b));destruct(Transfer(Yj a)a(eq_sym(Id a))Ta)as(((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa) &RowsA&CarryA).
exact(window_miss_carry reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix fence0 len0 sources b0 D Root OA Na L F I U P(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Arg Slot Row Key Low Hi Align Sa RowsA K88 KBo BoArr ArrBuf Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))Ra SpanA SepA Above CarryA Ev ltac:(lia)).
Qed.
End Qcex.
Module Qcey.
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
Import Qc4a QaD Qb9 Qev Qas QeN QTW QZ QT Qag QU Qb3 Qan Qah Qht QzC Qb6r QQ Qba Qc1 QSq Qai Qaf QJ QaU Qab QGf Qlq Qfc QY QN Q7I Qat QG Qaz QvS QaT Qcv QbU QbE Qa0 QOQ QBZ QKV QcL.
Open Scope N_scope.
Local Abbreviation scan_loop:=(While outer_guard YbX).
  Theorem Yilz(reserve:word 64->N->Prop)input ctxt s0 k out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD b u tx/\forall a,wanted a ->memory u a=memory b a in let Inv2:=fun u=>Inv u/\Carry u in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->reached Ybb b scan_loop first_head ->Yj first_head=Yj b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z -> (forall u v,Yj v=Yj u ->Carry u ->Carry v) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yj caller) ->InvX x(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yj caller) ->InvX x(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) ->Carry b ->evaluate(scan_loop,first_head)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 InvX D start Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys Build)as OutB.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root OutB))as Cb.
destruct Init as(X0&Inc0&Strong&Mark0);pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Strong))as Init.
destruct(proj1 Init)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Row&_).
destruct(Ybv b tx tx_rows fs(Build_record_table 16 20 24 32)Row(or_intror(or_introl eq_refl)))as(pre&item&post&_& (Cell&_)).
assert(Frame:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&Tu&Mk) &Su) &Dsc&W).
split;[split;[exists X;split;[exact Inc|];split;[|exact(Yvh u v bs tx buf arr msg owns X E Mk)];exact(YIY reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Tu)|exact(YmU u v msg E Su)]|].
exact(YtY b u v tx wanted(conj Dsc W)(YDd u v tx wanted E)). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
assert(Frame2:forall u v,Yj v=Yj u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Start:Inv(Yj first_head)).
{ apply(Frame b _(eq_trans(Id first_head)Entry));exact(conj(conj(ex_intro _ X0(conj Inc0(conj Strong Mark0)))Stable)(YDd b b tx wanted eq_refl)). }
assert(Start2:Inv2(Yj first_head))by(exact(conj Start(CF b _(eq_trans(Id first_head)Entry)Cb0))).
assert(Step:YHg scan_loop first_head Inv2 YbX).
{ intros x u r It Ev Normal[Prior CPrior].
pose proof(CF _ x(eq_sym(Id x))CPrior)as CPx.
pose proof(YiM YbX account_scan_normal_fallthrough x u r Ev)as Ordinary.
assert(Er:r=None)by(destruct r as[[]|];cbn in Ordinary,Normal;tauto);subst r.
destruct(Frame _ x(eq_sym(Id x))Prior)as((Tx&Sx) &Dsc&W).
pose proof(reached_trans _ _ _ _ _ _ Visit It)as At.
pose proof(YeBY b x tx(Yo item)Cb Ts Cell At)as Saved.
assert(Capture:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ intros aw Arg;unfold Ya in Saved,Arg;rewrite Saved in Arg;injection Arg as<-;exact(eq_trans(proj1 Dsc)(proj2 Cell)). }
assert(Kx:FLOOKUP(globals x)Ybm=Some(ValWord buf)).
{ rewrite(proj2(Yaf _ _(proj1 builder_key_checks)_ _ _ _ Cb account_scan_key_scope At));exact KB. }
assert(Nx:FLOOKUP(globals x)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out x _ D Root(reached_trans _ _ _ _ _ _ OutB At)),<-(YiY input ctxt s0 k out b _ D Root OutB);exact Nib. }
pose proof(YaP _ _ _ _ It)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(YiRZ reserve input ctxt s0 k out en b x u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry D Base Root Sys Build At KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Tx Kx Nx L F I Before Hi Align Sx Words U P ltac:(lia)CF(LV x At Capture Tx Kx Nx) (LI x At Capture Tx Kx Nx) (LC x At Capture Tx Kx Nx)CPx Ev)as((End&Du&Wu) &Cu).
apply(Frame2 u _(Id u));exact(conj(conj End(YtY b x u tx wanted(conj Dsc W)(conj Du Wu)))Cu). }
apply(Frame2 _ z(eq_sym(Id z))).
exact(Ybl8 scan_loop first_head Inv2 outer_guard YbX Step first_head z None(reached_root _ _)Run Logic.I Start2).
Qed.
Theorem Yim0(reserve:word 64->N->Prop)input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final -> (forall u v,Yj v=Yj u ->Carry u ->Carry v) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yj caller) ->InvX x(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) -> (forall x,reached Ybb b YbX x ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yj caller) ->InvX x(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) ->Carry b ->evaluate(Ybb,b)=(None,final) ->exists mid,reached Ybb b Ybf mid/\(Inv mid/\Carry mid) /\ (Ypx mid ->Yj final=Yj mid) /\exists last ret,evaluate(Ybf,mid)=(Some(panSem.Return ret),last) /\Yj final=Yj last/\clock final=clock last.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as C.
destruct(YeAw b final C Run)as(first_head&mid&Visit&Entry&Loop&Tail&Empty&Last).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Loop in Time;cbn[snd]in Time.
exists mid;split;[exact Tail|split;[|exact(conj Empty Last)]].
exact(Yilz reserve input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry D Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P ltac:(lia)CF LV LI LC Cb0 Loop).
Qed.
End Qcey.
Module Qcez.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import QVC Qaza QaD Qio Qb9 Qbm Qb5 Qfi Qev Qas QeN Qr5 QZ QT Qag Qb7l Qb7s QU Qb3 Qan Qah Qht Qav8 QQ Qba QnJ QB0 Qc1 Qac Qai Qek QJ QcF QQS QcTg QGf QcTk Qbv QB5 QfO Qlq QY QaJ QayF QN QOH Q7I Qau Qat QG Qaz QvS QBD QaT Qcv QbU Qae QbE Qa0 QcC Qazc QOQ.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qag.entry_ok(Yag true)YeCq)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
    Theorem Yim1 {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->forall(stop:word 64)len0(sources:word 64->N->Prop)b0,w2n msg+176<=w2n fence+len0 ->Yjo b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources ->YbF u msg ->YbF z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Low Rx Capture Retained BsBuf BufTx stop len0 sources b0 Fit((Runtime&Cat) &_).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first _ Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&_&_&_&_&_&_&_&_&_&Regions& (_&Slab) &_).
pose proof Runtime as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tl&_&Gr&ND&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(YeZU u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(YeZL start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(top&more&rs&zs&Grow&_&End&Keep).
apply(Ysb u z msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep fence len0 a);[exact Slab|unfold YD in*;lia].
Qed.
Theorem Yim2(reserve:word 64->N->Prop)input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yc3 u bs tx buf arr msg owns X ->YoQ reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YbF u msg ->YbF fin msg.
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong&Span&Apart&ReadFloor&CovIx).
destruct Rf as(StrongF&SpanF&SepF&FloorF&_).
destruct Wu as(Cover&Xb&Xp&Cov&LC).
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(Yo3 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(proj1 Tu)as(hu&os&fs&ws&H&A&L&BsTx&TxF&FM&MF&FH&Block&Ts&Bl&Tl&_&Gr&ND&_).
rewrite Block in B;injection B as<-.
destruct(YiRM reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Ygb u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yeya u fin hp top X H T))as(_&Origin&_&_).
set(key:=YE bs)in*.
destruct Ord as(KeyLo&KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv u tx _ fs spec Tl Member)as(xs&q&ys&Eq&Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->Ybl u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,YV q p size ->YU key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold YU in*;lia. }
destruct Rq as(Slot&_).
pose proof(w2n_lt fence).
destruct(YeyT u fin hu tx key q rv Mu H A L Sk ltac:(lia)ltac:(lia)Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top&Pt&_&Grow&_) &_&Keep).
apply(Ysb u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep msg 176 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold YU in*;lia.
Qed.
Theorem Yim3(reserve:word 64->N->Prop)input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x(Yh guestFn_idx_start_account)u ->FLOOKUP(globals u)Ybm=Some(ValWord buf) ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBC u bs X ->YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->aligned 3 buf ->YbA u msg ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->YoQ reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->YbF u msg ->YbF fin msg.
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
assert(Initial:Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X u dir packet) /\ Ywo u dir buf tx reserve/\Yru u bs/\load_table(memory u)tx 40=load_table(memory u)tx 40/\YrP u u)by exact(conj Input(conj Span(conj Apart(conj eq_refl(YCR u u eq_refl))))).
pose proof(proj1 Input)as(hu&os&fs&ws&H&A&Lim&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&ND&_).
set(K:=fun(b:word 64)(len:N)=>b=msg/\len=176).
assert(KBd:forall h b len,Yn u h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b).
{ intros h b len Hh(-> & ->);assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in*;change(w2n YG)with 2701132496 in*. lia. }
assert(KBf:forall b len,K b len ->YU b len buf 64)by(intros b len(-> & ->);right;lia).
assert(K72:forall h r,Yn u h ->Ybl u h r ->Yl u bs 72=Word(Yo r) ->Yau K r).
{ intros h r Hh R Gr72.
destruct(YFv _ _ _ 6%nat YaL Bl eq_refl)as(q&J& ((_&Slot) &_)).
change(Yl u bs 72=Word(Yo q))in Slot.
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;eapply List.nth_error_In;exact J).
assert(r=q)by(apply(Yba u h hu r q R(proj1(proj1 Gr q Iq)));congruence);subst r.
intros b len c w(-> & ->)Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold YU in*;lia. }
assert(KAI:forall h r,Yn u h ->YaB u h r ->FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo r)) ->Yau(YuR K buf)r).
{ intros h r Hh R N b len c w[(-> & ->)|(-> & ->)]Sc.
- pose proof(proj1(Stable h r Hh N R c w Sc));unfold YU in*;lia.
- destruct(proj2 Input)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&ApartAI&BufAI&_).
assert(r=ai).
{ apply(Yba u h hc r ai(YaQ u h r R)(YaQ u hc ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;exact(BufAI buf 64 c w(conj eq_refl eq_refl)Sc). }
pose proof(YiRb reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
apply(Ysb u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;exact(Kept msg 176 a(conj eq_refl eq_refl)C).
Qed.
End Qcez.
Module Qcf0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import SourceSemantics Parameters.
Import Qaza QaD Qb9 Qb5 Qev Qas QeN Qc5Q Qr5 QZ QT Qag Qc5L Qc5N QU Qb6i Qb3 QcM Qan Qaa Qah Qht Qb6r Qav8 Qc4Y QQ Qba QB0 Qc1 Qac Qai Qek QbO Qaf QJ Qab QGf Q5t QfO Qlq QhJ QY Q0l QaJ QaR QN Q7I Qb6o Qau Qat QG Qaz QvS QuJ Qcv QbU Qae QcC Qazc QOQ Qc5O QVd Qc5a.
Open Scope N_scope.
  Theorem Yim4(reserve:word 64->N->Prop)input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->w2n buf+64<=w2n tx ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n(YE bs)+52<=w2n bo ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yj caller) ->Inv(Yj fin) ->Ye3(Yj caller)bs arr ->Ye3((Yj fin))bs arr/\(forall y:word 64,YD(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory(Yj fin)y=memory(Yj caller)y) /\forall off,16<=off/\off+8<=72 ->memory(Yj fin)(bo+n2w off)%w=memory(Yj caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan BufTx Ord Low BoArr ArrBuf KBo52 caller ls fin rv u At Ev Pre _ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
destruct Pre as(((X&Inc&T&Mk) &Sc) &_&_).
destruct(YIY reserve(Yj caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(Yo3 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
pose proof(YqR(Yj caller)u bs _ eq_refl Rc)as Ru.
destruct(YhTs u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ru Ev)as(_&Rf).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
split;[exact(YqR fin(Yj fin)bs _(Id fin)Rf)|split].
2:{ pose proof(proj1 Ord)as Ob.
intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(Yj caller)(bo+n2w off)%w).
rewrite(YhTu u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ltac:(unfold Qb6i.YewI;lia)(bo+n2w off)%w ltac:(lia)ltac:(lia)ltac:(lia));reflexivity. }
intros y G Ly Ky.
assert(Y88:88<=w2n y)by(unfold YD in G;destruct Ord as(Ob&_);lia).
assert(YBuf:w2n y+24<=w2n buf)by(unfold YD in G;lia).
change(memory fin y=memory(Yj caller)y).
rewrite(YhTu u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ltac:(unfold Qb6i.YewI;lia)y Y88 YBuf Ky).
reflexivity.
Qed.
Theorem Yim5(reserve:word 64->N->Prop)(start en b x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->reached YaY en Ybb b ->reached Ybb b YbX x ->sourceBase<=w2n msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->88<=w2n(YE bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(YE bs)<=w2n bo ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Ye3 u bs arr ->Ye3(z)bs arr/\(forall y:word 64,YD(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory z y=memory u y) /\forall off,16<=off/\off+8<=72 ->memory z(bo+n2w off)%w=memory u(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X&Inc&Rg&Mk) &Su) &Ret&_)_ Ru.
destruct Rg as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
destruct(YhTw start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build(reached_trans _ _ _ _ _ _ Scan At)Run Low Tu Key Ru)as(_&Rz).
destruct(YZg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tu)as(Group&Cat).
destruct(YexF start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Group Cat Rx Capture Ret)as(Keep&_).
split;[exact Rz|split].
- intros y G Ly Ky;unfold YD in G;exact(Keep y ltac:(lia)ltac:(lia)).
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
exact(Keep(bo+n2w off)%w ltac:(lia)ltac:(lia)).
Qed.
Theorem Yim6(reserve:word 64->N->Prop)input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->registered_scan_tables x bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->aligned 3 buf ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n bo+88<=w2n arr ->lo<=w2n bo ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yj caller) ->Inv(Yj fin) ->Ye3(Yj caller)bs arr ->Ye3((Yj fin))bs arr/\(forall y:word 64,YD(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory(Yj fin)y=memory(Yj caller)y) /\forall off,16<=off/\off+8<=72 ->memory(Yj fin)(bo+n2w off)%w=memory(Yj caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan KB Nib L F I Before Hi U P Capture Init Align K88 KBo BoArr ArrBuf BoArr88 LoBo caller ls fin rv u At Ev Time((_&Sc) &_)_ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YhSz start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybm=Some(ValWord buf))by(change(FLOOKUP(globals(Yj u))Ybm=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj u))YaF=Some(ValWord nib));now rewrite Fr).
pose proof(YqR(Yj caller)u bs _ eq_refl Rc)as Ru.
destruct(YhTz input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrY x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YmU(Yj caller)u msg eq_refl Sc)Ru K88 KBo BoArr ArrBuf Ev Time)as((_&Obs) &Rf&Xf).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
split;[exact(YqR fin(Yj fin)bs _(Id fin)Rf)|split].
- intros y G Ly Ky;change(memory fin y=memory(Yj caller)y);rewrite(Xf y G Ly);reflexivity.
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(Yj caller)(bo+n2w off)%w).
rewrite(proj2 Obs(bo+n2w off)%w);[reflexivity|].
split;[unfold lo in*;lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists bo,72;split;[left;left;left;unfold YbE,journal_output_regions,YLt;right;right;right;left;left;right;left;split;reflexivity|unfold YD;lia].
Qed.
Theorem Yim7(reserve:word 64->N->Prop)(start en b x b0:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->reached YaY en Ybb b ->reached Ybb b YbX x ->sourceBase<=w2n msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->88<=w2n(YE bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(YE bs)<=w2n bo ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z -> (forall b1 len,sources b1 len ->w2n fence0<=w2n b1/\w2n b1+len<=w2n fence0+len0) ->Yjo b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->Yjo b0 z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X&Inc&Rg&Mk) &Su) &Ret&_) (((Y&_&Rz&_) &_) &_)Inside(SlabU&Ex&Kb&Kai).
destruct Rg as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
set(ext:=fun p k=>owns p k \/sources p k).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct(YhUC start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first ext f vs cmd ls rt rv fence0 len0 M Base Root Target Look Build Here Run Low(conj Ex(proj2 SlabU))Key)as(Next&CatZ).
refine(conj(conj(proj1(proj1 Rz))CatZ) (conj Next(conj _ _))).
- exact(YhUD start en b u z b0 bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv fence0 len0 sources M Base Root Target Look Build Here Run Low SlabU Key Inside Kb).
- destruct SlabU as(Rt&Cat).
pose proof Rt as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H2&Dir&B&T&Group&StrongU&Sep&Name&Width&Start&Ready&Away&Scratch&Safe&Floor&CatBound&Regions& ((Packet&Heat) &Slab0) &IX).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeZL start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (YeZU u tx h old fresh _ parts records zones T Group Sep Key))as(top&more&rs&zs&Grow&Step&End&Keep).
assert(Closed:keeps_key(Yag false)YeCq cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
intros hz q Hz ReadyQ Nq.
pose proof(eq_trans(Yao _ _ vector_index_closed(cmd,u)Code Closed _ _ Run)Name)as Nz.
rewrite Nz in Nq;injection Nq as AddrEq.
assert(E:q=index).
{ refine(YIe u z h hz index q(YaQ u h index Ready) (YaQ z hz q ReadyQ)ltac:(congruence)_).
intros a W;exact(Keep(Yo index)88 a(Safe _ _(or_introl(conj eq_refl eq_refl)))W). }
subst q;exact(Kai h index H Ready Name).
Qed.
End Qcf0.
Module Qcf1.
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
Import Qaza QaD Qb9 Qc5j Qc5n Qev Qas QeN Qr5 QT Qc5h Qb3 Qan QH9 Qah Qgo Qht QzC Qb6r Qc4Y QQ Qba QnJ QB0 Qc1 Qac Qai QJ Qab Qcex Qcey QGf Qcez QcP Qcf0 Qlq QY QaR Q7I Qau QG Qaz QvS QBD Qyq QuN QuJ Qcv QbU Qbog Qc5i QKV.
Open Scope N_scope.
      Theorem window_handoff_interval(reserve:word 64->N->Prop)input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (slab:word 64)(len0:N)(sources:word 64->N->Prop):let WarmAt:=fun u:state 64 HostMemory.HostMemory=>slab=fence ->w2n msg+176<=w2n fence+len0 ->YbF u msg in let Carry:=fun u=>Yjo b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor -> (forall p k,sources p k ->w2n slab<=w2n p/\ w2n p+k<=w2n slab+len0) -> (forall p k,sources p k ->w2n buf+64<=w2n p) ->WarmAt b ->Carry b ->evaluate(Ybb,b)=(None,final) ->exists mid,reached Ybb b Ybf mid/\(Inv mid/\(YcB b bs ->YcB mid bs) /\WarmAt mid/\Carry mid/\YjN b mid tx/\account_snapshot b mid bs tx/\YnK b bs bo arr tx buf lo mid/\(forall a,YD tx 72 a ->memory mid a=memory b a)) /\ (Ypx mid ->Yj final=Yj mid) /\exists last ret,evaluate(Ybf,mid)=(Some(panSem.Return ret),last) /\Yj final=Yj last/\clock final=clock last.
Proof.
intros WarmAt Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above Warm Seed Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
assert(BsLow:88<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;lia).
destruct Ord as(OrdA&OrdB);pose proof(conj OrdA OrdB:Yaj bs tx)as Ord.
assert(K88:88<=w2n(YE bs))by lia.
assert(LoBo:lo<=w2n bo)by lia.
assert(BoArr128:w2n bo<=w2n arr+128)by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
assert(KeyBo:w2n(YE bs)<=w2n bo)by lia.
assert(Move:forall u v,Yj v=Yj u ->Carry u ->Carry v).
{ intros u v E;exact(Yh2n u v b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources E). }
assert(KeyAbove:forall p k,sources p k ->w2n(YE bs)+52<=w2n p).
{ intros p l S;specialize(Above p l S);lia. }
refine(Yim0 reserve input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed(fun u=>(YcB b bs ->YcB u bs) /\WarmAt u/\Carry u/\YjN b u tx/\account_snapshot b u bs tx/\YnK b bs bo arr tx buf lo u/\(forall a,YD tx 72 a ->memory u a=memory b a))D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut _ _ _ _(conj(fun I=>I)(conj Warm(conj Seed(conj(YQ7 b tx)(conj(Yjc b bs tx)(conj(conj Cb(conj Rb(conj(fun _ _ _ _=>eq_refl)(fun _ _=>eq_refl))))(fun _ _=>eq_refl)))))))Run).
- intros u v E(Link&Mu0&Src&Snap&Emp& (C1&C2&C3&C4) &C5);split;[intro R;exact(Yov u v bs E(Link R))|];split;[intros Eq Fit;change(YbF(Yj v)msg);rewrite E;exact(Mu0 Eq Fit)|];split;[exact(Move u v E Src)|];split;[exact(YER b u v tx E Snap)|];split;[exact(Yej b u v bs tx E Emp)|];split;[split;[exact(YKS u v bs tx buf arr E C1)|split;[exact(YqR u v bs _ E C2)|split]]|].
+intros y G Ly Ky;rewrite<-(C3 y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(C4 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
+intros a Ca;rewrite<-(C5 a Ca);exact(f_equal(fun z=>memory z a)E).
- intros x Xr Cap Tx Kx Nx u z f vs cmd ls rt rv Tg Lk At Ex Iu Iz(Link&Mu0&Src&Snap&Emp& (Cu&C2&C3&C4) &C5).
pose proof Iu as IuK;pose proof Iz as IzK.
destruct Iu as(((X&_&Ru&_) &_) &Ret&_);destruct Iz as(((Y&_&Rz&_) &_) &_).
destruct Tx as(X0&_&R0&_).
pose proof(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(YdV x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
split.
{ intro Rb0.
refine(YhUO start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build(reached_trans _ _ _ _ _ _ Xr At)Ex Msg(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))_(Link Rb0)).
intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr)))Tg At K Cap Rx)as(h&r&Ptr&Row&Field&W&Read).
destruct(YeZH x u bs tx msg fence first owns(proj1(proj1 Ru))Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto.
}
split;[intros Eq Fit;specialize(Mu0 Eq Fit);subst slab;exact(Yim1 start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet f vs cmd ls rt rv M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Rx Cap Ret Before Hi stop len0 sources b Fit Src Mu0)|].
pose proof(YiRd reserve start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi Cu)as((Outer&Em) &P1&T1).
destruct(Yim5 reserve start en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK C2)as(Rz2&Wz&Bz).
split;[exact(Yim7 reserve start en b x b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed slab len0 sources M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK Inside Src)|].
split;[exact(YIT b u z _ _ tx Snap Ex Outer)|].
split;[exact(Ych b u z bs tx Emp Em)|].
split;[split;[exact P1|split;[exact Rz2|split;[intros y G Ly Ky;rewrite(Wz y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bz off FitOff);exact(C4 off FitOff)]]]|intros a Ca;rewrite(T1 a Ca);exact(C5 a Ca)].
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ct Ip If(Link&Mu0&Src&Snap&Emp& (Cp&C2&C3&C4) &C5).
pose proof Ip as IpK;pose proof If as IfK;pose proof Tx as TxK.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YhSz start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybm=Some(ValWord buf))by(change(FLOOKUP(globals(Yj u))Ybm=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj u))YaF=Some(ValWord nib));now rewrite Fr).
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YIY reserve(Yj caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
destruct(Yvh(Yj caller)u bs tx buf arr msg owns X eq_refl Mk)as(_&Xb&Xp&IndexCov&_).
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YIY reserve(Yj fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
destruct Tx as(X0&_&R0&_).
pose proof(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(YdV x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
pose proof(YKS(Yj caller)u bs tx buf arr eq_refl Cp)as Cu.
split.
{ intro Rb0.
apply(Yov fin _ bs(Id fin)).
exact(YhUX input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))Align(YmU(Yj caller)u msg eq_refl Sc) (Yov(Yj caller)u bs eq_refl(Link Rb0))Ev Ct).
}
destruct TxK as(X1&_&R1&_).
destruct(Yim6 reserve input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed D Root ToScan Kx Nx L F I Before Hi U P Cap(YdV x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R1))Align K88 KBo24 BoArr128 ArrBuf BoArr88 LoBo caller ls fin rv At Ev Ct IpK IfK C2)as(Rf2&Wf&Bf).
split;[intros Eq Fit;specialize(Mu0 Eq Fit);change(YbF fin msg);exact(Yim3 reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov Ru Align(YmU(Yj caller)u msg eq_refl Sc)Ev Ct Rf Mu0)|].
split.
{ apply(Move fin _(Id fin)).
destruct Ru as(RegU&SpanU&SepU&_).
exact(window_index_carry reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)slab len0 sources b D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov(conj RegU(conj SpanU(conj SepU(conj eq_refl(YCR u u eq_refl)))))Align(YmU(Yj caller)u msg eq_refl Sc)(YqR(Yj caller)u bs _ eq_refl C2)K88 KBo24 BoArr128 ArrBuf Above(Move(Yj caller)u eq_refl Src)Ev Ct). }
enough(PT:(YPh u fin tx/\account_snapshot u fin bs tx) /\Yjp(Yj fin)bs tx buf arr/\(forall a,YD tx 72 a ->memory fin a=memory(Yj caller)a)).
{ destruct PT as((Outer&Em) &PT1&PT2);split.
{ apply(YER b fin _ tx(Id fin)).
exact(YIT b u fin _ _ tx(YER b(Yj caller)u tx eq_refl Snap)Ev Outer). }
split;[exact(Yej b fin _ bs tx(Id fin)(Ych b u fin bs tx(Yej b(Yj caller)u bs tx eq_refl Emp)Em))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
refine((fun Q=>conj(proj1 Q)(conj(YKS fin(Yj fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q)))) (YiRf reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov Ru Align(YmU(Yj caller)u msg eq_refl Sc)Ev Ct Rf Cu)).
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ip If(Link&Mu0&Src&Snap&Emp& (Cp&C2&C3&C4) &C5).
pose proof Ip as IpK;pose proof If as IfK.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr))as ToScanC.
destruct(Yim4 reserve input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed D Root ToScanC Hi Ord Low BoArr88 ArrBuf BO caller ls fin rv At Ev IpK IfK C2)as(Rf2&Wf&Bf).
split.
{ intro Rb0.
pose proof(reached_trans _ _ _ _ _ _ ToScanC At)as To.
destruct Ip as(((X&_&T&_) &_) &_).
pose proof(YIY reserve(Yj caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))as Tu.
destruct(Yo3 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
apply(Yov fin _ bs(Id fin)).
exact(YhUQ u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(Yov(Yj caller)u bs eq_refl(Link Rb0))Ev).
}
split.
{ intros Eq Fit;specialize(Mu0 Eq Fit);change(YbF fin msg).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build(reached_trans _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YIY reserve(Yj caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yvh(Yj caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YIY reserve(Yj fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
exact(Yim2 reserve input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Mu0). }
split.
{ pose proof(reached_trans _ _ _ _ _ _ ToScanC At)as To.
destruct(Yo3 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(Move(Yj caller)u eq_refl Src)as Su.
pose proof(proj1(proj1 Su))as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
exact(Move fin _(Id fin)(proj1(YhUM u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv slab len0 sources b KeyAbove Mu Sk Ord Low Su(YqR(Yj caller)u bs _ eq_refl C2)Ev))). }
enough(PT:(YPh u fin tx/\account_snapshot u fin bs tx) /\Yjp(Yj fin)bs tx buf arr/\(forall a,YD tx 72 a ->memory fin a=memory(Yj caller)a)).
{ destruct PT as((Outer&Em) &PT1&PT2);split.
{ apply(YER b fin _ tx(Id fin)).
exact(YIT b u fin _ _ tx(YER b(Yj caller)u tx eq_refl Snap)Ev Outer). }
split;[exact(Yej b fin _ bs tx(Id fin)(Ych b u fin bs tx(Yej b(Yj caller)u bs tx eq_refl Emp)Em))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build(reached_trans _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YIY reserve(Yj caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yvh(Yj caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YIY reserve(Yj fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
pose proof(YKS(Yj caller)u bs tx buf arr eq_refl Cp)as Cu.
refine((fun Q=>conj(proj1 Q)(conj(YKS fin(Yj fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q)))) (YiRe reserve input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Cu)).
Qed.
Theorem window_handoff_sources(reserve:word 64->N->Prop)input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (len0:N)(sources:word 64->N->Prop):let Carry:=fun u=>Yjo b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor -> (forall p k,sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->YbF b msg ->w2n msg+176<=w2n fence+len0 ->Carry b ->evaluate(Ybb,b)=(None,final) ->exists mid,reached Ybb b Ybf mid/\(Inv mid/\(YcB b bs ->YcB mid bs) /\YbF mid msg/\Carry mid/\YjN b mid tx/\account_snapshot b mid bs tx/\YnK b bs bo arr tx buf lo mid/\(forall a,YD tx 72 a ->memory mid a=memory b a)) /\ (Ypx mid ->Yj final=Yj mid) /\exists last ret,evaluate(Ybf,mid)=(Some(panSem.Return ret),last) /\Yj final=Yj last/\clock final=clock last.
Proof.
intros Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Warm Fit Seed Run.
assert(Above:forall p k,sources p k ->w2n buf+64<=w2n p).
{ pose proof(proj1(proj1 Seed))as(h&os&fs&ws&_&_&_&_&HT&_).
intros p l S;destruct(Inside p l S);lia. }
destruct(window_handoff_interval reserve input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed fence len0 sources D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above(fun _ _=>Warm)Seed Run)as(mid&Site& (At&Link&Order&Rest) &End).
exists mid;exact(conj Site(conj(conj At(conj Link(conj(Order eq_refl Fit)Rest)))End)).
Qed.
End Qcf1.
Module Qcf2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qzj Qas QeX Qb3 QB5 Qlq QaR Qau Qat.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Qr3 QB0.
Import Qcev QQS.
Lemma Yim8 {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop cut:word 64)X sources item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let High:=YdL cut item in(forall p k,High p k ->Yjo b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k)) ->Ywo s dir buf tx High -> (forall p k,High p k ->forall q l,Yc9 sources q l ->YU q l p k) ->Y7 s bs tx msg fence first High ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h ps rs zs=>YlV X s dir packet h ps rs zs/\ forall p l,High p l ->YcP ps rs zs p l) ->Y2p cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns High Carry Window Peer Tables Group.
split;[|exact(conj Tables Group)].
intros p k H;split.
- intros q l[I|(h&ix&Pt&Name&R&S)].
+exact(Peer p k H q l I).
+destruct(Window h ix Pt Name R q l S)as(_&_&_&Clear);exact(Clear p k H).
- intros h ix Pt Name R q l S.
destruct(Carry p k H)as(_&_&_&Kai).
destruct(Kai h ix Pt R Name p k q l(or_introl(conj eq_refl eq_refl))S);[now right|now left].
Qed.
End Qcf2.
Module Qcf3.
Import Qaz.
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
Import panLang.
Import extra.
Import Qb9 QT Qan Qd4 Qc1 QSq QJ QbR QG QaD QbO Qas Qb3 QzC Qau Qcv.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Definition YUi(ws bs a:word 64):= (w2n ws+24<=w2n a/\w2n a+8<=w2n bs) \/YD bs 72 a.
Theorem Yim9 input ctxt s0 k out build ws bs pl rows n bo arr tx log buf fence first packet stop nib(floor:N):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let lo:=N.max(w2n nib+64)(w2n YG)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out Ybb build ->FLOOKUP(globals build)YaF=Some(ValWord nib) ->Ya1 start ws ->w2n bs+80<=floor ->w2n bs+80<=w2n buf ->w2n bs<=w2n arr ->w2n bs+80<=w2n(YE bs) ->lo<=w2n bs -> (forall a,YUi ws bs a ->104<=w2n a/\w2n a+8<=floor) /\ (forall a,YUi ws bs a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\ (forall a,YUi ws bs a ->Yew owns lo bs arr buf a).
Proof.
intros owns lo D start Out Here Nib(Sponge&_&_&w&K&Bound)Floor Buf Order Key Before.
rewrite(YiY input ctxt s0 k out build _ D Out Here)in Nib.
change(FLOOKUP(globals(YcC start))YaF=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as<-.
unfold lo in*;change(w2n YG)with 2701132496 in*.
unfold YUi,YD.
split;[intros a A;lia|split;[intros a A;left;lia|]].
intros a A;split;[lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists(n2w 88),(w2n bs+80-88);split.
- left;left;left;unfold YbE;right;right;right;right;right;auto.
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qcf3.
