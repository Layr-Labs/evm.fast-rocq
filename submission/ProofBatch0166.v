From Candidate Require Import ProofBatch0088 ProofBatch0039 ProofBatch0077 ProofBatch0130 ProofBatch0087 ProofBatch0046 ProofBatch0040 ProofBatch0136 ProofBatch0142 ProofBatch0054 ProofBatch0047 ProofBatch0056 ProofBatch0041 ProofBatch0034 ProofBatch0002 ProofBatch0065 ProofBatch0036 ProofBatch0055 ProofBatch0026 ProofBatch0013 ProofBatch0023 ProofBatch0025 ProofBatch0074 ProofBatch0007 ProofBatch0035 ProofBatch0128 ProofBatch0067 ProofBatch0076 ProofBatch0006 ProofBatch0000 ProofBatch0021 ProofBatch0001 ProofBatch0028 ProofBatch0024 ProofBatch0070 ProofBatch0080 ProofBatch0057 ProofBatch0011 ProofBatch0014 ProofBatch0138 ProofBatch0003 ProofBatch0134 ProofBatch0135 ProofBatch0103 ProofBatch0143 ProofBatch0012 ProofBatch0082 ProofBatch0045 ProofBatch0038 ProofBatch0052 ProofBatch0115 ProofBatch0114 ProofBatch0069 ProofBatch0085 ProofBatch0090 ProofBatch0089 ProofBatch0051 ProofBatch0068 ProofBatch0044 ProofBatch0032 ProofBatch0145 ProofBatch0126 ProofBatch0125 ProofBatch0081 ProofBatch0091 ProofBatch0132 ProofBatch0078 ProofBatch0022 ProofBatch0144 ProofBatch0148 ProofBatch0141 ProofBatch0149 ProofBatch0165 ProofBatch0118 ProofBatch0104 ProofBatch0139 ProofBatch0124 ProofBatch0105 ProofBatch0119 ProofBatch0037 ProofBatch0075 ProofBatch0106 ProofBatch0160 ProofBatch0164 ProofBatch0116 ProofBatch0010 ProofBatch0049 ProofBatch0029 ProofBatch0018 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0053 ProofBatch0020 ProofBatch0062 ProofBatch0058 ProofBatch0063 ProofBatch0004 ProofBatch0059 ProofBatch0064 ProofBatch0071 ProofBatch0061 ProofBatch0005 ProofBatch0066 ProofBatch0009 ProofBatch0093 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0120 ProofBatch0129 ProofBatch0122 ProofBatch0092 ProofBatch0123 ProofBatch0127 ProofBatch0019 ProofBatch0095 ProofBatch0131 ProofBatch0083 ProofBatch0084 ProofBatch0073 ProofBatch0121 ProofBatch0133 ProofBatch0156 ProofBatch0154 ProofBatch0111 ProofBatch0152 ProofBatch0060 ProofBatch0099 ProofBatch0072 ProofBatch0017 ProofBatch0100 ProofBatch0101 ProofBatch0098 ProofBatch0086 ProofBatch0097 ProofBatch0117 ProofBatch0113 ProofBatch0137 ProofBatch0079 ProofBatch0151 ProofBatch0150 ProofBatch0155 ProofBatch0161 ProofBatch0015 ProofBatch0153 ProofBatch0163 ProofBatch0157 ProofBatch0158 ProofBatch0140 ProofBatch0146 ProofBatch0162 ProofBatch0102 ProofBatch0096 ProofBatch0094 ProofBatch0108 ProofBatch0110 ProofBatch0109 ProofBatch0107 ProofBatch0159.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Lia Bool.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend Require wordLang.
Module QddI.
Import QVr QWz Qhl QdZ Q33 Q18 Qat QSA QXk Qfx QcK QUT QEl QJ QTC QF2 Qwg QQt Qcf QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaI Qfx Qyl Qai QJ Qab Qaj QOH QcF QjA Qfp QaQ QN QG Qbs Qcu QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qar Qao.
Import alignment.
Import Qhx QSh QcvS Q19 QQt Qwg QQ8 Q3m QVZ Q2T QxH QcvT QcvX QclV Qclp Q0w Qcx7 Qcm8 Qcx6 Qc4 Qcwb Qcx8 Qcx9 Qcx5 Qcm7 QcxA Qns Qm9 Qmi QkZ Qau Qa7 QaQ Qcwe Qcw2 Qcw0 QcxB Qd1G Qcw3 Qcl0 Qclj Qckj QxR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfg.
Import Qrq Qa3 Qckz.
  Import QcxX.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcw2 QcxW QcxY Qcxc Qcxd QcyI QcyJ QcyM QcyK Qd1K Qd6E Qd6D Qd6i Qd76 Qd77 Qd78 Ql6 Qd7A Qd8Y Qd8Z Qy9 Qclj Qau.
  Definition created_tail_data(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)(floor:N)(fence first packet stop:word 64)(owns:word 64->N->Prop)(last:S):Prop:=Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start last/\ Yaw last/\ (exists address,Yj7 last bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)) /\ install_key bs msg tx fence first last.
Theorem YlLp input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:S)child(W:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->reached QG.entry_call start YaA p ->YAA start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAz start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child -> (forall b len,W b len ->owns b len/\Y0w start bs log tx b len) ->Yf2 W p ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yq9,z)=(None,x) ->Yx z=Yx s -> (exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yl head=Yl y ->lower+1<=clock y ->forall b len a,W b len ->YA b len a ->memory head a=memory p a.
Proof.
intros D start U P Seeds Rp Orders Open Regions ClearC Prep PX Store Same Snap Txs Call Hf CutY.
pose proof Orders as(Nib0&SpPl0&PlBs0&Protect0&Geo0&BsKey0&KeyLog0&Room0&Span0&Rest0).
pose proof Open as(Origin0&Names0&_).
pose proof(evaluate_clock _ _ _ _ Call)as Ty.
assert(CutS:lower+1<=clock s)by lia.
destruct(YjNF input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s child D U P Nib0 SpPl0 PlBs0 Protect0 Geo0 BsKey0 KeyLog0 Room0 Span0 Rp Open Prep CutS)as(StateS&BackS&_&_).
pose proof(Yjnd input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p s child W D U P Rp Orders Open Regions Prep CutS)as WordsS.
assert(ClearI:Yf2 W s)by(intros v q Lv;exact(ClearC v q(BackS v q Lv))).
pose proof Geo0 as(BsLog&LogBo&BoArr&ArrTx&FloorBound).
pose proof StateS as(LiveS&FieldsS&FeeS&BagS&ActiveS).
pose proof LiveS as((Tables&Packet) &Cache&Exit).
destruct Cache as(w&item&_&Placed&LiveP&_&OwnC).
pose proof OwnC as(hp&_&_&_&Php&_&HpHi&BsTx&_).
pose proof LiveP as(h1&Ph1&_&_&WLow&Wn&_&_&Gap1&ItemR).
destruct Placed as(lo&hi&_&tab&bound&kinds&live&childs&CellT&EndT&_).
assert(TabE:tab=Yq item).
{ destruct LiveP as(_&_&_&_&_&_& (_&Sl) &_);unfold Yj in Sl;rewrite Sl in CellT;now injection CellT as<-. }
subst tab.
set(low:=YjMv w item).
set(R:=YXq start s W w item bs).
assert(LowB:forall b len,low b len ->88<=w2n b/\24<=len/\w2n w<=w2n b/\w2n b+len<=w2n bs).
{ intros b len[(-> & ->)|(-> & ->)];unfold sourceBase in WLow;lia. }
set(wide:=fun b len=>owns b len \/low b len).
assert(TablesW:YZ s bs tx msg fence first wide).
{ refine(Y3S s bs tx msg fence first owns low Tables _).
refine(YVz s bs tx msg fence first low _ OwnC _).
intros b len Pc;right;destruct Pc as[Pc|(-> & ->)];[left;exact Pc|right;left;auto]. }
assert(OrdersW:YAA start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop wide).
{ exact(conj Nib0(conj SpPl0(conj PlBs0(conj(fun b size I=>or_introl(Protect0 b size I))(conj Geo0(conj BsKey0(conj KeyLog0(conj Room0(conj Span0 Rest0))))))))). }
assert(Mono:forall q,Yca 20 owns q ->Yca 20 wide q).
{ intros q(Fit&Ws);split;[exact Fit|intros a Q;destruct(Ws a Q)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
assert(StateW:created_state start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide child s).
{ destruct FieldsS as(RowsF&Link& (src&Sr&Qs) & (dst&Ds&Qd)).
exact(conj(conj(conj TablesW Packet)(proj2 LiveS))(conj(conj RowsF(conj Link(conj(ex_intro _ src(conj Sr(Mono _ Qs)))(ex_intro _ dst(conj Ds(Mono _ Qd))))))(conj FeeS(conj BagS ActiveS)))). }
assert(BsN:FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs)).
{ destruct Tables as(? & ? & ? & ? &_&_&_&_&_&_&_&_&Nb&_);exact Nb. }
assert(Kept:@reads_kept R log wide tx s).
{ split;[|split;[intros b len a _ _;reflexivity|split;[exact Wn|exact BsN]]].
intros b len[Pc|Pc].
- destruct(Regions b len Pc)as(Ow&_&Side);split;[left;exact Ow|split;[|destruct Side;lia]].
destruct Side as[(L1&_)|(L1&L2)];[left;lia|right;right;exists b;exact(conj L1(conj(N.le_refl _)L2))].
- destruct(LowB b len Pc)as(_&_&L1&L2);split;[right;exact Pc|split;[right;left;exact(conj L1 L2)|lia]]. }
pose proof(@created_launched_reads R input ctxt s0 k(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head child _ D U P Seeds Rp OrdersW Origin0 Names0 StateW Kept Prep PX Store Same Snap Txs Call Hf CutY)as(_& (_&_& (_&Values&WsH&_))).
cbn[read_piece YRK read_world R YXq]in Values,WsH.
intros b len a Q C;rewrite<-(WordsS b len a Q C);exact(Values b len a(or_introl Q)C).
Qed.
End QddI.
Module QddJ.
Import QVr QWz Qhl QdZ Q33 Q18 Qat QSA QXk Qfx QcK QUT QEl QJ QTC QF2 Qwg QQt Qcf QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaI Qfx Qyl Qai QJ Qab Qaj QOH QcF QjA Qfp QaQ QN QG Qbs Qcu QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qar Qao.
Import alignment.
Import Qhx QSh QcvS Q19 QQt Qwg QQ8 Q3m QVZ Q2T QxH QcvT QcvX QclV Qclp Q0w Qcx7 Qcm8 Qcx6 Qc4 Qcwb Qcx8 Qcx9 Qcx5 Qcm7 QcxA Qns Qm9 Qmi QkZ Qau Qa7 QaQ Qcwe Qcw2 Qcw0 QcxB Qd1G Qcw3 Qcl0 Qclj Qckj QxR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfg.
Import Qrq Qa3 Qckz.
  Import QcxX.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcw2 QcxW QcxY Qcxd QcyI QcyJ QcyM QcyK Qd1K Qd6E Qd6D Qd6i Qd76 Qd77 Qd78 Ql6 Qd7A Qd8Y Qd8Z Qy9 Qclj Qau.
  Definition created_tail_data(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64)(floor:N)(fence first packet stop:word 64)(owns:word 64->N->Prop)(last:S):Prop:=Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start last/\ Yaw last/\ (exists address,Yj7 last bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)) /\ install_key bs msg tx fence first last.
Import QdcX QddI Qar QaQ.
Theorem created_head_database input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(p s z x y head:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->reached QG.entry_call start YaA p ->YAA start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop owns ->YAz start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns p child ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yq9,z)=(None,x) ->Yx z=Yx s -> (exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yl head=Yl y ->lower+1<=clock y ->code_db start p ->forall w tab,FLOOKUP(globals p)(strlit "ws")=Some(ValWord w) ->Yj p w 16=panSem.Word tab ->forall b len a,code_words tab w b len ->YA b len a ->memory head a=memory p a.
Proof.
intros D start U P Seeds Rp Orders Open Prep PX Store Same Snap Txs Call Hf CutY Db w tab Wn Link.
destruct Db as(w1&b1&t1&keys&nodes&order&cap&stored&W1&B1&T1&Room&Spot&Low&_&Gap&_).
rewrite Wn in W1;injection W1 as<-;rewrite Link in T1;injection T1 as<-.
destruct Open as(Origin&Names&Layout& ((Tables&Packet) &Cache) &FieldsS&Rest).
pose proof Orders as(Nib0&SpPl0&PlBs0&Protect0&Geo0&BsKey0&KeyLog0&Room0&Span0&Rest0).
pose proof Tables as(hp&os&fs&ws1&Hp&Al&Max&BX&XF&FM&MF&FH&Bp&Ts&Bl&Tr&Wa& (Items&Peer) &Nodup&Sz).
rewrite Bp in B1;injection B1 as<-.
set(low:=code_words tab w).
set(wide:=fun b len=>owns b len \/low b len).
assert(Pref:owns(n2w 88)(w2n bs+80-88)).
{ apply Protect0;left;left;left;right;right;right;right;right;auto. }
assert(TablesW:YZ p bs tx msg fence first wide).
{ apply(Y3S p bs tx msg fence first owns low Tables).
exists hp,os,fs,ws1;do 13(split;[assumption|]).
split;[split;[|exact Peer]|split;[exact Nodup|]].
- intros r In;destruct(Items r In)as(Rd&Clear);split;[exact Rd|].
intros b len c k0[-> ->]Seg;pose proof(Clear _ _ _ _ Pref Seg)as Apart.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Apart;lia.
- intros b len[-> ->];lia. }
assert(OrdersW:YAA start(lower+1)bo arr pl rows n bs ws msg tx log buf floor fence first packet stop wide).
{ exact(conj Nib0(conj SpPl0(conj PlBs0(conj(fun b size I=>or_introl(Protect0 b size I))(conj Geo0(conj BsKey0(conj KeyLog0(conj Room0(conj Span0 Rest0))))))))). }
assert(Mono:forall q,Yca 20 owns q ->Yca 20 wide q).
{ intros q(Fit&Ws);split;[exact Fit|intros a Q;destruct(Ws a Q)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C)]. }
assert(OpenW:YAz start(lower+1)bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p child).
{ destruct FieldsS as(RowsF&Lk& (src&Sr&Qs) & (dst&Ds&Qd)).
exact(conj Origin(conj Names(conj Layout(conj(conj(conj TablesW Packet)Cache) (conj(conj RowsF(conj Lk(conj(ex_intro _ src(conj Sr(Mono _ Qs)))(ex_intro _ dst(conj Ds(Mono _ Qd))))))Rest))))). }
refine(YlLp input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head child low D U P Seeds Rp OrdersW OpenW _(code_words_clear p w tab Wn ltac:(lia))Prep PX Store Same Snap Txs Call Hf CutY).
intros b len H;split;[right;exact H|];destruct H as[-> ->];split;[lia|right;split;[exact Spot|lia]].
Qed.
End QddJ.
Module QddK.
  Import QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QcK QUT Qak Qag QEl QJ QTC QF2 Qwg QQt.
Import Qcf QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbj Qah QQ QaI Qfx Qyl Qac Qai QJ QaW Qab QOH QcF QjA Qfp QY QN QG Qbs Qba Qux Qi6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXW QZ0 QXz Qar Qao.
Import alignment.
Import QSh QcvS QUv Q19 QQt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad.
Import Qwg QQ8 Q3m QVZ Q2T QxH QcvX QclV Qclp Q0w Qcvy Qclq.
Import Qcvz.
Import QcvT Qcw0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfg.
Import Qcw2 Qcw3 Qj1 QcPo Qgw QJq QQ8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa3 Ql6.
Import Qau QX6.
Import Qcwd Qcwe QcxB QSh Qcw0 Qgm QaX QaW QUv QYQ Qm9 Qh6 QkH Qby QaJ.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcyF QddJ QcxD Qcxa Qcxd QcxW QddH Qku Qba QaX QdcX QddD QdcW Qag QuH QmW Qar Q2O Qol Qgm QI3 QdbJ.
Theorem created_launch_database input ctxt s0 k lower(x y p head:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->Ymx start(lower+1) ->Yfx start(lower+1) ->Yg8 start(lower+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->reached QG.entry_call start driver head ->reached QG.entry_call start Yce x ->evaluate(start_call,x)=(None,y) ->Yl head=Yl y ->lower+1<=clock y ->lower+1<=clock head ->QYQ.Y9q start x p msg ->reached Yce x driver head -> (forall sys wrapper base proc m,reached QG.entry_call start Yag sys ->reached Yag sys YhF wrapper ->Ya wrapper(strlit "msg")base ->reached Yag sys Ycl proc ->Ya proc(strlit "msg")m ->1<=clock proc ->2<=clock wrapper ->code_db start proc) ->code_db start head.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers At Rx StartRun Head Cut CutH Launch XH Db.
assert(Mx:mapped x)by exact(path_mapped _ start _ _(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))Rx).
assert(TimeX:lower+1+1<=clock x).
{ destruct(Yj1T x y(proj1 Mx)StartRun)as(sn&mid&rv&Edge&_&InitRun&_).
pose proof(YaP _ _ _ _(reached_child _ _ _ _ _ _(reached_root start_call x)Edge))as A.
rewrite StartRun,InitRun in A;cbn[snd]in A.
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&_&Tick)end.
pose proof(evaluate_clock _ _ _ _ InitRun)as B;change(clock mid<=clock x-1)in B;lia. }
destruct(YjNB input ctxt s0 k lower x p msg D U P Systems Txs Rest TimeX Launch)as(sc0&c0&f&bo&arr&pl&rows&n&bs&ws&tx&log&buf&dir&floor&fence&first&packet&stop&base0&wide&_&_&_&Entry0&Inc0&OpenS&_).
pose proof(Y9p start(lower+1)sc0 c0 bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop base0 wide Entry0 Inc0)as Orders.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&Rp&Prep&Txs0&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rw).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(TimeP:lower+1+1<=clock p)by lia.
destruct(YjN2 start w msg M Rw Mw)as(site&sc&els&e&u&lsd&rtd&val&midD&c&In0&_&Rsc&Msc&Enter&Ee&CE&Me&Steps&Pick&Ru&_&Mu&EnterD&RunD&DC&SameC&Late&Mc&Rc&Path).
pose proof(Yay _ _ _ _ EP)as TimeEP.
pose proof(Yay _ _ _ _ WP)as T2.
pose proof(Yay _ _ _ _(Qku.cut_path_reaches _ _ _ _ _ Path))as T3.
assert(ToP:reached site sc YaA p).
{ refine(reached_trans _ _ _ _ _ _ CE(reached_trans _ _ _ _ _ _(YdG _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdG _ _ _ _ _ Pick) (reached_trans _ _ _ _ _ _ DC(reached_trans _ _ _ _ _ _(Qku.cut_path_reaches _ _ _ _ _ Path)(reached_trans _ _ _ _ _ _ WP EP)))))). }
pose proof(Yay _ _ _ _ ToP)as Tsc.
destruct In0 as[<-|[<-|[]]].
{ exfalso;subst e.
exact(system_never_creates input ctxt s0 k(lower+1)sc u els msg D U P Rsc Msc ltac:(lia) (reached_trans _ _ _ _ _ _ Rsc CE)Me Steps Pick). }
set(en:=set_locals lw(dec_clock w))in*.
destruct(Yh7c start sc M Rsc)as(sys&mid&Top&Fresh&Path0).
assert(ToM:reached Yag sys(Ydm false)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path0))as Site.
pose proof(reached_trans _ _ _ _ _ _ Site CE)as Wrap.
pose proof(reached_trans _ _ _ _ _ _(YdG _ _ _ _ _ Steps)(reached_trans _ _ _ _ _ _(YdG _ _ _ _ _ Pick) (reached_trans _ _ _ _ _ _ DC(reached_trans _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)WP))))as ToEn.
pose proof(reached_trans _ _ _ _ _ _ Wrap ToEn)as Proc.
pose proof(reached_trans _ _ _ _ _ _ Site ToP)as TxP.
pose proof(reached_trans _ _ _ _ _ _ TxP(reached_trans _ _ _ _ _ _ PX XH))as ToH.
pose proof(Yay _ _ _ _ ToEn)as Early.
change(clock p<=clock en)in TimeEP.
pose proof(Db sys e msg en msg Top Wrap Me Proc Men ltac:(lia)ltac:(lia))as Index.
pose proof OpenS as(_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&Bp&_).
change(w2n Yy)with scratchStart in Max.
assert(TimeT:lower<=clock t)by(rewrite Ep in TimeP;change(lower+1+1<=clock t)in TimeP;lia).
destruct(YSU input ctxt s0 k o ls rt t child lower D U P Ro Ent Open TimeT msg Mo ltac:(lia))as(_&Older).
pose proof(path_mapped _ _ _ _ M Top)as Ms.
destruct code_pins as(_&W&_&K).
assert(Step:forall a b,reached Yag sys a b ->FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals sys)(strlit "ws") /\ FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals sys)(strlit "bs")).
{ intros a b R;exact(conj(proj2(Yaj(strlit "ws")past_start W _ _ _ _(proj1 Ms)(proj1 invoke_pins)R)) (proj2(Yaj(strlit "bs")past_start K _ _ _ _(proj1 Ms)(proj2 invoke_pins)R))). }
assert(Lift:forall a u b v,reached Yag sys a u ->reached Yag sys b v ->code_db start u -> (forall w0 tab,FLOOKUP(globals u)(strlit "ws")=Some(ValWord w0) ->Yj u w0 16=panSem.Word tab ->forall l len addr,code_words tab w0 l len ->YA l len addr ->memory v addr=memory u addr) ->code_db start v).
{ intros a u0 b v A B C;destruct(Step _ _ A)as(Wa&Ba);destruct(Step _ _ B)as(Wb&Bb).
refine(code_db_step start u0 v C _ _ ltac:(congruence)ltac:(congruence)).
- rewrite(YbJ _ _ _ _ A),(YbJ _ _ _ _ B);reflexivity.
- rewrite(reached_byte_order _ _ _ _ A),(reached_byte_order _ _ _ _ B);reflexivity. }
assert(Idx:code_db start p).
{ apply(Lift _ _ _ _ Proc TxP Index).
intros w0 tab W0 T0 l len a[-> ->]InA.
destruct Index as(w1&b1&t1&keys&nodes&order&cap&stored&W1&B1&T1&Room&Spot&Low&_&Gap&_).
rewrite W0 in W1;injection W1 as<-;rewrite T0 in T1;injection T1 as<-.
rewrite(proj2(Step _ _ Proc)),<-(proj2(Step _ _ TxP)),Bp in B1;injection B1 as<-.
unfold YA in InA;rewrite Ep;cbn[set_var set_locals memory].
rewrite Older by lia;exact(f_equal(fun d=>fst d a)Gen). }
exact(Lift _ _ _ _ TxP ToH Idx(created_head_database input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop wide p s z x y head f D U P Seeds Rp Orders OpenS Prep PX Store Same Snap Txs0 StartRun Head Cut Idx)).
Qed.
End QddK.
Module QddL.
Import QVr QWz Qhl Q33 Q18 Qat QSA QXk Qfx QcK QUT QEl QJ QTC QF2 Qwg QQt Qcf QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU QaI Qfx Qyl Qai QJ Qab Qaj QOH QcF QjA Qfp QN QG Qbs QQO QQn QxR.
Import HostMemory.
Import QXW QZ0 QXz Qar Qao.
Import alignment.
Import Qhx QSh QcvS Q19 QQt Qwg QLp QQ8 Q3m QVZ Q2T QxH QcvT QcvX QclV Qclp Q0w Qcx7 Qcm8 Qcx6 Qc4 Qcwb Qcx8 Qcx9 Qcx5 Qcm7 QcxA Qns Qm9 Qmi QkZ Qau Qa7 Qcwe Qcw2 Qcw0 QcxB Qd1G Qcw3 Qcl0 Qclj Qckj QxR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfg.
Import Qrq Qa3 Qckz.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qd6E Qd6D Qd6i Qd6j Qd76 Qd77 Qd78 Qd79 Ql6 Qd7A QdcX Qd81 Qcwc.
Theorem ordinary_head_database input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop(p s z x y head:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->YbO start cut ->reached QG.entry_call start YaA p ->QSh.ordinary_open_state start cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p child ->evaluate(preparation,p)=(None,s) ->reached YaA p Yce x ->evaluate(Yq9,z)=(None,x) ->Yx z=Yx s -> (exists w,Ya z(strlit "snapshot")w) ->clock x<=clock s ->evaluate(start_call,x)=(None,y) ->Yl head=Yl y ->cut<=clock y ->code_db start p ->forall w tab,FLOOKUP(globals p)(strlit "ws")=Some(ValWord w) ->Yj p w 16=panSem.Word tab ->forall b len a,code_words tab w b len ->YA b len a ->memory head a=memory p a.
Proof.
intros D start U P Seeds Rp Open Prep PX Store Same Snap Txs Call Hf CutY Db w tab Wn Link.
destruct Db as(w1&b1&t1&keys&nodes&order&cap&stored&W1&B1&T1&Room&Spot&Low&_&Gap&_).
rewrite Wn in W1;injection W1 as<-;rewrite Link in T1;injection T1 as<-.
pose proof Open as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &Hp&Al&Max&_&_&_&_&_&Bp&_).
rewrite Bp in B1;injection B1 as<-.
set(W:=code_words tab w).
assert(Regions:forall b len,W b len ->Y0w start bs log tx b len).
{ intros b len[-> ->];split;[lia|right;split;[exact Spot|lia]]. }
assert(ClearT:region_clear W bs tx msg p).
{ set(owns:=QSh.ordinary_owns bo arr pl rows n bs key tx log buf fence first packet stop).
assert(Pref:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;left;left;right;right;right;right;right;auto. }
assert(L:later_words p p).
{ split;[exists hp,hp;split;[exact Hp|split;[exact Hp|split;[exact Al|split;[lia|intros;reflexivity]]]]|auto]. }
pose proof Open as((_&_&Sp&Le&_) &_).
pose proof(Yjlz p p bs tx msg fence first owns owns Tables Pref L ltac:(lia)(fun _ _ X=>X))as Sep.
intros top old fresh warm Ht Bo Fo Wo r In Rd b len c k0[-> ->]Seg.
pose proof(Sep top old fresh warm Ht Bo Fo Wo r In Rd _ _ c k0 Pref Seg)as Apart.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Apart;lia. }
pose proof(code_words_clear p w tab Wn ltac:(lia))as ClearC.
destruct(Yjl2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p child W Open Regions ClearT ClearC)as(w0&item&LiveP&ClearI&OpenW&Kept).
set(R:=YXq start p W w0 item bs)in*.
destruct(@ordinary_launched_journal R input ctxt s0 k cut bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x y head child _ D U P Seeds Rp OpenW Kept Prep PX Store Same Snap Txs Call Hf CutY)as(Live&Fee&St&_&Values&WsH&_).
cbn[read_piece YRK read_world R YXq]in Values,WsH.
intros b len a Q Cell;exact(Values b len a(or_introl Q)Cell).
Qed.
End QddL.
Module QddM.
  Import QVr QWz Qhl.
Import Q33.
Import Q18 Qat.
Import QSA QXk Qfx QcK QUT Qak Qag QEl QJ QTC QF2 Qwg QQt.
Import Qcf QcU QV8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT QU Qbj Qah QQ QaI Qfx Qyl Qac Qai QJ Qab QOH QcF QjA Qfp QY QN QG Qbs Qba Qux Qi6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQO QQn QxR.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QXW QZ0 QXz Qar Qao.
Import alignment.
Import QSh QcvS Q19 QQt.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qad.
Import Qwg QQ8 Q3m QVZ Q2T QxH QcvX QclV Qclp Q0w Qcvy Qclq.
Import Qaf.
Import Qcvz.
Import QcvT Qcw0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfg.
Import Qcw2 Qcw3 Qj1 QcPo Qgw QJq QQ8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa3 Ql6.
Import Qau QX6.
Import Qcwd Qcwe QcxB QSh Qcw0 Qgm QdR QaX Qa4 QYQ Qm9 Qh6 QkH Qby QaJ.
  Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcyF QddL QddH Qku QoN Qba QaX QdcX QddD QdcW Qag QuH QmW Qar Q2O Qol Qgm QI3 QdbJ.
Theorem ordinary_launch_database input ctxt s0 k lower(x y p head:S)msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbO start(lower+1) ->Ymx start(lower+1) ->Yfx start(lower+1) ->Yg8 start(lower+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->reached QG.entry_call start driver head ->reached QG.entry_call start Yce x ->evaluate(start_call,x)=(None,y) ->Yl head=Yl y ->lower+1<=clock y ->lower+1<=clock head ->QYQ.Yaoy start x p msg ->reached Yce x driver head -> (forall sys wrapper base proc m,reached QG.entry_call start Yag sys ->reached Yag sys YhF wrapper ->Ya wrapper(strlit "msg")base ->reached Yag sys Ycl proc ->Ya proc(strlit "msg")m ->1<=clock proc ->2<=clock wrapper ->code_db start proc) ->code_db start head.
Proof.
intros D start U P Seeds Systems Txs Rest Setters Auth Transfers At Rx StartRun Head Cut CutH Launch XH Db.
destruct(YjPu input ctxt s0 k lower x y p head msg D U P Seeds Systems Txs Rest Setters Auth Transfers At Rx StartRun Head Cut CutH Launch)as(f&bo&arr&pl&rows&n&bs&ws&key&tx&log&buf&dir&floor&fence&first&packet&stop&OpenS&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct Launch as(s&z&o&ls&rt&child&t&w&lw&sc&els&Rp&Prep&Txs0&Store&Same&Snap&Ro&Ent&Open&Ep&Mo&Mw&Men&Gen&WP&EP&PX&Rc& (m&Mc) &Enter&Route).
set(e:=set_locals els(dec_clock sc))in*;set(en:=set_locals lw(dec_clock w))in*.
destruct(Yh7c start sc M Rc)as(sys&mid&Top&Fresh&Path).
assert(ToM:reached Yag sys(Ydm false)mid)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path))as Site.
assert(Wrap:reached Yag sys YhF e).
{ assert(Shape:exists key sh q,YcO=DecCall key sh(strlit "process_message_call")[Var Local(strlit "m")]q)by(do 3 eexists;vm_compute;reflexivity).
eapply reached_trans;[exact Site|];destruct Shape as(k0&sh&q&Shape);rewrite Shape.
exact(reached_child _ _ _ _ _ _(reached_root _ sc)(bound_run _ _ _ _ _ _ _ _ _ Enter)). }
pose proof(reached_trans _ _ _ _ _ _ Wrap(YdG _ _ _ _ _ Route))as Wr.
pose proof(reached_trans _ _ _ _ _ _ Wr WP)as Proc.
pose proof(reached_trans _ _ _ _ _ _ Proc EP)as ToP.
pose proof(reached_trans _ _ _ _ _ _ ToP(reached_trans _ _ _ _ _ _ PX XH))as ToH.
pose proof(Yay _ _ _ _ PX)as TP.
pose proof(Yay _ _ _ _ EP)as TE.
pose proof(Yay _ _ _ _(YdG _ _ _ _ _ Route))as TW.
assert(Emsg:Ya e(strlit "msg")msg).
{ change(follows_route(Ypg++[seq_first;conditional_no])YhF e(YrI(strlit "process_message"))w)in Route.
destruct(YG9 _ _ _ _ _ _ Route)as(q&u&Prefix&Suffix).
destruct(YVy e u q(YJ _ _(proj1(path_mapped _ _ _ _ M Top))_ _ Wrap)Prefix)as(Slot& ->).
apply YbSA in Suffix;subst w;unfold Ya;rewrite<-Slot;exact Mw. }
change(clock p<=clock en)in TE.
change(clock w<=clock e)in TW.
assert(Te:clock en=clock w-1)by reflexivity.
pose proof(evaluate_clock _ _ _ _ StartRun)as Ty.
assert(Tp:lower+1<=clock p)by lia.
pose proof(Db sys e msg en msg Top Wrap Emsg Proc Men ltac:(lia)ltac:(lia))as Index.
pose proof OpenS as(_&_&_&_& ((Tables&_) &_) &_).
pose proof Tables as(hp& ? & ? & ? &_&_&Max&BX&XF&FM&MF&FH&Bp&_).
change(w2n Yy)with scratchStart in Max.
assert(TimeT:lower<=clock t)by(rewrite Ep in Tp;exact(N.le_trans _ _ _(N.le_add_r _ _)Tp)).
destruct(YSU input ctxt s0 k o ls rt t child lower D U P Ro Ent Open TimeT msg Mo ltac:(lia))as(_&Older).
pose proof(path_mapped _ _ _ _ M Top)as Ms.
destruct code_pins as(_&W&_&K).
assert(Step:forall a b,reached Yag sys a b ->FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals sys)(strlit "ws") /\ FLOOKUP(globals b)(strlit "bs")=FLOOKUP(globals sys)(strlit "bs")).
{ intros a b R;exact(conj(proj2(Yaj(strlit "ws")past_start W _ _ _ _(proj1 Ms)(proj1 invoke_pins)R)) (proj2(Yaj(strlit "bs")past_start K _ _ _ _(proj1 Ms)(proj2 invoke_pins)R))). }
assert(Lift:forall a u b v,reached Yag sys a u ->reached Yag sys b v ->code_db start u -> (forall w0 tab,FLOOKUP(globals u)(strlit "ws")=Some(ValWord w0) ->Yj u w0 16=panSem.Word tab ->forall l len addr,code_words tab w0 l len ->YA l len addr ->memory v addr=memory u addr) ->code_db start v).
{ intros a u b v A B C;destruct(Step _ _ A)as(Wa&Ba);destruct(Step _ _ B)as(Wb&Bb).
refine(code_db_step start u v C _ _ ltac:(congruence)ltac:(congruence)).
- rewrite(YbJ _ _ _ _ A),(YbJ _ _ _ _ B);reflexivity.
- rewrite(reached_byte_order _ _ _ _ A),(reached_byte_order _ _ _ _ B);reflexivity. }
assert(Idx:code_db start p).
{ apply(Lift _ _ _ _ Proc ToP Index).
intros w0 tab W0 T0 l len a[-> ->]InA.
destruct Index as(w1&b1&t1&keys&nodes&order&cap&stored&W1&B1&T1&Room&Spot&Low&_&Gap&_).
rewrite W0 in W1;injection W1 as<-;rewrite T0 in T1;injection T1 as<-.
rewrite(proj2(Step _ _ Proc)),<-(proj2(Step _ _ ToP)),Bp in B1;injection B1 as<-.
unfold YA in InA;rewrite Ep;cbn[set_var set_locals memory].
rewrite Older by lia;exact(f_equal(fun d=>fst d a)Gen). }
exact(Lift _ _ _ _ ToP ToH Idx(ordinary_head_database input ctxt s0 k(lower+1)bo arr pl rows n bs ws key msg tx log buf dir floor fence first packet stop p s z x y head f D U P Seeds Rp OpenS Prep PX Store Same Snap Txs0 StartRun Head Cut Idx)).
Qed.
End QddM.
Module QddN.
Import Qdr Qmi QcoU Qbs QaI Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QG Qgj QaX Qaq.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qb2 Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qr3 Qfp Qfx Qao.
Import Qcf Qet.
Import extra.
Import option.
Import QbY QaP Qcb Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QcB QdJ Qc7 QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Q6D Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ.
Import words alignment.
Import SourceSemantics Parameters.
Import Qat Qcb QeF Qau Qay Qbs QN QT QJ QU QG QaX QaT Qab QbJ Qr3.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QU QaX.
Import Qay QN1 Qb0z QaI Qfx QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau Qay QU Qbs QhK QcYT QcYU QT QaI QJ Qab Qcf QN QG.
Import HostMemory.
Import pan_commonProps.
Import Qat Qau QhK Qab QN QT QJ Qaq QcB Qcf QaI QdJ QG QYQ QcoY Q6D QN1 Qb2 Qao Qcoi Qcoj.
Import panSem.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition system_entry_ready(start sys:state 64 HostMemory.HostMemory):=exists bo arr pl rows n bs cell,YbR sys bo arr pl rows n bs cell/\YdQ start sys bs arr/\ w2n bs+80<=w2n(YD bs) /\w2n cell+8<=w2n bs/\ (forall b pl0,reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl0 ->pl0=pl).
  Theorem YlLq {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Yb5r en ->exists x y,reached QG.entry_call start Yce x/\evaluate(start_call,x)=(None,y) /\ Yl en=Yl y/\reached Yce x Yb5r en/\clock en<=clock x/\clock en<=clock y.
Proof.
intros Code R;destruct driver_origins_checked as((D&P) & (D1&P1) & (D2&P2)).
destruct(Ygd _ _ _ D P QG.entry_call start en Yb5r Code eq_refl eq_refl R eq_refl)as(p&u&At&Edge& [Bad|(f&args&ls&rt&N&Call&Enter& ->)]);[discriminate Bad|].
unfold Yb5t in N;apply bool_decide_spec in N;subst f.
assert(I:Yb5u p=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];reflexivity. }
destruct(Ygd _ _ _ D1 P1 QG.entry_call start u p Code eq_refl eq_refl At I)as(q&v&Prev&Link& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
apply Yb61 in T;subst q.
assert(S:u=v).
{ unfold YpA in Link;inversion Link;subst;[reflexivity|discriminate I]. }
subst u.
destruct(Ygd _ _ _ D2 P2 QG.entry_call start v YpA Code eq_refl eq_refl Prev eq_refl)as(q&x&Init&Before& [T|(f&a&l&sh&Bad&_) ]);[|discriminate Bad].
apply Yb62 in T;subst q;unfold Yce in Before;inversion Before;subst.
exists x,v;split;[exact Init|split;[assumption|split;[reflexivity|]]].
split.
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Before]|exact Link]|exact Edge]. }
match goal with E:evaluate(start_call,x)=(None,v) |- _=>pose proof(evaluate_clock _ _ _ _ E)end.
change(clock v-1<=clock x/\clock v-1<=clock v);lia.
Qed.
End QddN.
Module QddO.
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
Import QdbM QdcX.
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
End QddO.
Module QddP.
  Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qol Qp8 QEz Qcb Qat Qai5 QHz QjD Qc0 QavR QaY Qan Qb7 QG QN QT QJ QQ Qac QY Qai QU Qab Qah Qaw QtZ QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyP:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]YlY).
Import Qaw8 QfD Qb2 Qae Qchr Qdr QaJ QjB.
Open Scope N_scope.
Import Qsb QdDj QKr QN1 QdR Qby QQa QaX Qc2j Qc2i.
Theorem route_low input ctxt s0 k b out sys sc lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sc ->reached body sys YhN sc ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->Qsb.Ydj start cell ->memory sc cell=memory sys cell.
Proof.
intros D start Beacon Local Out Site U P Cut Run S CellFit Spot.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yeck sys sc(proj1 Ms)Run)as(mid&ls&rt&ev&post&Fresh&Ent&Call&Mid&Next&Way).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)post))in*.
set(ent:=set_locals ls(dec_clock mid))in*.
pose proof(Yay _ _ _ _(YdG _ _ _ _ _ Way))as Cr;change(clock sc<=clock post)in Cr.
assert(PostTime:lower<=clock post)by lia.
assert(Time:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock post<=clock(dec_clock mid))in T;change(clock post<=clock mid-1)in T;lia).
assert(TimeSys:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
assert(FreshSite:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YTj true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot;eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(Ye9z start sys mid lower bo arr pl rows n bs cell M Base U P Time FreshSite Fresh S)as Prior.
pose proof S as((B0&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&buf&floor&Dir&Views&Address&Bound0&Buf&KeyEnd0&Block&Cell&Buffer&Key0).
destruct(YeDV start sys mid lower bs pl rows n bo arr hp directory parts records zones buf cell floor M Base FreshSite U P TimeSys Fresh ltac:(lia)B0 Ix Dir Views Address(proj2 Bound0)Buf CellFit KeyEnd0 Block Cell Buffer Key0)as(tx&log&_&JournalName&Al&Early&BufFit&Group&Catalog).
pose proof(proj1 Bound0)as ArrFloor.
pose proof(path_mapped _ _ _ _ Ms Mid)as Mm.
destruct(Yecl mid ls rt(proj1 Mm)Ent)as(target&Target&Addr).
assert(Visit:reached body sys ext_body ent).
{ eapply reached_child;[exact Mid|change(child_run YyP mid ext_body(set_locals ls(dec_clock mid)));apply bound_run with(rt:=rt);exact Ent]. }
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yh8 _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y9W input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y6N start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
assert(Bound:w2n bs<=floor).
{ pose proof(proj1(proj2 S))as(idx&hp2&key&j&owner&tab&_&_&_&_&_&StartLog&LogEnd&BoEnd&_).
pose proof Prior as(_&_&_&h&dir&parts2&records2&zones2&keybuf&top&_&_&_&_&_&KeyEarly&_).
destruct(YoU input ctxt s0 k out body sys D Out Site)as(owner' &B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Yv0 input ctxt s0 k out body sys _ _ D Out Site Stored Sk);lia. }
pose proof Prior as(_&_&_&h0&dir&parts2&records2&zones2&keybuf&top&_&_&_&_&_&KeyEarly&_).
pose proof(YHC bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))as EntryCat.
destruct(YeDj bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev D Out(reached_trans _ _ _ _ _ _ Site Visit)EntryCat Bound ltac:(lia)Lo ltac:(lia)Addr U P Call PostTime)as(PostTables&_).
destruct PostTables as(h&os&fs&Hp&_&High&_&_&_&_&_&_&_&_&Ranges).
assert(BsTop:w2n bs+80<=w2n h).
{ destruct(Ranges(n2w 88:word 64)(w2n bs+80-88)ltac:(left;do 5 right;split;reflexivity))as(_&_&E).
change(w2n(n2w 88:word 64))with 88 in E;lia. }
destruct(Y3a sys ready sc h Ms(path_mapped _ _ _ _ Ms Next)Hp High Next Way)as(msg&Name&Low&_&Keep0).
rewrite Keep0 by lia.
change(memory post cell=memory sys cell).
transitivity(memory mid cell).
- exact(Yk3J input ctxt s0 k b out sys ent post lower bs pl rows n bo arr tx log buf cell directory floor target ev D Beacon Local Out Site Visit Origin Addr S(proj1 EntryCat)(proj2 EntryCat)CellFit BufFit ltac:(lia)Bound Lo ltac:(lia)U P Call PostTime Spot).
- destruct(Ytq start sys mid lower M Base FreshSite U P TimeSys Fresh)as(base&H&_&_&_&_&Keep).
pose proof(proj1 Spot)as SpLo.
assert(88<=w2n YG)by(vm_compute;discriminate).
pose proof S as(_&_&_&hs&dir1&parts1&records1&zones1&keybuf1&top1&Dir1&_&_&_&_&_&Reg1&_).
destruct(proj1 Reg1)as(p1&n1&Seg1&Lo1&Hi1).
pose proof(proj1(proj2(proj2(proj2 Dir1)))p1 n1 Seg1)as(_&_&End1).
pose proof(proj1 Dir1)as Hs;unfold Yn in H,Hs;rewrite H in Hs;injection Hs as<-.
apply Keep;lia.
Qed.
End QddP.
Module QddQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qau QJ QN QT QG Qaf QaX Qab Qbj Qa7.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import QT Qag QaoF Qai Qaf QJ QN Qau QG.
Import lemmas.
Import Qbnn Qbnp Qaf QbX Qbj Qb2 QT Qag Qfq Qai QJ QN Qau QG QaoF QdDu QdDv.
Open Scope N_scope.
Import QdDz QdcX Qdcf Qdci.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdcj QdbK QdcX QdcW Qag QuH Qba Qdck QcU.
Example system_pins:keeps_key(strlit "ws")past_start YaO=true/\keeps_key(strlit "bs")past_start YaO=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem system_code_from_low input ctxt s0 k b lower(t:state 64 HostMemory.HostMemory)cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body t ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->beacon_entered b lower ->low_kept start cell b t ->code_db start t.
Proof.
intros D start U P Rb Rt W(sys&First&Time)Keep.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C0 _ _ Rb)as C.
destruct code_pins as(_&Ws&_&Bs).
exact(code_after_beacon input ctxt s0 k b sys lower t cell D U P Rb First Time(YbJ _ _ _ _ Rt)(reached_byte_order _ _ _ _ Rt)W(proj2(Yaj _ _ Ws _ _ _ _ C(proj1 system_pins)Rt)) (proj2(Yaj _ _ Bs _ _ _ _ C(proj2 system_pins)Rt))Keep).
Qed.
End QddQ.
Module QddR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import Qau QJ QN QT QG Qaf QaX Qab Qbj Qa7.
Import Base.
Import extra.
Import SourceSemantics Parameters.
Import QT Qag QU QaoF Qai Qaf QJ QN Qau QG.
Import lemmas.
Import Qbnn Qbnp Qaf QbX Qbj Qb2 QT Qag Qfq Qai QJ QY QN Qau QG QaoF QdDu QdDv.
Open Scope N_scope.
Import QdDz QdcX Qdcf Qdci.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qdcj QdbK QdcX QdcW Qag QuH Qba Qdck QcU QddP QddQ Qcb Qar Qay Q6D Qfp QdR Qcq4 QcqI.
Theorem route_database input ctxt s0 k b sys sc p lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached YaO b body sys ->reached body sys YhN sc ->reached body sys YaA p ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sc ->w2n bs+80<=w2n(YD bs) ->YbR sys bo arr pl rows n bs cell -> (forall a,w2n a+8<=w2n bs ->memory p a=memory sc a) ->code_db start sys ->code_db start p.
Proof.
intros D start B Pl R Route Rp U P T KeyLow Cat Keep Db.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C0 _ _ B)as C.
destruct code_pins as(_&W&_&G).
pose proof(reached_trans _ _ _ _ _ _ R Rp)as Bp.
refine(code_db_step start sys p Db(YbJ _ _ _ _ Rp)(reached_byte_order _ _ _ _ Rp)_ _ _).
- rewrite(proj2(Yaj _ _ W _ _ _ _ C(proj1 system_pins)Bp)).
symmetry;exact(proj2(Yaj _ _ W _ _ _ _ C(proj1 system_pins)R)).
- rewrite(proj2(Yaj _ _ G _ _ _ _ C(proj2 system_pins)Bp)).
symmetry;exact(proj2(Yaj _ _ G _ _ _ _ C(proj2 system_pins)R)).
- intros ws tab Ws Slot base len a(-> & ->)Inside;unfold YA in Inside.
destruct Db as(w&bs1&tab1&keys&nodes&ord&cap&stored&Ww&Bs&Link&Room&Low&Lo&Top&Gap&Index).
rewrite Ws in Ww;injection Ww as<-;rewrite Slot in Link;injection Link as<-.
pose proof(proj1(proj1 Cat))as Bsys;rewrite Bsys in Bs;injection Bs as<-.
pose proof Cat as(_&_&_&h&dir&parts&records&zones&keybuf&floor&_&_&_&_&_&KeyHigh&_).
destruct(YUI start sys body C0 eq_refl eq_refl(reached_trans _ _ _ _ _ _ B R))as(out&Out&Site).
rewrite Keep by lia.
exact(route_low input ctxt s0 k b out sys sc lower bs pl rows n bo arr a D B Pl Out Site U P T Route(Yj8Z sys bo arr pl rows n bs cell a ltac:(lia)ltac:(lia)Cat)ltac:(lia) (QcqI.low_spot_up start tab a Low ltac:(lia))).
Qed.
End QddR.
Module QddS.
Import QaC QaW Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QaK Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ QU Qaa Qac QgU Qan Qag QbX Qab Qau Qfq Qa7 Qct Qar.
Import alignment.
Import QbC QbA QcQ.
Import alignment.
Import QjH Qa9 QQb QAn Qdi QbS QY5 QacG QEv Qha QacK QacR QZf Qhk QFo QcoM.
Theorem YlLr input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch YjM warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjM,warmed)=(None,fin) ->exists post last,reached YjM warmed Yo6 post/\evaluate(Yo6,post)=(None,last) /\Yl fin=Yl last/\YaV post bs tx msg fence first owns/\ (forall a,Ylg dispatch msg a ->memory post a=memory warmed a) /\ (forall a,YOp start bs a ->memory post a=memory warmed a).
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root YjM warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBo _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(QcoM.Yj1F input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Call)as(End&Keep&Older)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End(conj Keep Older))]]].
Qed.
Import Qat.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QacR QacL QacK QacO QlZ Qaci Qhk QkV QaC Qdi Qacg QbA Qau QbC QaT QNC Qa7 Qar Qa9 Qcc Qao Qbn QaK QZ Qai QQ QG QaW QJ Qaf QN QT Qac QY Qah Qaw Qae Qab QU Qan Qaa Q12 QacG QY5 QbS Qbb.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Lemma warm_address_table_above_prefix {F}(s:state 64 F)bs tx msg fence first owns tab:YaV s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->112<=w2n bs ->Yj s msg 152=panSem.Word tab ->w2n bs+80<=w2n tab.
Proof.
intros(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&_&Rows&Group&_)Prefix Low Slot.
set(row:=Build_record_table 152 20 24 4).
assert(Member:List.In row message_access_rows)by(now left).
destruct(Ybo _ _ _ _ _ Rows Member)as(pre&item&post&Where& ((_&Word) &_)).
change(Yj s msg 152=panSem.Word(Yq item))in Word.
rewrite Slot in Word;injection Word as E;subst tab.
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Where;apply in_elt).
destruct(proj1 Group item In)as(Ready&Apart).
pose proof(proj1 Ready)as Base.
pose proof(Apart(n2w 88)(w2n bs+80-88)(Yq item)88 Prefix(or_introl(conj eq_refl eq_refl)))as Sep.
unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;unfold sourceBase in Base;lia.
Qed.
Theorem delegation_low input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->reached YaL en YfI gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=panSem.Word msg ->Yc7 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydq gate child msg ->evaluate(YfI,gate)=(Some(panSem.Return rv),ended) ->forall a,YOp start bs a ->memory ended a=memory gate a.
Proof.
intros D start Sys Visit At Prior Saved Time Ev Cells Fr Link Group Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended).
{ pose proof(YaP _ _ _ _ At)as C.
rewrite Run in C;cbn[snd]in C;lia. }
pose proof Group as(h&old&fresh&warm&H&_&Max&BsFit&TxFit&Fence&Message&Header&_).
assert(Lo:112<=w2n bs)by(assert(112<=w2n YG)by(vm_compute;discriminate);lia).
assert(Room:forall a,YOp start bs a ->w2n a<scratchStart).
{ intros a A;pose proof(proj1(proj2 A));change(w2n h<=scratchStart)in Max;lia. }
assert(AwayMsg:forall a i,YOp start bs a ->i<176 ->a<>(msg+n2w i)%w).
{ intros a i A Small Eq;pose proof(proj1(proj2 A));apply(f_equal w2n)in Eq.
rewrite Yo in Eq by(pose proof(w2n_lt h);lia);lia. }
assert(AwayFrame:forall a i,YOp start bs a ->i<=192 ->a<>(child+n2w i)%w).
{ intros a i A Small Eq;pose proof(Room a A);apply(f_equal w2n)in Eq.
rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Finish:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->forall a,YOp start bs a ->memory ended a=memory u a).
{ intros u Site Ret a A.
exact(YTS start en u ended lower child msg rv a M(Yab _ _ _ D)Prior Saved Root Ev Cells Fr Link Site(Room a A) (AwayMsg a 112 A ltac:(lia))(AwayMsg a 120 A ltac:(lia))Ret Tm). }
destruct(YIm gate ended false rv bs tx msg fence first base Mg Group Run)as[(_&Site&Ret)|(arm&key&stop&copied&last&Where&Rest&Frame&Key& (Al&Gap&Copy) &Gc&Next&Ret)].
- exact(Finish gate(reached_trans _ _ _ _ _ _ At Site)Ret).
- set(owns:=Yai base key stop).
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMg gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycm copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybz;right;right;right;right;right;auto. }
assert(WarmAfter:w2n bs+80<=w2n tab)by(exact(warm_address_table_above_prefix copied bs tx msg fence first owns tab Gc(or_introl Prefix)Lo Field)).
set(observe:=fun(b:word 64)len=>b=n2w 88/\len=w2n bs+80-88).
assert(Ranges:forall b len,observe b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n tab/\w2n b+len<=scratchStart).
{ intros b len(-> & ->);change(w2n(n2w 88:word 64))with 88.
change(w2n h<=scratchStart)in Max;repeat split;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
destruct(Yd6o copied last child tab key bs tx msg fence first owns observe Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Ranges Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&WarmKeep).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(YlLr input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Visit Site Prior Saved Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&_&_&CodeKeep).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as Post.
intros a A;rewrite(Finish arm(reached_trans _ _ _ _ _ _ At Next)Ret a A).
change(memory(Yl arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(StoresKeep:memory z a=memory post a).
{ refine(delegated_result_away en child msg a(memory post a)Me Ev Cells Link _ _ post _ z Post eq_refl Done Logic.I).
- intros i I;apply(AwayMsg a i A);cbn[List.In]in I;lia.
- intros i I;apply(AwayFrame a i A I). }
assert(Cell:YA(n2w 88)(w2n bs+80-88)a).
{ unfold YA;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd78 _ _ _ A);pose proof(proj1(proj2 A));lia. }
rewrite StoresKeep,(CodeKeep a A),(WarmKeep _ _ a(conj eq_refl eq_refl)Cell).
destruct Copy as(Before&_&Keep).
unfold Yn in Before,H;rewrite H in Before;injection Before as<-.
apply Keep;left;pose proof(proj1(proj2 A));lia.
Qed.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo Qbo0 QZf Q7l QNP QDf QNC Qoo Qhk QkV Qkk QlZ QaC QZ QaK Qcc Qao Qa9 QbC QbA Qar Qa7 Qai Qag QQ QG QaW QJ Qaf QN QT Qac QY Qah Qaw Qae Qau Qab Qan QU Qo4 QEj Qcl Qaa Qct.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem dispatch_low input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,en))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->evaluate(YaL,en)=(YdK false rv,ended) ->forall a,YOp start bs a ->memory ended a=memory en a.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Me.
destruct(YFg false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&At&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_).
rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some( [(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "recipient")](local_tail YHn),site)=(YdK false rv,last))in Eval.
destruct(YFJ false YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)At Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc7 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact Group).
pose proof Group as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros a Owned.
destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell).
exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(QcoM.Yj1F input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Visit AtEx Prior Saved Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word&Earlier).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&Gate&_&Gp&R&Z).
assert(Gg:Yc7 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split.
- rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yj;rewrite Obs;try assumption.
+right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(delegation_low input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Visit Gate Prior Saved Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as Keep.
intros a Old;change(memory(Yl ended)a=memory en a);rewrite Final,Exit,Z.
change(memory z a=memory en a);rewrite(Keep a Old).
change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Earlier a Old).
change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq.
Qed.
End QddS.
Module QddT.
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
Import Qbj QQ QaI Qfx QJ Qab Qaj Qfp QN Qbs.
Import Base.
Import words.
Import Qat QT Qbj QaN QaI Qfx Qaf QJ Qab Qcf Qfp QN Qau QG Qba QaM Qbs QhK QQ Qhx QcYT QcYU.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import QFo.
Import QcR QdV QaI QdcX QdcW Qag QuH Qba Qar Qcf.
Lemma startup_db(start p s z x head:state 64 HostMemory.HostMemory)bs:mapped start ->reached QG.entry_call start YaA p ->reached QG.entry_call start Yce x ->reached QG.entry_call start driver head ->reached Yce x driver head ->evaluate(preparation,p)=(None,s) ->Yx z=Yx s ->evaluate(Yq9,z)=(None,x) ->FLOOKUP(globals p)(strlit "bs")=Some(ValWord bs) ->w2n bs<=scratchStart -> (exists nib,FLOOKUP(globals(YcG start))YaF=Some(ValWord nib)) -> (forall a,YOp start bs a ->w2n a<scratchStart ->memory x a=memory p a) -> (forall a,w2n a+8<=scratchStart ->memory head a=memory x a) ->code_db start p ->code_db start head.
Proof.
intros M Rp Rx Rh XH Prep Same Store Bp Max(nib&Nib)Keep Head Db.
pose proof(YJ _ _(proj1 M)_ _ Rp)as Cp.
pose proof(YJ _ _(proj1 M)_ _ Rx)as Cx.
destruct(Ybl _ _ _ _ Store)as(_&Gs).
assert(G:globals x=globals s)by(rewrite Gs;exact(f_equal snd Same)).
destruct code_pins as(_&W&_&K).
refine(code_db_step start p head Db _ _ _ _ _).
- rewrite(YbJ _ _ _ _ Rh),(YbJ _ _ _ _ Rp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Rh),(reached_byte_order _ _ _ _ Rp);reflexivity.
- rewrite(proj2(Yaj _ _ W Yce x driver head Cx ltac:(vm_compute;reflexivity)XH)),G.
exact(Yap _ _ W(preparation,p)Cp ltac:(vm_compute;reflexivity)_ _ Prep).
- rewrite(proj2(Yaj _ _ K Yce x driver head Cx ltac:(vm_compute;reflexivity)XH)),G.
exact(Yap _ _ K(preparation,p)Cp ltac:(vm_compute;reflexivity)_ _ Prep).
- intros ws tab Ws Slot base len a(-> & ->)Inside;unfold YA in Inside.
destruct Db as(w&bs1&tab1&keys&nodes&ord&cap&stored&Ww&Bs&Link&Room& (Lo&Order&_) &_&_&Gap&Index).
rewrite Ws in Ww;injection Ww as<-;rewrite Slot in Link;injection Link as<-.
rewrite Bp in Bs;injection Bs as<-.
rewrite Head by lia;apply Keep;[|lia].
split;[lia|split;[lia|exists nib;split;[exact Nib|specialize(Order nib Nib);lia]]].
Qed.
End QddT.
Module QddU.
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
Import QaC Qmq Qjn Qhb QDf QZ QlZ QxD Qbj QaK QQ QaI Qdj Qfx QmW Qac Qbn Qhk QJ Qab Qaj QZp Q5p Qfp QY QN Qae Qbs Qcx.
Import Base.
Import words.
Import Qaw Qah Qac Q5p Qkk QaC Qmq Qjn Qhb QDf Qat QZ QT QlZ Qan Qbj QaN QaI Qa9 Qfx QmW Qai QJ Qb0 Qab Qcf Qfp QY QN Qau QG Qay Qae Qcx QU QaH Qam QaA Qap QhF QAL Qcc Qbn QaW QZp Qbs Qaa QhK QQ Qdj QxD Qhx QVx QcYT QcYU.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import QddS QFo.
Theorem YlLs input ctxt s0 k sys s post z x snap lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(preparation,s)=(None,post) ->lower<=clock post ->evaluate(Yq9,z)=(None,x) ->Yx z=Yx post ->Ya z(strlit "snapshot")snap ->reached QG.entry_call start Yce x ->opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yht s msg te ->Ygk s msg bs ->Ydq s child msg ->let builder:=BuilderKeyBuffer buf in let owns:=Ynh ws item bs pl rows n bo arr tx log builder fence first in Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ya5 start ws ->YbY s tx ws item ->Ych s ws bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YD bs)+64<=w2n b) ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->forall a,YOp start bs a ->w2n a<scratchStart ->memory x a=memory s a.
Proof.
intros D start Sys Visit Prior Saved Prep Cut Store Same Snap Launch Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(PrepSite:reached YaA s preparation s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(RootPrep:reached QG.entry_call start preparation s)by exact(reached_trans _ _ _ _ _ _ Root PrepSite).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
assert(U:YC QG.entry_call start(lower+1))by(intros p x0 f args b ls sh C0 S A E B;exact(Prior p x0 f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))by(intros tag x0 sp fp S B;exact(Saved tag x0 sp fp S ltac:(lia))).
  intros a Old Small.
assert(Ready:memory post a=memory s a).
{ destruct(YaD YF preparation s)as(work&W).
destruct(YCs s post work(proj1 Ms)Prep W)as[(Data&_)|(depth&finish&v&j&_&Entry&Call&_&Data&_&_&At)].
- now rewrite(f_equal fst Data:memory post=memory s).
- pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ PrepSite At))as Md.
pose proof(f_equal fst Entry:memory depth=memory s)as Mem.
pose proof(f_equal snd Entry:globals depth=globals s)as Gl.
pose proof Layout as(Record&Active&_).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yj depth child 112=panSem.Word msg)by(unfold Yj;now rewrite Mem).
assert(Env:Yht depth msg te)by(unfold Yht,Yj in*;now rewrite Mem).
destruct Env as(_&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycm depth child 112 Md Record);[lia|reflexivity]).
destruct(YRl false depth finish child msg te v(proj1 Md)Ev Dom K Te Zero Call)as(dispatch&ended&val&Here&Frame&Eval&End).
pose proof(reached_trans _ _ _ _ _ _ At Here)as PrepDispatch.
pose proof(reached_trans _ _ _ _ _ _ PrepSite PrepDispatch)as Route.
pose proof(reached_trans _ _ _ _ _ _ Visit Route)as Site.
pose proof(path_mapped _ _ _ _ Ms Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Dt:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D1:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&BT&TF&FM&MF&FH&_).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yn;rewrite G;exact Ptr.
- intros;now rewrite Dt. }
assert(Ws:FLOOKUP(globals dispatch)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by now rewrite G.
destruct(QZp.placed_cache_frame s dispatch hp hp tx bs ws item Fr ltac:(lia)Ws Cache Place ltac:(lia))as(Cdis&Pd).
pose proof(Yibm s dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Prefix0 Fr Ws)as Next.
pose proof(YDl s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as Act.
pose proof(Yibf dispatch bs pl rows n bo arr tx log builder msg fence first ws item kb Act Next)as Own.
assert(Args:Ygk dispatch msg bs)by(unfold Ygk,Yj in*;now rewrite Dt).
assert(Handle:Ydq dispatch child msg)by(unfold Ydq,Yj in*;now rewrite G,Dt).
assert(Slot:Yao dispatch child 112 msg)by(change(Yao(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(Cells:Yd4 child).
{ apply Ylw;rewrite<-(proj2 Mc);apply(Ycm dispatch child _ Mc Record); [lia|reflexivity|lia|reflexivity]. }
assert(Ord:YgA dispatch(child+n2w 168)%w).
{ apply(YuR start s depth dispatch lower child _ M(Yab _ _ _ D)U P RootPrep ltac:(lia)Layout At Entry Here).
rewrite Yo by(pose proof(proj1 Cells);lia);lia. }
assert(Done:lower<=clock(snd(evaluate(YaL,dispatch)))).
{ pose proof(YaP _ _ _ _ PrepDispatch)as T;rewrite Prep in T;cbn[snd]in T;lia. }
pose proof(dispatch_low input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys Site Prior Saved Done Cells Record Slot Handle Args Act Order Floor Ord Eval a Old)as Keep.
rewrite(f_equal fst Data:memory post=memory finish).
rewrite(f_equal(fun u:state 64 HostMemory.HostMemory=>memory u a)End:memory finish a=memory ended a).
now rewrite Keep,Dt. }
pose proof(path_mapped _ _ _ _ M Launch)as Mx.
destruct(Yd80 input ctxt s0 k lower s D U P RootPrep ltac:(lia))as(rec&Cur&Bottom&Room).
pose proof(YMz s post(proj1 Ms)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory post)as Mz;pose proof(f_equal snd Same:globals z=globals post)as Gz.
assert(Ea:eval z(YfK(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdJ;rewrite Gz;exact Key).
assert(Ew:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))by exact Snap.
destruct(YbS _ _ _ _ _ _ Ea Ew Store)as(_&_&Keep).
rewrite<-Ready,<-Mz;apply Keep;intro Eq;subst a.
rewrite Yo in Small by lia;lia.
Qed.
End QddU.
Module QddV.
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
Import Qb2 QT Qcb Qai QJ QY QN QG Qk4.
Import words.
Import Qk4 Qbs QaI Qai.
Import QN QT QJ Qaf QaN Qag Qc4 QU ProtectedGlobal.
Import QG Qaz Qak QQ QY Qdk QaX Qaq Qac Qah QaT Qaw QeS QgU QaJ Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qab Qcb Qau Qfq Qa7 QbJ Qo4 Qfp Qfx Qao.
Import Qet.
Import option.
Import QbY QaP Qcb Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO QcR Qj3 QiT Qgq.
Import ffi.
Import Qc0 QaRg QaRl QaYL Qabx.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QaJ QN1 QKQ Qat Qcb Qau Qbs Qai QN QT QJ Qag QU QG QQ QY QaX Qac Qah QaT Qaw Qab QbJ Qo4.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QU QaX.
Import Qc0 Qo4 QaJ QN1 QZY Qb0z QQ QaI Qfx Qac QJ Qab Qfp QY QN Qbs.
Import Base.
Import Qaw Qat QaN Qfx Qaf Qfp Qau QU Qbs QhK QcYT QcYU QT Qah QQ QaI Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ Qk4 Qdz.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qcb Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import QcT Qdu Q9b QbQi QPW.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import QAD Q5S.
Import Qss Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qak Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qah Qaw Qke Qaq QBE Qsu Qag Qy8 QaJ Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qaf QIH QJd QG QdT Qb2 QaI QT QU Qaz Qao QN QQ QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ QY Qai Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX QaJ Qgq.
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
Import Qai Qof QUp Qhi Qhl Qj0 Qdk QBb Qah Qaw Qfp QTO Qf1 QbJ Qo4 QqB Qha Qa7 Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQA Q7d QcQY QcQb Q8M QcQB Qji QaT Qj6 Qdu QpX QRT QyY Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 QcT SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qaf Qa5 QaR Qab Qaz Qak QU.
Import Qao FrameIterationWork.
Import QY Qer Qag Qcw Qkc QcF Qbs Q2i QQ3 QcK Qac Qaq.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl QGf QaJ QcR Qgq QhK QIc QKG QiT QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qc0 Qfq QKk QEz Qdr QDu QK5 QaN Qdk QeS QgU Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qa7 Qm0 QdV QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE QNZ QM6 QNF QN6 Qw4 Qe3 Qj3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 QcT Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Qaw.
Import Q73 QbRb Qac Qah Qag QU.
Import QO2 QPC Qof Qaq Qsu QbJ Qak QBm.
Import Qr6 Qj5 QUU QEN Qada Qaz Qab Qer QaX QT Qom Qaf QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QcZP QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ Qai QY QN Qht QG.
Import Qag Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qaf Qoj Qak Qaz QqA Qht QaJ QT.
Import QU Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QY QkI Qab Qac QgA QfJ QmF Qa3 Qbr QaR Qkn Qah Qaw QQ Qai Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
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
Import Qss Qg1 Qsd Qht QoW Qmo QSD.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import QcXN.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qo7 Qpz QcQ8 QqM QcR0 QhE QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q8A.
Import QcHx Qk4 QiG QUK Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal QaX Qaq QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah Qaw.
Import QcR.
Import QYx QY3.
Import QZk.
Import QZu QiT QZJ QUI Qvt Qak QcT Qac QaJ QeS Qev Qdr Qab Qdk Qdz QaP QT Qag QU Qcb QQ Qaf QJ QN Qaz QEx Qau Qiq Qat QG QY Qai QaT QdV Qj3 Quo Qm0 QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI QwK Qcpg Qb1l QAy QXm QPS QcqA Qtm Qrv Q9h Qh6 QSE QeO QLg QdT QMV Qc0 QbX QqP Qma QTp.
Import QQ1 QcqF QcqG QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai QcT QaJ Qak Qdz QbX QqP Qma Qc0 Qcb Qvt QCW QeS QwK QiG QcqB QcqC.
Import Qc0 QCW Qvt Q0r Qcq8 QcvF QcvH QctR QcU QdDg QdDh QdDi Qdr QqC QJ Qaw QaJ Qai QQ QG QN QT Qaf Qac Qev.
Import Qcpo Qsf QcvA QAy QPS QcqA.
Import Qcb Qab QU Qa7 QaT Qau QdDw.
Import QiG QcqD QwK QcqB Qb2 QeO QfA QdV QcR Qm0 ProtectedGlobal Qag Qj3 QiT.
Import Qcpg Qb1l Qc3d Qc3Q.
Import SiteTracker Qrv QXm QqP.
Import QUF QzZ Qtm Qh6 QTp Qk4 QdDz QdDc Qcq4.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QdbK.
Section Block.
Variables(input:InputBlob)(ctxt:list(decname*struct_info))(s0:S)(k high:N).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Let start:S:=set_clock k s0.
Let root:=QG.entry_call.
Let lower:=high+1.
Hypothesis U0:YC root start high.
Hypothesis P0:YB root start high.
Hypothesis Seeds:YbO start high.
Hypothesis Txs:Yfx start lower.
Hypothesis BeaconLow:beacon_low_words start lower.
Hypothesis TxLow:transaction_low_words start lower.
Local Lemma M:mapped start.
Proof. exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)). Qed.
Local Lemma U:YC root start lower.
Proof. intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(unfold lower in Time;lia)A0). Qed.
Local Lemma P:YB root start lower.
Proof. intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(unfold lower in Time;lia)X Y). Qed.
Local Lemma Systems:Ymx start lower.
Proof. exact(YwP input ctxt s0 k high D U0 P0 Seeds). Qed.
  Lemma transactions_low b bo arr pl rows n bs cell:reached root start YaO b ->YkX start bo pl bs cell ->YbR b bo arr pl rows n bs cell ->forall e last r,reached root start Yag e ->evaluate(Yag,e)=(Some(panSem.Return r),last) ->lower<=clock last ->low_count start b e bo arr pl rows n bs cell ->low_count start b last bo arr pl rows n bs cell.
Proof.
intros Rb Places Cat e last r A E T(C&L).
assert(Tp:YHz start bo arr pl rows n bs cell)by exact(conj Places(ex_intro _ b(conj Rb Cat))).
split;[exact(Txs bo arr pl rows n bs cell e last r Tp A E T C)|].
exact(low_kept_trans start b e last cell L(TxLow bo arr pl rows n bs cell e last r Tp A E T C)).
Qed.
  Lemma request_entry_low b site caller f args:reached root start YaO b ->lreach YaO b site caller ->YN site f args ->lower<=clock caller ->mentions f YvK||mentions f YuW=true ->mentions f YjN=false ->mentions f YCd=false ->mentions f YgE=false ->mentions f fresh_tx_call=false ->mentions f Yrv=false ->mentions f Yen=false ->mentions f YHF=false ->mentions f YiG=false ->beacon_entered b lower/\exists w bo arr pl rows n bs cell,Yk39 s0 k b bo arr pl rows n bs cell/\reached YaO b request_site w/\ low_count start b w bo arr pl rows n bs cell/\lreach request_site w site caller.
Proof.
intros Rb L Here Time _ N1 N2 N3 N4 N5 N6 N7 N8.
change YaO with(Seq YjN Yoh)in L.
destruct(YDU _ _ _ _ _ _ _ L Here N1)as(t0&Run0&L0).
rewrite(proj1 history_prefix_shape)in L0.
destruct(lreach_dec _ _ _ _ _ _ _ _ _ L0 Here)as(v&Ev&Sh&L1).
destruct(YDU _ _ _ _ _ _ _ L1 Here N2)as(h&Hash&L2).
change Yjo with(Seq YgE YhP)in L2.
destruct(YDU _ _ _ _ _ _ _ L2 Here N3)as(s&Hist&L3).
assert(Bh:reached YaO b Yjo h).
{ change YaO with(Seq YjN Yoh).
eapply reached_child;[|exact(seq_right_run _ _ _ _ Hash)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ Ev Sh)].
rewrite<-(proj1 history_prefix_shape);eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Run0)]. }
pose proof(reached_trans _ _ _ _ _ _ Rb Bh)as Rh.
assert(Origin:exists hargs,QUK.history_cache_origin b h hargs).
{ destruct(YZl start h M ltac:(eapply reached_child;[exact Rh|change Yjo with(Seq YgE YhP);apply seq_left_run]))as(b1&ret&B1&Beacon&_&FrameH&Th&_).
pose proof(Yfl start b b1(proj1 M)Rb B1)as<-.
destruct history_call_is_system as(hargs&Args).
exists hargs;split;[exact Bh|split;[exact Args|exists ret;exact(conj Beacon(conj Th FrameH))]]. }
destruct Origin as(hargs&Origin).
assert(Bs1:reached YaO b YhP s)by(eapply reached_child;[exact Bh|change Yjo with(Seq YgE YhP);exact(seq_right_run _ _ _ _ Hist)]).
pose proof(reached_trans _ _ _ _ _ _ Rb Bs1)as At.
pose proof(Yay _ _ _ _(Yaa _ _ _ _ L3))as Ts.
pose proof Hist as Hist1;rewrite(proj1(proj2 Origin))in Hist1.
destruct(YbM _ _ _ _ _ Hist1 Logic.I)as(vs&pc&ls&rt&rv&mid&Vals&Look&Body&Tick&Es).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _(proj1 M)_ _ Rh)Fn Look)as Eq;subst pc.
destruct(history_entry_low input ctxt s0 k high D U0 P0 Seeds BeaconLow b h hargs ls rt vs Rb Origin Rh Vals Look(Ykw _ _ _ _ Hist1)rv mid Body ltac:(rewrite Es in Ts;change(clock caller<=clock mid)in Ts;lia))as(Rsys&Entered&bo&arr&pl&rows&n&bs&cell&Facts&Wcell&Bcell&_&Cm).
pose proof Facts as(Pl&Places&Sponge&Cat0).
pose proof(proj1(witness_room input ctxt s0 k high D U0 P0 b cell bs Rb Wcell Bcell Entered))as Room.
pose proof Places as(b1&Rb1&_&_&Bsb&CSp&CellBs&SpPl&KeyLo&BlockLow).
pose proof(Yfl start b b1(proj1 M)Rb Rb1)as<-.
pose proof(Yab _ _ _ D)as B.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Cat:low_count start b s bo arr pl rows n bs cell).
{ rewrite Es;refine(low_count_frame start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo mid(set_locals(locals h)mid)_ eq_refl Cm).
exact(YI _ _ _ _ Body(path_mapped _ _ _ _ M Rsys)). }
pose proof(Yj70 start b s pl M Rb Pl At)as PlS.
  change YhP with(Seq panLang.Skip(Seq fresh_tx_call(Seq Yrv Yww)))in L3.
destruct(YDU _ _ _ _ _ _ _ L3 Here eq_refl)as(x&Sk&L4);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(YDU _ _ _ _ _ _ _ L4 Here N4)as(v1&Fresh&L5).
destruct(YDU _ _ _ _ _ _ _ L5 Here N5)as(t&Anc&L6).
assert(B1:reached YaO b(Seq fresh_tx_call(Seq Yrv Yww))s).
{ eapply reached_child;[exact Bs1|];change YhP with(Seq panLang.Skip(Seq fresh_tx_call(Seq Yrv Yww)));apply seq_right_run;rewrite evaluate_eqn;reflexivity. }
assert(B2:reached YaO b(Seq Yrv Yww)v1)by(eapply reached_child;[exact B1|exact(seq_right_run _ _ _ _ Fresh)]).
assert(B3:reached YaO b Yww t)by(eapply reached_child;[exact B2|exact(seq_right_run _ _ _ _ Anc)]).
pose proof(reached_trans _ _ _ _ _ _ Rb B1)as R1;pose proof(reached_trans _ _ _ _ _ _ Rb B2)as R2;pose proof(reached_trans _ _ _ _ _ _ Rb B3)as R3.
assert(FreshAt:reached root start fresh_tx_call s)by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(low_count_fresh start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo lower M B U P s v1 ltac:(pose proof(Yay _ _ _ _(Yaa _ _ _ _ L5));lia)FreshAt Fresh Cat)as Cv.
pose proof(low_count_ancestor start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo v1 t(path_mapped _ _ _ _ M R2)Anc Cv)as Ct.
assert(PlT:Ya t(strlit "pl")pl).
{ unfold Ya in*;refine(eq_trans(YeJ(strlit "pl")(Yrv,v1)eq_refl _ _ Anc(or_introl eq_refl))_).
exact(eq_trans(YeJ(strlit "pl")(fresh_tx_call,s)eq_refl _ _ Fresh(or_introl eq_refl))PlS). }
change(Yww)with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yen YfA)))in L6,B3.
destruct(lreach_dec _ _ _ _ _ _ _ _ _ L6 Here)as(w1&E1&S1&L7).
destruct(lreach_dec _ _ _ _ _ _ _ _ _ L7 Here)as(w2&E2&S2&L8).
assert(B4:reached YaO b(Seq Yen YfA)(set_var(strlit "i")w2(set_var(strlit "ptxs")w1 t))).
{ eapply reached_child;[eapply reached_child;[exact B3|exact(dec_run _ _ _ _ _ _ E1 S1)]|exact(dec_run _ _ _ _ _ _ E2 S2)]. }
set(en:=set_var(strlit "i")w2(set_var(strlit "ptxs")w1 t))in*.
pose proof(reached_trans _ _ _ _ _ _ Rb B4)as LoopAt.
assert(PlE:Ya en(strlit "pl")pl)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact PlT).
pose proof(low_count_frame start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo t en(path_mapped _ _ _ _ M R3)eq_refl Ct)as Cen.
destruct(YDU _ _ _ _ _ _ _ L8 Here N6)as(fin&Run&L9).
assert(Loop:reached root start Yen en)by(eapply reached_child;[exact LoopAt|apply seq_left_run]).
assert(B5:reached YaO b YfA fin)by(eapply reached_child;[exact B4|exact(seq_right_run _ _ _ _ Run)]).
pose proof(reached_trans _ _ _ _ _ _ Rb B5)as RootF.
pose proof(low_count_transactions start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo lower M B U P en fin(transactions_low b bo arr pl rows n bs cell Rb Places Cat0)Loop Run ltac:(pose proof(Yay _ _ _ _(Yaa _ _ _ _ L9));lia)Cen)as Cfin.
assert(PlF:Ya fin(strlit "pl")pl).
{ unfold Ya in*;exact(eq_trans(YeJ(strlit "pl")(Yen,en)eq_refl _ _ Run(or_introl eq_refl))PlE). }
change YfA with(Seq YHF(Seq panLang.Skip(Seq YiG(Seq panLang.Skip request_site))))in L9,B5.
destruct(YDU _ _ _ _ _ _ _ L9 Here N7)as(u&SetIndex&L10).
assert(B6:reached YaO b(Seq panLang.Skip(Seq YiG(Seq panLang.Skip request_site)))u)by(eapply reached_child;[exact B5|exact(seq_right_run _ _ _ _ SetIndex)]).
pose proof(low_count_balance_index start bo arr pl rows n bs cell b ltac:(lia)BlockLow KeyLo fin u(path_mapped _ _ _ _ M RootF)SetIndex Cfin)as Cu.
assert(PlU:Ya u(strlit "pl")pl).
{ unfold Ya in*;exact(eq_trans(YeJ(strlit "pl")(YHF,fin)eq_refl _ _ SetIndex(or_introl eq_refl))PlF). }
destruct(YDU _ _ _ _ _ _ _ L10 Here eq_refl)as(x&Sk&L11);rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(B7:reached YaO b(Seq YiG(Seq panLang.Skip request_site))u)by(eapply reached_child;[exact B6|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
destruct(YDU _ _ _ _ _ _ _ L11 Here N8)as(w&Withdraw&L12).
assert(B8:reached YaO b(Seq panLang.Skip request_site)w)by(eapply reached_child;[exact B7|exact(seq_right_run _ _ _ _ Withdraw)]).
pose proof(reached_trans _ _ _ _ _ _ Rb B7)as R7.
assert(Wroot:reached root start YiG u)by(eapply reached_child;[exact R7|apply seq_left_run]).
destruct(Yeh9 input ctxt s0 k b _ lower cell bs D Rb Rsys ltac:(pose proof(evaluate_clock _ _ _ _ Body);rewrite Es in Ts;change(clock caller<=clock mid)in Ts;lia)U P ltac:(destruct Places as(b2&Rb2&_&Wsb&_);pose proof(Yfl start b b2(proj1 M)Rb Rb2)as<-;exact Wsb)Bsb)as(_&_&nib&Nib&NibC).
assert(Tb:lower<=clock b)by(pose proof(Yay _ _ _ _ Bs1);lia).
destruct(YnR input ctxt s0 k b lower D U P Tb Rb)as(pl0&_&_&_&_&Order&_&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ pose proof(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _(YJ _ _(proj1 M)_ _ Rb) (eq_refl:keeps_key YaF Ytk YaO=true)B7))as K1.
pose proof(proj2(Yaj _ _(proj1 nibble_key_checked)_ _ _ _(YJ _ _(proj1 M)_ _ Rb) (eq_refl:keeps_key YaF Ytk YaO=true)Bh))as K2.
pose proof(Yj3 input ctxt s0 k _ sysbody _ D Rsys(reached_root _ _))as K3.
change(FLOOKUP(globals h)YaF=FLOOKUP(globals(YcG start))YaF)in K3.
rewrite K1,<-K2,K3;exact Nib. }
destruct Cu as((StateU&ZeroU) &LowU).
assert(Arr:w2n bs+80<=w2n arr)by(pose proof(proj1(proj1 StateU))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);lia).
destruct(Yj9I start u bo arr pl rows n bs cell Arr StateU)as(_&Cat48&Cat56).
destruct(Yj8d input ctxt s0 k u w lower bo arr pl rows n bs cell nib D U P Wroot Withdraw ltac:(pose proof(Yay _ _ _ _(Yaa _ _ _ _ L12));lia)PlU CSp CellBs Nu Nib NibC SpPl(Order nib Nib)KeyLo Cat48 Cat56 StateU)as(Cw&Count&_).
assert(LowW:low_kept start cell b w).
{ refine(low_kept_trans start b u w cell LowU _);intros a Spot Le.
pose proof(proj1 Spot)as(SpA&NibA&_).
pose proof(low_spot_88 start a(proj1 Spot))as A88.
assert(BsArr:w2n bs+8<=w2n arr+128)by lia.
assert(BaseA:Yj6s start u bo arr pl rows n bs a).
{ split;[exact(Yj8Z u bo arr pl rows n bs cell a ltac:(lia)ltac:(lia)(proj1(proj1 StateU)))|exact(proj2(proj1 StateU))]. }
exact(proj2(proj2(Yj6w input ctxt s0 k u w lower bo arr pl rows n bs a nib D U P Wroot Withdraw ltac:(pose proof(Yay _ _ _ _(Yaa _ _ _ _ L12));lia)PlU SpA ltac:(lia)Nu(NibA nib Nib)SpPl(Order nib Nib)KeyLo Cat48 Cat56 BaseA))). }
destruct(YDU _ _ _ _ _ _ _ L12 Here eq_refl)as(x&Sk&L13);rewrite evaluate_eqn in Sk;injection Sk as<-.
split;[exact Entered|];exists w,bo,arr,pl,rows,n,bs,cell;split;[exact Facts|split;[|split;[exact(conj(conj Cw(eq_trans Count ZeroU))LowW)|exact L13]]].
eapply reached_child;[exact B8|apply seq_right_run;rewrite evaluate_eqn;reflexivity].
Qed.
End Block.
End QddV.
Module QddW.
Import QfA Qeg QaN Qc4 ProtectedGlobal Qgj QaX Qax QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qay.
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
Import QG QQ QY.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import Qev.
Import alignment.
Import extra.
Import option.
Import Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QZu QZJ QUI Qvt QqP QbX Qac QeS Qev Qdr Qab Qbo Qdz QeO QdT QaP QT QU Qma QQ QJ QN QEx Qau Qiq Qat QG QY Qa7 Qae QaT Qad QsG QqC Quo.
Import HostMemory.
Import QtL QPI QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC.
Import Qc3S Qdr Qc3U.
Import QaYo QqP Qc3Q QaZU QhZ QaY7 Qev Qc3R Qc3P.
Import Qaaq.
Import QN QT QJ QaN ProtectedGlobal.
Import QQ QY Qgj Qae Qad QaT QG QU Qax Qbo Qac QaX Qb2 QeS QdT QeO Qab Qdz QaYU QaYm Qma Qc3C Qc39 Qc3E Qc3D Qc3G Qc3H Qc3I Qc3W Qke Qc4 Q6D Qc3d Qp8 Qc3V QQ1 QPS Qcq9 Qrv.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrc sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Import Q6D Qp8 QwK Qc3d Qc3H QXm QcqA QPS Qcq9 QcU QdE2 Qgj.
Import QdE4.
Theorem deposit_path_low(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell lg0 m0 top:let alloc:=DecCall(strlit "dep")One(strlit "alloc")[panLang.Const(n2w 8)]YhQm in top<=w2n bo ->w2n bs+80<=w2n(YD bs) ->base_addr start=n2w sourceBase ->mapped start ->reached QG.entry_call start alloc s ->reached alloc s sysbody sys ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->exists t,reached alloc s Ysl t/\reached Ysl t sysbody sys/\ low_kept_state start bo arr pl rows n bs cell lg0 m0 top t/\ Yj97 s t bo arr.
Proof.
intros alloc TopBo KeyLo Base M Site R Catalog;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YcvU BlockAllocate(strlit "dep")[panLang.Const(n2w 8)]YhQm s sys Ms eq_refl R)as(pc&ls&sh&value&fin&Ent&Body&At&Rest).
destruct Ent as(vs&Args&Look&Tick);change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms)in Look;change(YO0 BlockAllocate)with(strlit "alloc")in Look;rewrite Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(YdU entry fin(n2w 8)(ValWord value)(proj1 Ms)eq_refl Body)as(hp&H&Grow&Hi&Eq&Mem&G)end;injection Eq as<-.
destruct Catalog as(Catalog&J0&W0).
pose proof Catalog as(((_& (idx&Journal) &_) &_) &_).
destruct Journal as(old&key&log&owner&tab&Ptr&_&_&_&_&_&_&BoArr&Out&_).
destruct Out as(_&_& (base&Pb&End&Lim) &_).
change(Yn s value)in H;unfold Yn in H,Ptr;rewrite H in Ptr,Pb;injection Ptr as<-;injection Pb as<-;specialize(Grow Lim).
set(b:=set_var(strlit "dep")(ValWord value)(set_locals(locals s)fin))in*.
destruct(YhQn _ _ b sys Rest)as(A&R1).
destruct(YhQn _ _ _ sys R1)as(B&R2).
destruct(YhQn _ _ _ sys R2)as(C&R3).
lazymatch type of R3 with reached _ ?st _ _=>set(en:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site At)as E0;pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ E0 A)B)C)as E.
assert(Men:mapped en)by(exact(path_mapped _ _ _ _ M E)).
assert(Inv:Yd2c s en value).
{ exists value,(n2w 0),(n2w 0),(Yac value(n2w 8)).
split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split]]].
- constructor;change(w2n(n2w 0:word 64))with 0 in*;lia.
- split;[exact G|intros a _;exact(f_equal(fun m=>m a)Mem)]. }
destruct(YcvO en sys QaYo.request_loop Ysl ltac:(discriminate)eq_refl Men R3)as(t&Run&Sub&Visit).
destruct(YhQk HostMemory.HostMemory s en t value Men Inv Run)as(d&used&cap&next&_&_&_&Bounds&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists t;split.
- exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ A(reached_trans _ _ _ _ _ _ B(reached_trans _ _ _ _ _ _ C Visit)))).
- split;[exact Sub|].
assert(Count:Yj97 s t bo arr).
{ intros limit(j&Small&State);exists j;split;[exact Small|].
apply(Yd2d s t bo arr j value next H State Frame);[destruct Bounds;lia| |].
- rewrite Dom,(proj2 Men);symmetry;exact(proj2 Ms).
- rewrite Byte;change(be fin=be s);exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))). }
split;[|exact Count].
destruct Frame as(Globals&Keep).
assert(Top:Yn t next)by(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Alv:aligned 3 value)by exact(Yj96 start s alloc M Base ltac:(vm_compute;reflexivity)Site value H).
split;[|split].
2:{ rewrite Globals,FLOOKUP_UPDATE;destruct(decide _);[discriminate|exact J0]. }
2:{ intros a L Limit;exact(eq_trans(Keep a ltac:(lia))(W0 a L Limit)). }
apply(Yj8c start s t bo arr pl rows n bs cell value next Ms H Top).
+destruct Bounds;lia.
+intros _;exact Alv.
+exact KeyLo.
+rewrite Dom,(proj2 Men);symmetry;exact(proj2 Ms).
+rewrite Byte;change(be fin=be s);exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))).
+intros a _ Below _;exact(Keep a Below).
+intros name Member;rewrite Globals,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence.
+exact Catalog.
Qed.
Local Lemma through_request_decl(start:state 64 HostMemory.HostMemory)k sh expr q bo arr pl rows n bs cell lg0 m0 top:w2n bs+80<=w2n(YD bs) ->mapped start -> (forall s sys,reached QG.entry_call start q s ->reached q s sysbody sys ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->exists t,reached q s Ysl t/\reached Ysl t sysbody sys/\ low_kept_state start bo arr pl rows n bs cell lg0 m0 top t/\ Yj97 s t bo arr) ->forall s sys,reached QG.entry_call start(Dec k sh expr q)s ->reached(Dec k sh expr q)s sysbody sys ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->exists t,reached(Dec k sh expr q)s Ysl t/\reached Ysl t sysbody sys/\ low_kept_state start bo arr pl rows n bs cell lg0 m0 top t/\ Yj97 s t bo arr.
Proof.
intros KeyLo M Tail s sys At R Cat.
destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(part&u&Edge&Next)];[discriminate Bad|].
inversion Edge;subst.
destruct(Tail _ _(reached_child _ _ _ _ _ _ At Edge)Next(kept_state_frame start bo arr pl rows n bs cell lg0 m0 top KeyLo s(set_var k val s)(path_mapped _ _ _ _ M At)eq_refl Cat))as(t&To&Rest&Ct&Keep).
exists t;split;[|split;[exact Rest|split;[exact Ct|]]].
2: { intros cap C;apply Keep;exact(counted_same bo arr s(set_var k val s)cap eq_refl eq_refl eq_refl eq_refl C). }
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact To].
Qed.
Theorem request_deposit_low(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell lg0 m0 top:top<=w2n bo ->w2n bs+80<=w2n(YD bs) ->base_addr start=n2w sourceBase ->mapped start ->reached QG.entry_call start Yg4 s ->reached Yg4 s sysbody sys ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->exists t,reached Yg4 s Ysl t/\reached Ysl t sysbody sys/\ low_kept_state start bo arr pl rows n bs cell lg0 m0 top t/\ Yj97 s t bo arr.
Proof.
intros TopBo KeyLo B M;revert s sys.
do 3(apply through_request_decl;[exact KeyLo|exact M|]).
intros s sys;apply(deposit_path_low start s sys bo arr pl rows n bs cell lg0 m0 top TopBo KeyLo B M).
Qed.
Section RequestSuffix.
Local Abbreviation F:=HostMemory.HostMemory.
Context(start:state 64 F)(lower:N)(bo arr pl rows n bs cell lg0:word 64)(m0:word 64 ->word_lab 64)(top:N).
Hypothesis TopBo:top<=w2n bo.
Local Definition catalog(s:state 64 F):= (low_kept_state start bo arr pl rows n bs cell lg0 m0 top s).
Hypothesis KeyLo:w2n bs+80<=w2n(YD bs).
Hypothesis BlockLow:w2n(YD bs)<=w2n bo.
Hypothesis Base:base_addr start=n2w sourceBase.
Local Abbreviation counted s cap:=(Ysi s bo arr cap).
Local Definition inv(s:state 64 F)cap:=forall t:state 64 F,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->counted t cap/\catalog t.
Local Lemma use_inv s cap:inv s cap ->counted s cap/\catalog s.
Proof. intro I;exact(I s eq_refl eq_refl eq_refl eq_refl). Qed.
Local Lemma put_inv s cap:mapped s ->counted s cap ->catalog s ->inv s cap.
Proof.
intros M Count Cat t W G A B;assert(M0:mapped s)by exact M;split;[exact(counted_same bo arr s t cap W G A B Count)|].
destruct Cat as(Cat&J0&W0);split;[|split;[now rewrite G|intros a L E;rewrite W;exact(W0 a L E)]].
pose proof Cat as(((_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_) &_) &_).
destruct Journal as(h&key&log&owner&tab&H&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H';unfold Yn in H,H';rewrite H' in H,Alloc;injection Alloc as<-.
refine(Yj8c start s t bo arr pl rows n bs cell hp hp M H' ltac:(unfold Yn;now rewrite G) (conj(N.le_refl _)(proj2 Range)) (fun A=>A)KeyLo A B _ _ Cat).
- intros a _ _ _;now rewrite W.
- intros nm _;now rewrite G.
Qed.
Theorem request_suffix_low:mapped start ->w2n pl+64<=w2n bo -> (forall s sys,reached QG.entry_call start checked_body s ->reached checked_body s sysbody sys ->lower<=clock sys ->catalog s ->catalog sys) -> (forall cap s t rv,cap<=4 ->reached QG.entry_call start checked_body s ->evaluate(checked_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->counted s cap ->catalog s ->counted t cap/\catalog t) ->forall s sys,reached QG.entry_call start Ysl s ->reached Ysl s sysbody sys ->lower<=clock sys ->counted s 0 ->catalog s ->catalog sys.
Proof.
intros M Earlier Inside Returned.
assert(Stable:forall s t cap,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->inv s cap ->inv t cap).
{ intros s t cap W G A B I z Wz Gz Az Bz;apply I;congruence. }
assert(Checked:forall cap key args q,cap<=4 ->YhQp start lower inv catalog cap q ->YhQp start lower inv catalog cap(DecCall key One(strlit "process_checked_system_transaction")args q)).
{ intros cap key args q Bound Tail.
apply(YhQr start lower inv Stable M catalog _ _ _ _ _ _[(strlit "target",One)]checked_body One).
- vm_compute;reflexivity.
- intros s sys At Reach Cut I;exact(Inside s sys At Reach Cut(proj2(use_inv s cap I))).
- intros s ls sh t rv e _ _ At Run Cut I;destruct(use_inv e cap I)as(C&V).
destruct(Returned cap e t rv Bound At Run Cut C V)as(Ct&Vt).
exact(put_inv t cap(YI _ _ _ _ Run(path_mapped _ _ _ _ M At))Ct Vt).
- exact Tail. }
assert(Guard:forall cap g args,cap<8 ->YhQo start lower inv cap(cap+1)(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)).
{ intros cap g args Bound s t At Run Cut I;destruct(use_inv s cap I)as(C&V).
pose proof(path_mapped _ _ _ _ M At)as Ms;apply(put_inv t(cap+1)(YI _ _ _ _ Run Ms)).
- exact(YhQB s t bo arr cap g args Ms Bound C Run).
- exact(QdE4.guarded_append_kept start bo arr pl rows n bs cell lg0 m0 top KeyLo BlockLow Earlier TopBo s t cap g args Ms Bound C(Yj96 start s(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)M Base ltac:(vm_compute;reflexivity)At)V Run). }
assert(Tail:YhQp start lower inv catalog 0 Ysl).
{ repeat first[eapply(YhQq start lower inv M catalog);[discriminate|reflexivity|apply Guard;lia|] |apply Checked;[lia|]].
apply(YhQs start lower inv M catalog);reflexivity. }
intros s sys At Reach Cut C V;exact(Tail s sys At Reach Cut(put_inv s 0(path_mapped _ _ _ _ M At)C V)).
Qed.
End RequestSuffix.
Theorem request_body_low(start s sys:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs cell lg0 m0 top:top<=w2n bo ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)<=w2n bo ->base_addr start=n2w sourceBase ->mapped start ->w2n pl+64<=w2n bo -> (forall e dest,reached QG.entry_call start checked_body e ->reached checked_body e sysbody dest ->lower<=clock dest ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top e ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top dest) -> (forall cap e t rv,cap<=4 ->reached QG.entry_call start checked_body e ->evaluate(checked_body,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ysi e bo arr cap ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top e ->Ysi t bo arr cap/\low_kept_state start bo arr pl rows n bs cell lg0 m0 top t) ->reached QG.entry_call start Yg4 s ->reached Yg4 s sysbody sys ->lower<=clock sys ->Ysi s bo arr 0 ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top s ->low_kept_state start bo arr pl rows n bs cell lg0 m0 top sys.
Proof.
intros TopBo KeyLo BlockLow Base M Pl Inside Ret At Reach Cut C V.
destruct(request_deposit_low start s sys bo arr pl rows n bs cell lg0 m0 top TopBo KeyLo Base M At Reach V)as(t&To&Rest&Cat&Count).
exact(request_suffix_low start lower bo arr pl rows n bs cell lg0 m0 top TopBo KeyLo BlockLow Base M Pl Inside Ret t sys(reached_trans _ _ _ _ _ _ At To)Rest Cut(Count 0 C)Cat).
Qed.
End QddW.
Module QddX.
Import QfA Qeg QaN Qc4 ProtectedGlobal QgK QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8 QQE.
Import Qay Qai.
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
Import QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ Qev.
Import alignment.
Import extra.
Import option.
Import Qat QtL.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
Import QYx QY3.
Import QZk.
Import QPI QZu QZJ QUI Qvt QqP QbX Qac QaJ QeS Qev Qdr Qab Qdz QeO QdT QaP QT QU Qma QQ Qc0 QJ QN QEx Qau Qiq QaE QZ Qat QG QY Qa7 Qai QaT QsG QqC Quo.
Import HostMemory.
Import QtL QPI QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC.
Import Qc3S Qdr Qc3U.
Import QaYo QqP Qc3Q QaZU QhZ QaY7 Qev Qc3R.
Import QN QT QJ QaN ProtectedGlobal.
Import QQ QY QgK Qah QaT QG Qaw QU Qac QaX Qb2 QeS QdT QeO Qab Qdz Qc0 QaJ Qai QaYU QaNV QaYm Qma Qc3C Qc39 Qc3E Qc3D Qc3G Qc3I Qc3W QZ Qke Qc4 Q6D Qc3d Qp8 Qc3V QaE QQ1 QPS Qcq9 Qrv.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yrc sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Import Qk4 Qc3X Q6D Qp8 QaE QwK Qc3d Qh6 QcvM QXm QcqA QPS Qcq9 QcU QAy QdE1 QdE2 QdDy Qsb.
Import QdE4 QddW.
Theorem reached_request_low input ctxt s0 k high b s t bo arr pl rows n bs cell log top:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->YjMM start(high+1) ->YkX start bo pl bs cell ->reached QG.entry_call start YaO b ->reached YaO b Yg4 s ->reached Yg4 s sysbody t ->high+1<=clock t ->top<=w2n bs ->Yk3i start top ->Yj s bo 64=panSem.Word(n2w 0) ->Ynq start s bo arr pl rows n bs cell ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ynq start t bo arr pl rows n bs cell/\ forall a,Qsb.Ydj start a ->w2n a+24<=top ->memory t a=memory s a.
Proof.
intros D start U0 P0 Seeds Inputs Places Rb0 Path Run Cut TopBs TopReady Zero State Log.
pose proof(YjMN input ctxt s0 k high D U0 P0 Seeds Inputs)as Systems.
pose proof Places as(b1&Rb&Pl&Ws&Bs&Sw&Low&SpPl&KeyLo&BoLo).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(Yfl start b b1(proj1 M)Rb0 Rb)as<-.
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
pose proof(reached_trans _ _ _ _ _ _ Rb Path)as At.
assert(Tb:high+1<=clock b)by(pose proof(Yay _ _ _ _ Path);pose proof(Yay _ _ _ _ Run);lia).
destruct(YnR input ctxt s0 k b(high+1)D U P Tb Rb)as(pl0&_&_&_&_&Order&_&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
pose proof(proj1(proj1 State))as Cat.
assert(Geo:w2n(YD bs)+64<=w2n log/\w2n log+YP<=w2n bo/\w2n pl+64<=w2n bs).
{ pose proof Cat as((Bs1&_&PlB&_) & (idx&h&key&j&block&tab&_&Sk&J1&_&_&K1&K2&_) &_).
destruct(request_output_ancestor start s(proj1 M)At)as(out&Out&Site).
destruct(YoU input ctxt s0 k out Yg4 s D Out Site)as(bs0&Bs0&Ad).
rewrite Bs1 in Bs0;injection Bs0 as<-;rewrite Ad in Sk;injection Sk as<-.
rewrite Log in J1;injection J1 as<-;exact(conj K1(conj K2 PlB)). }
destruct Geo as(G1&G2&G3).
pose(m0:=memory s).
assert(Ks:low_kept_state start bo arr pl rows n bs cell log m0 top s)by exact(conj State(conj Log(fun a _ _=>eq_refl))).
assert(Ext:forall e,reached QG.entry_call start checked_body e ->ext_keeps_state start bo arr pl rows n bs cell log m0 top e(high+1)).
{ intros e AtC x y w Direct Visit RunX CutX(Sx&Jx&Wx).
destruct(YUI start e checked_body(proj1 M)eq_refl eq_refl AtC)as(out&Out&Site).
destruct(Yj8z input ctxt s0 k out e x y(high+1)w bo arr pl rows n bs cell D Out Site U P SpPl Order Low KeyLo Direct Visit RunX CutX Sx)as(Sy&Ly).
split;[|exact Ly].
pose proof(path_mapped _ _ _ _ M AtC)as Me.
split;[exact Sy|split].
+destruct Direct as(mid&ls&rt&Fresh&Ent& ->).
refine(eq_trans(journal_run(Yh guestFn_ext_code_of)_ y _ _ ltac:(vm_compute;reflexivity)RunX)_).
*exact(proj1(path_mapped _ _ _ _ Me Visit)).
*change(FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
rewrite(journal_run Qc0.fresh_tx_call e mid _(proj1 Me)ltac:(vm_compute;reflexivity)Fresh);exact Jx.
+destruct(YhQy start e x(high+1)bo arr pl rows n bs cell M Base U P ltac:(pose proof(evaluate_clock _ _ _ _ RunX);pose proof(Yay _ _ _ _ Visit);lia)AtC Direct(proj1(proj1 Sx))Low)as(tx&lg&buf&dir&floor&target&_&_&_&_&_&_&Tg&_).
destruct(Yj8y start e target M Base AtC Tg)as(Al&Nibs).
destruct(Nibs _ _ Visit)as(nib&Nib&Lown).
intros a L H;refine(eq_trans(checked_ext_keeps_low input ctxt s0 k out e x y(high+1)w bo arr pl rows n bs cell nib target log top D Out Site U P Low KeyLo Tg Nib Lown Al Direct Visit RunX CutX Sx Jx TopBs a L H)(Wx a L H)).
}
refine((fun V:low_kept_state start bo arr pl rows n bs cell log m0 top t=>conj(proj1 V)(proj2(proj2 V)))_).
refine(request_body_low start s t(high+1)bo arr pl rows n bs cell log m0 top ltac:(lia)KeyLo ltac:(lia)Base M ltac:(lia)_ _ At Run Cut(YhR8 s bo arr pl rows n bs cell(n2w 0)Cat Zero)Ks).
- intros e dest AtC PathC T C;exact(checked_prefix_kept start bo arr pl rows n bs cell log m0 top KeyLo e dest(high+1)M Base U P(Ext e AtC)AtC PathC T C).
- intros cap e f rv Small AtC RunC CutC Ce Ke.
refine(low_checked_return_kept input ctxt s0 k e f(high+1)rv bo arr pl rows n bs cell log m0 top cap D KeyLo AtC RunC CutC U P(Ext e AtC)_ Ce Ke).
intros q g w Vq Eq Tq Cq(Sq&Jq&Wq).
pose proof(reached_trans _ _ _ _ _ _ AtC Vq)as Rq.
destruct(Systems bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq)as(Early&Join&Mark&Link&Refresh&Passed).
destruct(Yj8h input ctxt s0 k b q g w(high+1)bs pl rows n bo arr cell D U P Rb Pl Rq Eq Tq ltac:(lia)Low KeyLo Early Join Mark Link(proj1(proj1 Sq))Refresh Passed(proj2(proj2 Sq)))as(Sg&Gf).
destruct(Inputs bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq)as(_&Operand).
split;[|split;[exact Sg|split]].
+destruct Cq as(idx&Bound&Out);exists idx;split;[exact Bound|].
exact(YO7 g bo arr pl rows n bs cell idx(proj1(proj1 Sg))(eq_trans Gf(YedO q bo arr idx Out))).
+rewrite(journal_run sysbody q g _(proj1(path_mapped _ _ _ _ M Rq))ltac:(vm_compute;reflexivity)Eq);exact Jq.
+intros a L H;exact(eq_trans(system_call_keeps_low input ctxt s0 k high D U0 P0 Seeds Inputs bo arr pl rows n bs cell q g w Places Rq Eq Tq Sq top TopBs TopReady a L H)(Wq a L H)).
Qed.
End QddX.
Module QddY.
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
Import Qb2 QT Qai QJ QY QN QG Qk4.
Import words.
Import Qai5 Qk4 Qbs QaI Qay Qai.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Import QG Qak QQ QY Qgj QaX Qaq Qac Qah QaT Qbo QeS QgU QaJ Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qab Qau Qfq Qa7 QbJ Qr3 Qfp Qfx Qao.
Import Qet.
Import option.
Import QbY QaP Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import QaRg QaRl QaYL Qabx.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QaJ QN1 QKQ Qat Qav Qau Qay Qbs Qai QN QT QJ QG QQ QY QaX Qac Qah QaT Qab QbJ Qr3.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QaX.
Import Qay QaJ QN1 Qb0z QQ QaI Qfx Qac QJ Qab Qfp QY QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau Qay Qbs QhK QcYT QcYU QT Qah QQ QaI Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ Qk4 Qdz.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
Import QwG Qxp QhK.
Import Qng.
Import Qay.
Import QbE7 QbB3 QbB0 QbB2.
Import Qjd SiteTracker.
Import Qdu Q9b QbQi QPW.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import QbO.
Import QDw Qwf QPa.
Import Qj5.
Import QAD Q5S.
Import Qss Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qak Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qbo Qah Qke Qaq QBE Qsu Qy8 QaJ Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qav QIH QJd QG QdT Qb2 QaI QT Qao QN QQ QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ QY Qai Qet QRx.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX QaJ Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 QRs QbRT Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qai Qof QUp Qhi Qhl Qj0 QBb Qah Qfp QTO Qf1 QbJ Qbo QqB Qha Qa7 Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQb Q8M Qay Qji QaT Qj6 Qdu QpX QRT QyY Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY Qav PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaR Qab Qak.
Import Qao FrameIterationWork.
Import QY Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK Qac Qaq.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl QaJ Qbo Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq Qay QKk QEz Qdr QDu QK5 QaN Qgj QeS QgU Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE Qr3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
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
Import QaP QRs QiV Qav.
Import Qeg.
Import Q73 QbRb Qac Qah.
Import QO2 QPC Qof Qaq Qsu QbJ Qak QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ Qai QY QN Qht QG.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj Qak QqA Qht QaJ Qay QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QY QkI Qab Qac QgA QfJ QmF Qa3 Qbr QaR Qkn Qah QQ Qai Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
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
Import Qss Qg1 Qsd Qht QoW Qmo QSD.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qpz QqM QhE QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q6D Q8A.
Import QcHx Qay Qk4 QiG Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal Qgj QaX Qaq QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah.
Import QYx QY3.
Import QZk.
Import QZu QZJ QUI Qvt Qak Qac QaJ QeS Qev Qdr Qab Qbo Qdz QaP QT QQ QJ QN QEx Qau Qiq Qat QG QY Qai QaT Qav Quo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI QwK QXm QPS QcqA Qtm Qrv Q9h Qh6 QSE QeO QdT QbX QqP Qma QTp.
Import QQ1 QcqF QG QJ QN QT QQ Qac QY Qah Qbo Qai QaJ Qak Qdz QbX QqP Qma Qvt QCW QeS Qav QwK QiG QcqB QcqC.
Import QCW Qvt Q0r Qcq8 QcvF QcvH QctR QcU QdDg QdDh QdDi Qdr QqC QJ QaJ Qai QQ QG QN QT Qac Qev.
Import Qcpo Qsf QcvA QPS QcqA.
Import QcvM Qab Qa7 QaT Qau QdDw.
Import QiG QcqD QwK QcqB Qb2 QeO QfA ProtectedGlobal.
Import Qc3d Qc3Q.
Import SiteTracker Qrv QXm QqP.
Import QzZ Qtm Qh6 QTp Qk4 QdDz QdDc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QdbK QddV QddX QddQ QdcX QdE4 SiteTracker QdDc.
Local Abbreviation Yg4:=(Yh guestFn_process_general_purpose_requests).
Lemma count_request_entry_frame(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:w2n bs+80<=w2n(YD bs) ->mapped s ->reached request_site s sysbody sys ->count_state start s bo arr pl rows n bs cell ->exists en,reached request_site s Yg4 en/\reached Yg4 en sysbody sys/\count_state start en bo arr pl rows n bs cell/\memory en=memory s.
Proof.
intros KeyLo M R(Cat&Z);destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(p&u&E&Next)];[discriminate Bad|].
change request_site with(Seq YvK YuW)in E;inversion E;subst.
- destruct(Ya4 _ _ _ _ Next)as[(Bad&_)|(q&v&In&Rest)];[discriminate Bad|].
unfold YvK in In;inversion In;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "process_general_purpose_requests")=Some([],(Yg4,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact In]|].
split;[exact Rest|split;[split;[|exact Z]|reflexivity]].
exact(Yj8i start u(set_locals ls(dec_clock u))bo arr pl rows n bs cell KeyLo M eq_refl Cat).
- pose proof(YaS _ _(proj1 header_excludes_system)YuW _ _ _(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ s)E)))eq_refl Next)as Bad;discriminate Bad.
Qed.
Lemma request_system_db input ctxt s0 k high b w sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->YjMM start(high+1) ->Yfx start(high+1) ->beacon_low_words start(high+1) ->transaction_low_words start(high+1) ->reached QG.entry_call start YaO b ->lreach YaO b request_site w ->reached request_site w sysbody sys ->high+1<=clock sys ->code_db start sys.
Proof.
intros D start U0 P0 Seeds Inputs Txs BeaconLow TxLow Rb L Path Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Tc:high+1<=clock w)by(pose proof(Yay _ _ _ _ Path);lia).
assert(L0:lreach YaO b YvK w)by(eapply lrs;[exact L|apply l_seql]).
assert(Here:YN YvK(strlit "process_general_purpose_requests")[])by(split;reflexivity).
destruct(QddV.request_entry_low input ctxt s0 k high D U0 P0 Seeds Txs BeaconLow TxLow b YvK w _[]Rb L0 Here Tc ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity))as(Entered&x&bo&arr&pl&rows&n&bs&cell& (_&Places&_) &Rw& (Cw&LowW) &Lw).
assert(w=x)as ->.
{ change request_site with(Seq YvK YuW)in Lw.
destruct(lreach_seq _ _ _ _ _ _ _ Lw Here)as[A|(t&_&A)]; [exact(proj2(lreach_plain _ _ _ _ _ A))|pose proof(Yk37 _ _ _ _ _ _ A Here)as No;vm_compute in No;discriminate No]. }
pose proof Places as(b1&Rb1&_&Ws&Bsb&_&_&_&KeyLo&BlockLow).
pose proof(Yfl start b b1(proj1 M)Rb Rb1)as<-.
destruct(count_request_entry_frame start x sys bo arr pl rows n bs cell KeyLo(path_mapped _ _ _ _(path_mapped _ _ _ _ M Rb)Rw)Path Cw)as(en&Ren&Way& (Se&Ze) &Mem).
pose proof(proj1(proj1 Se))as(_& (i&h&key&log&o&tab&_&_&Log&_) &_).
destruct(QdbK.witness_room input ctxt s0 k high D U0 P0 b cell bs Rb Ws Bsb Entered)as(Room&Top).
destruct(reached_request_low input ctxt s0 k high b en sys bo arr pl rows n bs cell log(w2n cell+40)D U0 P0 Seeds Inputs Places Rb(reached_trans _ _ _ _ _ _ Rw Ren)Way Cut ltac:(lia)Top Ze Se Log)as(_&Keep).
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R Call Entry Time A0;exact(U0 p st f args bd ls sh Full R Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R Time X Y;exact(P0 tag st scratch frame R ltac:(lia)X Y). }
refine(system_code_from_low input ctxt s0 k b(high+1)sys cell D U P Rb(reached_trans _ _ _ _ _ _ Rw Path)Ws Entered _).
intros a Spot Le;rewrite(Keep a(proj1 Spot)ltac:(lia)),Mem;exact(LowW a Spot Le).
Qed.
End QddY.
Module QddZ.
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
Import Qb2 QT QJ QN QG.
Import words.
Import Qai5 Qbs QaI.
Import QN QT QJ QaN Qc4 ProtectedGlobal Qav.
Import QG Qak QQ Qgj QaX Qac QaT Qbo QeS QgU Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qab Qau Qfq Qa7 QbJ Qo4 Qr3 Qfp Qfx Qao.
Import Qet.
Import option.
Import QbY QaP Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import Qc0 QaRg QaRl QaYL Qabx.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QN1 QKQ Qat Qav Qau Qbs QN QT QJ QG QQ QaX Qac QaT Qab QbJ Qo4 Qr3.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QaX.
Import Qc0 Qo4 QN1 Qb0z QQ QaI Qfx Qac QJ Qab Qfp QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau Qbs QhK QcYT QcYU QT QQ QaI Qac QJ Qab QN QG.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ Qdz.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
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
Import Qss Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qak Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qbo Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qav QIH QJd QG QdT Qb2 QaI QT Qao QN QQ QuP QbY QiY Qab.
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
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 QRs QbRT QgG Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qof QUp Qhi Qhl Qj0 QBb Qfp QTO Qf1 QbJ Qbo Qo4 QqB Qha Qa7 Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQb Q8M Qji QaT Qj6 Qdu QpX QRT Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY Qav PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaR Qab Qak.
Import Qao FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK Qac.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl Qbo Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qc0 Qfq QKk QEz Qdr QDu QK5 QaN Qgj QeS QgU Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE Qr3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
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
Import QIe LinDom LinRel QGO.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV Qav.
Import Qeg.
Import Q73 QbRb Qac.
Import QO2 QPC Qof Qsu QbJ Qak QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ QN Qht QG.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj Qak QqA Qht QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 Qjv QkI Qab Qac QgA QfJ QmF QgG Qa3 Qbr QaR Qkn QQ Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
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
Import Qss Qg1 Qsd Qht QoW Qmo QSD.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qpz QqM QhE QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q6D Q8A.
Import QcHx QiG Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal Qgj QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import QYx QY3.
Import QZk.
Import QZu QZJ QUI Qvt Qak Qac QeS Qev Qdr Qab Qbo Qdz QaP QT QQ QJ QN QEx Qau Qiq Qat QG QaT Qav Quo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI QwK QXm QPS QcqA Qtm Qrv Q9h QSE QeO QLg QdT Qc0 QbX QqP Qma QTp.
Import QQ1 QcqF QG QJ QN QT QQ Qac Qbo Qak Qdz QbX QqP Qma Qc0 Qvt QCW QeS Qav QwK QiG QcqB QcqC.
Import Qc0 QCW Qvt Q0r Qcq8 QcvF QcvH QctR QcU QdDg QdDh QdDi Qdr QqC QJ QQ QG QN QT Qac Qev.
Import Qcpo Qsf QcvA QPS QcqA.
Import Qab Qa7 QaT Qau QdDw.
Import QiG QcqD QwK QcqB Qb2 QeO QfA ProtectedGlobal.
Import Qc3d Qc3Q.
Import SiteTracker Qrv QXm QqP.
Import QzZ Qtm QTp QdDz QdDc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import SiteTracker QeO Qdz Qma QqP.
Section Routes.
Context(b sys:state 64 HostMemory.HostMemory).
Local Abbreviation body0:=(Yh guestFn_process_unchecked_system_transaction).
Definition branches:=memory sys=memory b \/ (exists h,reached YaO b Yjo h/\ reached Yjo h body0 sys/\ memory sys=memory h) \/exists w,lreach YaO b request_site w/\reached request_site w body0 sys.
Definition locates(p:prog 64):=forall s,mapped s ->lreach YaO b p s ->reached p s body0 sys ->branches.
Lemma YlLt p q:Seq p q<>body0 ->excludes_site YII YWV p=true ->locates q ->locates(Seq p q).
Proof.
intros Diff No Continue s M L R.
destruct(YcvO s sys p q Diff No M R)as(t&Run&Rt&At).
exact(Continue t(path_mapped _ _ _ _ M At)(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Run))Rt).
Qed.
Lemma YlLu key sh e q:locates q ->locates(Dec key sh e q).
Proof.
intros Continue s M L R.
destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[discriminate Bad|].
inversion E;subst;apply(Continue(set_var key val s));[exact M|eapply lrs;[exact L|apply l_dec;[assumption|reflexivity]]|exact Rest].
Qed.
Lemma call_to args q: (forall s,lreach YaO b(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)q)s ->reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)q)s body0 sys ->memory sys=memory s ->branches) ->locates q ->locates(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)q).
Proof.
intros Here Continue s M L R.
destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[discriminate Bad|].
inversion E;subst.
- assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body0,One)))by(vm_compute;reflexivity).
destruct(Ya4 _ _ _ _ Rest)as[(Bad&_)|(part&z&CE&Body)];[discriminate Bad|].
inversion CE;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
apply(Here _ L R);lazymatch type of Body with reached _ ?en _ _=>rewrite<-(YctR en sys(proj1 M)Body);reflexivity end.
- apply(Continue t);[eapply path_mapped;[exact M|eapply reached_child;[apply reached_root|exact E]]|eapply lrs;[exact L|apply l_seqr;assumption]|exact Rest].
Qed.
Lemma YlLv:locates Yjo.
Proof.
change Yjo with(Seq YgE YhP).
destruct history_call_is_system as(args&A);rewrite A.
apply call_to.
- intros h L R W;right;left;exists h;change Yjo with(Seq YgE YhP);rewrite A;exact(conj(Yaa _ _ _ _ L)(conj R W)).
- change YhP with(Seq panLang.Skip(Seq Qc0.fresh_tx_call(Seq Yrv Yww))).
do 3(apply YlLt;[discriminate|reflexivity|]).
change Yww with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yen YfA))).
do 2 apply YlLu.
change YfA with(Seq YHF(Seq panLang.Skip(Seq YiG(Seq panLang.Skip request_site)))).
do 5(apply YlLt;[discriminate|reflexivity|]).
intros w _ L R;right;right;exists w;auto.
Qed.
Lemma YlLw:mapped b ->reached YaO b body0 sys ->branches.
Proof.
intros M R.
change YaO with(Seq YjN Yoh)in R.
rewrite(proj2 beacon_call_shape)in R.
destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[discriminate Bad|].
inversion E;subst.
- destruct(Ya4 _ _ _ _ Rest)as[(Bad&_)|(part&z&CE&Body)];[discriminate Bad|].
inversion CE;subst.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body0,One)))by(vm_compute;reflexivity).
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
left;lazymatch type of Body with reached _ ?en _ _=>rewrite<-(YctR en sys(proj1 M)Body);reflexivity end.
- assert(L:lreach YaO b Yoh t).
{ change YaO with(Seq YjN Yoh);rewrite(proj2 beacon_call_shape);eapply lrs;[apply lr0|apply l_seqr;assumption]. }
assert(H:locates Yoh).
{ rewrite(proj1 history_prefix_shape);apply YlLu;apply YlLt;[discriminate|exact(proj1(proj2 history_prefix_shape))|exact YlLv]. }
apply(H t);[eapply path_mapped;[exact M|eapply reached_child;[apply reached_root|exact E]]|exact L|exact Rest].
Qed.
End Routes.
End QddZ.
Module Qdda.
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
Import Qb2 QT Qai QJ QY QN QG Qk4.
Import words.
Import Qai5 Qk4 Qbs QaI Qai.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QG QQ QY Qgj QaX Qac Qah QaT QeS QgU QaJ Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qab Qau Qfq Qa7 QbJ Qr3 Qfp Qfx Qao.
Import Qet.
Import option.
Import QbY QaP Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Qgq.
Import ffi.
Import QaRg QaRl QaYL Qabx.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QaJ QN1 QKQ Qat Qau Qbs Qai QN QT QJ QG QQ QY QaX Qac Qah QaT Qab QbJ Qr3.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QaX.
Import QaJ QN1 Qb0z QQ QaI Qfx Qac QJ Qab Qfp QY QN Qbs.
Import Base.
Import Qat QaN Qfx Qfp Qau Qbs QhK QcYT QcYU QT Qah QQ QaI Qac Qai QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import QYQ QcoY QN1 Qdr QkZ Qk4 Qdz.
Import Qcef Qceg Qoi QjP QsD QpI Qsc Qpz Q8b Qtf QN3 QcfU QcfT QcfS QcfK QuX QcXu QcfX Qo7 QcfW QcfR QtA QcfP Qtz QcfO Qty QcfN Qtl QcTT QBi QA8 Qqx Qm9 Qat Qpe Q0K QlO QhE Qjw QcU Qj1 QcF Qfp Q0v Qo2 Qccv Qccs Qcct Qccu Qccx Qcfc Ql6.
Import QcWl Q7t Qgw QcX2 Qcfk Qcfj Qcfs Qcg0 Qcg7 QJw QcY9 Qpp Qpr QcYm Q75 Qmi Qpn QoM QiH Qjg QcZK QrH Qns QX6 Q8A.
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
Import Qss Qkh Qg1.
Import Q1p Qfx QZE QcK QFK Qxe Q8S.
Import Qer QdP Qp5.
Import Qr6 QEN Qcw QP5 Qzs Qn2.
Import QnV Qau Qa7.
Import QK1 QIs QCE.
Import Qbr.
Import Qac Qmo QuM Qjf QbX Qe7 QSX Qvv QyQ QaR QfC Qa3.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qah Qke QBE Qsu Qy8 QaJ Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QdT Qb2 QaI QT Qao QN QQ QuP QbY QiY Qab.
Import FrameIterationWork.
Import QJ QY Qai Qet QRx QvN.
Import Qbs QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import QgA QV5.
Import Qaqp QwG.
Import Qke QiV QaX QaJ Qgq.
Import QGW.
Import Q4O.
Import QyQ Qvv.
Import QPh Qnr.
Import QDw Qwf Qgi QtQ Q8C.
Import Qj5 QPR QE7 QTG.
Import Qzw QbOW Qbgd QbsK QbsZ.
Import Q2S QD2 QRs QbRT QgG Qsd Qbr QjP QoW QhE Qet QbF.
Import BBCopy.
Import Qau QfJ.
Import BBPc Q50 QT1 QW0.
Import Qxk.
Import Qai Qof QUp Qhi Qhl Qj0 QBb Qah Qfp QTO Qf1 QbJ QqB Qha Qa7 Qeg.
Import QbsM Qbge Q9c Qbiu QbRh QP5 Qa3 QcWq Qzs Qn2 Qbsa QbsN QcWr Qbgf QcQk QbO Qt4 QcQA Q7d QcQY QcQb Q8M QcQB Qji QaT Qj6 Qdu QpX QRT QyY Qat Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import QG QT QN QQ Qfx QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork.
Import QY Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK Qac.
Import QQ3.
Import QTG Qke.
Import RunInvCont.
Import Qc4 QKw Qhl QaJ Qgq QhK QIc QKG QKo QrT QDB QwG QDv QGM.
Import QCH LowCells QJn.
Import QJ9 QLd Qfq QKk QEz Qdr QDu QK5 QaN Qgj QeS QgU Qiy Qid QbX Qiu Qb2 Qev QhZ QiZ Qi1 QiR Qf3 QdT Qdz QeO Qa7 QK6 Qp8 QKu QK3 QLN QMB QNe QNf QMM QNq QNG QhC QLr Qf1 Qva QBE Qy8 QBf QBF QCt QNk QNE Qr3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import QAA QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq Qkq.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QRp QRT QcK Qdu Qbs.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR SiteTracker QbR1 ProtectedGlobal.
Import QaP QRs QiV.
Import Qeg.
Import Q73 QbRb Qac Qah.
Import QO2 QPC Qof Qsu QbJ QBm.
Import Qr6 Qj5 QUU QEN Qada Qab Qer QaX QT Qom QaMh Qzs QQ QCy Qcw QAm QbLX QcZO QbF Qt4 Qao QtQ.
Import Qgi FrameIterationWork Qa5 Qbr QaR QaI QJ Qa3.
Import QpN Q2S QAZ Qai QY QN Qht QG.
Import Qjd Qjt QoS Qng Qo6 QbO QnL QjS Qob Qoj QqA Qht QaJ QT.
Import Qat QG QN QaI QJ.
Import FrameIterationWork.
Import Qa5 QY Qjv QkI Qab Qac QgA QfJ QmF QgG Qa3 Qbr QaR Qkn Qah QQ Qai Qh0.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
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
Import Qss Qg1 Qsd Qht QoW Qmo QSD.
Import Qco0 Qco1 QtF Qco3 Qco4.
Import QcXN.
Import FrameIterationWork Qa5 QaR QrV QiH Qpg Qsg Qj1.
Import Qrc Qqv Qo7 Qpz QcQ8 QqM QcR0 QhE QbF Qa3 QBo Qtg QcU Q0K QlO Qo2 QcSL Q0v Qoi Qjw QcTv QqO Qcw Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QpI Qr5 Qpe Qh0 Qbr QoM Qpn QpN QsI QjP Qjg Qtd Qs9 Qth QrX QrO QrM QrN Qgw QcF Q6D Q8A.
Import QcHx Qk4 QiG Qcpa.
Import QfA Qeg QaN Qc4 ProtectedGlobal Qgj QaX QgU Qiy Qid Qiu Qb2 QhZ QiZ Qi1 QiR Qf3 Qfq Qbb Qmi QBq QkZ QhS Qms Qhi Qgq Qj0 Qh8.
Import Qah.
Import QYx QY3.
Import QZk.
Import QZu QZJ QUI Qvt Qac QaJ QeS Qev Qdr Qab Qdz QaP QT QQ QJ QN QEx Qau Qiq Qat QG QY Qai QaT Quo QtL QPI QXl QZD QU1 QQE QE3 QWL Q1r Q1N QzZ QsG Q1T Qa7 QqC QQ1 Qchd Qns Qqx QJw Qm9 QaI QwK QXm QPS QcqA Qtm Qrv Q9h Qh6 QSE QeO QdT QMV QbX QqP Qma QTp.
Import QQ1 QcqF QG QJ QN QT QQ Qac QY Qah Qai QaJ Qdz QbX QqP Qma Qvt QCW QeS QwK QiG QcqB QcqC.
Import QCW Qvt Q0r Qcq8 QcvF QcvH QctR QcU QdDg QdDh QdDi Qdr QqC QJ QaJ Qai QQ QG QN QT Qac Qev.
Import Qcpo Qsf QcvA QPS QcqA.
Import Qab Qa7 QaT Qau QdDw.
Import QiG QcqD QwK QcqB Qb2 QeO QfA ProtectedGlobal.
Import Qc3d Qc3Q.
Import SiteTracker Qrv QXm QqP.
Import QzZ Qtm Qh6 QTp Qk4 QdDx QdDz QdDc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import Qdcj QcU QMV QdcX QdbK QddQ QdbL QddY QddZ QdDx.
Theorem system_database input ctxt s0 k high b sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->Yfx start(high+1) ->transaction_low_words start(high+1) ->reached QG.entry_call start YaO b ->reached YaO b sysbody sys ->high+1<=clock sys ->code_db start sys.
Proof.
intros D start U0 P0 Seeds Txs TxLow B R Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(U:YC QG.entry_call start(high+1)).
{ intros p st f args bd ls sh Full R0 Call Entry T A0;exact(U0 p st f args bd ls sh Full R0 Call Entry ltac:(lia)A0). }
assert(P:YB QG.entry_call start(high+1)).
{ intros tag st scratch frame R0 T X Y;exact(P0 tag st scratch frame R0 ltac:(lia)X Y). }
destruct(YlLO input ctxt s0 k b sys(high+1)D U P B R Time)as(cell&bs&lo&hi&_&Ws&_).
pose proof(beacon_low_words_hold input ctxt s0 k high D U0 P0 Seeds)as Beacon.
destruct(YlLw b sys(path_mapped _ _ _ _ M B)R)as[Same|[(h&Bh&Hs&W)|(w&L&Path)]].
- refine(system_code_from_low input ctxt s0 k b(high+1)sys cell D U P B R Ws(ex_intro _ sys(conj R Time))_).
intros a _ _;now rewrite Same.
- pose proof(reached_trans _ _ _ _ _ _ B Bh)as Rh.
assert(Rc:reached QG.entry_call start YgE h).
{ refine(reached_trans _ _ _ _ _ _ Rh _);change(reached(Seq YgE YhP)h YgE h).
eapply reached_child;[apply reached_root|apply seq_left_run]. }
destruct(YZl start h M Rc)as(b1&ret&B1&Run&_&FrameH&Th&_).
pose proof(Yfl start b b1(proj1 M)B B1)as<-.
assert(TH:high+1<=clock h)by(pose proof(Yay _ _ _ _ Hs);lia).
destruct(QdbK.beacon_return input ctxt s0 k high D Beacon b ret cell B Ws Run ltac:(lia))as(Entered&Keep).
refine(system_code_from_low input ctxt s0 k b(high+1)sys cell D U P B R Ws Entered _).
intros a Spot Le;rewrite W,<-(Keep a Spot Le);exact(f_equal(fun z:state 64 HostMemory.HostMemory=>memory z a)FrameH).
- exact(request_system_db input ctxt s0 k high b w sys D U0 P0 Seeds(Yk3g input ctxt s0 k high D U0 P0 Seeds)Txs Beacon TxLow B L Path Time).
Qed.
End Qdda.
Module Qddb.
Import Qdr Qmi QcCq QcoU QcoV Qbs QaI Qay Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QG Qaj Qam QY Qby Qgj QgK QaX.
Import SourceSemantics.
Import Qac QaT.
Import lemmas.
Import Qaw QZ Qan QgU QaJ QbX Qb2 QdT Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qr3 Qsa Qfp Qfx QhF QaG Qao.
Import QVx Qee Qet.
Import extra.
Import option.
Import QbY QaP Qcb Qat QtL.
Import SiteTracker QaM QaH.
Import asm.
Import list.
Import alist.
Import QcK.
Import QhK Qa3 Qa6 Qbb Qhi.
Import Qb6 QcH.
Import QfC Qgv Qf1 QBb Qvv.
Import QTO Q6D Qaa QaM QaH Qam QcCq QcoI QhF QVx QYF Qgq.
Import ffi.
Import Qva Qke.
Import QhC QtE QnV.
Import QhS Qeg Qms.
Import Qj0 Qh8.
Import QaJ QN1 QKQ.
Import words alignment.
Import SourceSemantics Parameters.
Import Qat QZ Qcb Qby QeF Qau Qay Qbs QN QT QJ QU QG QY QaX Qac QaT Qaw Qan Qab QbJ Qr3 Qsa.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG QbJ QU QaX.
Import Qay QaJ QN1 QZY Qb0z QZ QaI Qfx Qac QJ Qab Qaj Qfp QY QN Qbs.
Import Base.
Import Qaw Qat QZ Qan QaN Qfx Qfp Qau Qay QU QaH Qam QaM QhF Qbs QhK QVx QcYT QcYU QT Qaa QaG QaI Qac Qee QJ Qab QY QN QG.
Import HostMemory.
Import pan_commonProps.
Import Qat QZ QaG Qee Qau QhK Qab QN QT QJ QaI QG Qaj QYQ QcoY Q6D Qaa QaM QaH Qam QcoI QhF QVx QYF QN1 Qb2 Qao QcCq Qcoi Qkm Qcoj.
Import panSem.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition system_entry_ready(start sys:state 64 HostMemory.HostMemory):=exists bo arr pl rows n bs cell,YbR sys bo arr pl rows n bs cell/\YdQ start sys bs arr/\ w2n bs+80<=w2n(YD bs) /\w2n cell+8<=w2n bs/\ (forall b pl0,reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl0 ->pl0=pl).
  Import Qaa.
Import QhF QhC QtE QnV QY.
Import QaJ Qby Qac.
Import finite_map alist.
Import QN QT QJ QaI QG Qaj.
Import asm.
Import QU QhK QaN QaX QZ Qa3 Qa6 Qaj Qam Qbb QbJ QaM QaH Qaa.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Qmo.
Import QaMx QT QN Qaw QcH Qb6 Qa5.
Import QY QJ QaI Qer Qa3.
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
Import QyQ Qam QZ QN QT QU.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import Qaa Qaj Qab QaI QG.
Import SourceSemantics.
Import QaH QbJ.
Import list.
Import Parameters.
Import QG Qfp Qao QaI.
Import QhK QaM QaH Qdu QY Qy8 Qby QcT8 Qac Qa3 Qee QcH Qb6 Qaw QU Qfg QcoG QcTC QcoH.
Open Scope N_scope.
Import ListNotations.
Import Qcy8 QaX QI3.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qdaq QcO Qdq Qfe Qb6 QcH QbV.
Import QdbI QdbJ QddD QdcW QddE QddG QddF QdDz QddH QddK QddM QddN QYQ QcyF Qfe QdFc QdBM QdBb QddO Qkm Qfp QaI QcU QddR QddT QddU Qdda Qdcl QdI4 QcpZ QAy QdbK QTv.
Theorem first_heads_database:first_heads_code.
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _ YcE(Yae _ _ YeR process_database)))).
intros input ctxt s0 k(D&Facts& ((Transfer&Meter) &Runs&_) &Db)start head At Time Open.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yab _ _ _ D)as Base.
destruct(Ygb start M Base(Ygc start(proj1 M)Sites))as(U0&P0).
destruct(Ycn QG.entry_call start 0 U0 P0)as(U1&P1).
destruct(Ycn QG.entry_call start(0+1)U1 P1)as(U&P).
destruct(Meter 0 U1 P1)as(((_&_&Later) &Cuts) &_).
destruct(Cuts(N.le_0_l _))as((Seeds& (Systems&Txs&Rest&_) &_) &_).
assert(Seeds2:YbO start(1+1))by(intros high H;apply Seeds;lia).
pose proof(Yay _ _ _ _ At)as Tk;change(clock head<=k)in Tk.
destruct(Meter 1 U P)as(((Prior&_) &Cuts2) &_).
destruct(Cuts2 ltac:(change(1<=k);lia))as(_&Setters&Auth&_).
destruct(YlLq start head(proj1 M)At)as(x&y&Rx&Run&Eq&XH&Tx&Ty).
destruct(Yj1g input ctxt s0 k x 2 D U P Rx)as(p&s&o&child&t&msg&Rp&Prep&Txs0& (z&Store&Same& (snap&Snap)) &Ro&Msg&Ep&Cases).
destruct Cases as[C|[I|(sc&Rc&Mc&Tpc&ScP&Lay)]].
- exact(created_launch_database input ctxt s0 k 1 x y p head msg D U P Seeds2 Systems Txs Rest Setters Auth(Transfer 2 U P)At Rx Run Eq ltac:(lia)Time C XH Db).
- exact(ordinary_launch_database input ctxt s0 k 1 x y p head msg D U P Seeds2 Systems Txs Rest Setters Auth(Transfer 2 U P)At Rx Run Eq ltac:(lia)Time I XH Db).
- set(lower:=2:N).
assert(L:lower<=clock head)by exact Time.
clear Base.
destruct(Runs 0(N.le_0_l _)U1 P1)as(_&Work0).
destruct(Runs 1 ltac:(change(1<=k);lia)U P)as(Returns&_).
pose proof(Qdcl.LowTransactionHold.transaction_low_words_hold input ctxt s0 k 1 D U P Seeds2 Prior Returns Work0)as TxLow.
pose proof(evaluate_clock _ _ _ _ Prep)as Tsp.
destruct(YecS input ctxt s0 k sc lower D Rc ltac:(lia)U P)as(sys&ready&Rs&Rr&Fr&_).
pose proof(reached_trans _ _ _ _ _ _ Rr(YdG _ _ _ _ _ Fr))as Rsc.
pose proof(reached_trans _ _ _ _ _ _ Rsc ScP)as Child.
pose proof(Yay _ _ _ _ Child)as Tps.
destruct(YkJ6 input ctxt s0 k 1 sys D U P Systems Txs Rs ltac:(lia))as(bo&arr&pl&rows&n&bs&cell&Cat&Cache&Lo&CellFit&Paid).
destruct(Yj5y input ctxt s0 k sys lower D U P Rs ltac:(lia))as(b&first0&B&F0&Frame0&_&Cases0).
assert(Bsys:reached YaO b(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct Cases0 as[<-|(rv&mid&t0&_&_&_&Tail&Path)];[exact F0|].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);exact(reached_trans _ _ _ _ _ _ Tail Path). }
pose proof(Yay _ _ _ _ Bsys)as Tbs.
destruct(YnR input ctxt s0 k b lower D U P ltac:(lia)B)as(pl0&_&_&_&_&_&_&Pl0&_).
pose proof(Paid b pl0 B Pl0)as ->.
pose proof(system_database input ctxt s0 k 1 b sys D U1 P1 Seeds Txs TxLow B Bsys ltac:(lia))as Ds.
assert(Tt:lower<=clock t)by(rewrite Ep in Tsp;change(clock s<=clock t)in Tsp;lia).
destruct(Lay sys Rs Rsc ltac:(lia)Tt bs pl rows n bo arr cell Cat Cache Lo)as(fence&first&te&tab&ak&Facts&TabLow&TabGap&Layout&_&Link&Handle&Links&tx&log&buf&EndTx&J&KB&world&item&Work&Origin&Cached&Pl&Gap&Group&Gaps&Prefix&KeepP&To24&Packet&FirstEq&TsSc&Rollback&LinksOpen).
pose proof(proj1(proj1 Cat))as Bs.
pose proof(proj1 Work)as Low.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab0&_&_&_&_&Eq0&End&_).
unfold Yj in Slot;rewrite Eq0 in Slot;injection Slot as ->.
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low).
pose proof(YlLs input ctxt s0 k sys p s z x snap lower child bs pl rows n bo arr tx log buf msg te fence first world item(n2w 0)D Rs Child U P Prep ltac:(lia)Store Same Snap Rx Layout Link(proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts)))))Handle Group(conj Lo EndTx)ltac:(lia)Bs Work Cached Pl(fun b len Seg=>proj1(Gap b len Seg)) (Prefix(n2w 0)ltac:(change(0+32<=w2n world);unfold sourceBase in Base;lia)))as KeepLow.
destruct(Ycn QG.entry_call start 2 U P)as(Ua&Pa).
assert(ActiveQuiet:YE x child/\Yko x child).
{ destruct(YUI start sys(Yh guestFn_process_unchecked_system_transaction)(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Rs)as(out&Out&To).
destruct(Yj1A input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg D Out To U P Rsc ltac:(lia)Mc Cat CellFit)as(target&Name&TLow&THigh&Field&Word).
destruct(Yhgb input ctxt s0 k sys p s lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D Rs Child U P ltac:(lia)Layout Link(proj1 Facts) (proj2(proj2(proj2(proj2(proj2 Facts)))))Group(conj Lo EndTx)ltac:(lia)Handle Prep)as(Ks&Flag&Choice&Preserve).
pose proof(path_mapped _ _ _ _ M Rp)as Mp.
pose proof Layout as(Rec&Ev&rec&Cur&RecGap).
assert(PrepSite:reached QG.entry_call start preparation p).
{ eapply reached_child;[eapply reached_child;[exact Rp|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
destruct(Yd80 input ctxt s0 k lower p D Ua Pa PrepSite ltac:(lia))as(rec1&Cur1&Bottom&Top).
rewrite Cur in Cur1;injection Cur1 as<-.
pose proof(YMz p s(proj1 Mp)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(YMz p s(proj1 Mp)Prep(strlit "ev")(or_introl eq_refl))as KeyEv;rewrite Ev in KeyEv.
pose proof(f_equal fst Same:memory z=memory s)as Mz;pose proof(f_equal snd Same:globals z=globals s)as Gz.
assert(Ea:eval z(YfK(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdJ;rewrite Gz;exact Key).
destruct(YbS _ _ _ _ _ _ Ea(Snap:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))Store)as(_&_&Keep).
destruct(Ybl _ _ _ _ Store)as(_&Gs).
pose proof Rec as(_&RTop&_);change scratchEnd with 2965299200 in RTop.
pose proof(proj1(proj1 Facts))as MsgFit.
change scratchStart with 2952790016 in*.
split;[unfold YE;rewrite Gs,Gz;exact KeyEv|].
apply(Yj27 x y child msg(path_mapped _ _ _ _ M Rx)).
- rewrite Gs,Gz;exact KeyEv.
- transitivity(Yj s child 112);[|exact Ks].
unfold Yj;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- transitivity(Yj s msg 136);[|exact Flag].
unfold Yj;rewrite Keep,Mz;[reflexivity|intro Bad;apply(f_equal w2n)in Bad;rewrite !Yo in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
- exact Run.
- intro Dy;apply Open;refine(YdDX y head _ Dy);change(Yx(Yl head)=Yx y);rewrite Eq;reflexivity. }
destruct ActiveQuiet as(Active&Quiet).
pose proof(Yj1W input ctxt s0 k lower x y head child D Ua Pa Rx ltac:(lia)Active Quiet Run Eq)as HeadLow.
pose proof Group as(hpG& ? & ? & ? &HpG&_&MaxG&BTG&TFG&FMG&MFG&FHG&Bp&_).
change(w2n hpG<=scratchStart)in MaxG.
pose proof(route_database input ctxt s0 k b sys sc p lower bs pl rows n bo arr cell D B Pl0 Bsys Rsc Child U P ltac:(lia)Lo Cat KeepP Ds)as Dp.
pose proof Work as(_&_&_&nib&Nib&_).
exact(startup_db start p s z x head bs M Rp Rx At XH Prep Same Store Bp ltac:(lia) (ex_intro _ nib Nib)KeepLow HeadLow Dp).
Qed.
End Qddb.
Module Qddc.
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
Definition due(mode:N):N:=if mode=? 1 then 306 else 130.
Definition charge {F} (mode:N)(t:state 64 F):N:=if mode=? 1 then 306 else if mode=? 0 then if bool_decide(Ya t YeK(n2w 2))then 1 else 130 else 130.
Lemma YlLx {F}(t:state 64 F):charge 0 t<=130.
Proof. unfold charge;destruct(bool_decide _);cbn;lia. Qed.
Definition pending(mode:N):N:=if mode=? 1 then 306 else if mode=? 2 then 436 else 0.
Definition residual(hp:word 64):N:=(2952790016-w2n hp).
  Definition frame_due f:=match f with ExtensionFrame=>0|BranchFrame i=>437*(15-i)+130 end.
Fixpoint stack_due(fs:list witness_frame):N:=match fs with[]=>0|f::rest=>frame_due f+stack_due rest end.
Definition tally bytes fs mode:=16*bytes+stack_due fs+pending mode+130.
Lemma funded_frame(hp next:word 64)f fs fp sp:YbA next fp sp ->w2n hp+(match f with ExtensionFrame=>32|BranchFrame _=>448 end)<=w2n next ->tally(residual next) (f::fs)2+306<=tally(residual hp)fs 1.
Proof.
intros(_&H&_)Fund;change(w2n next<=2952790016)in H.
unfold tally,residual;change(pending 2)with 436;change(pending 1)with 306;destruct f;cbn[stack_due frame_due];lia.
Qed.
Theorem paid_iteration_decreases {F} (s t:state 64 F)hp fp sp root fs:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s Ybv root ->Ya s YeK(n2w 1) ->witness_chain(memory s) (w2n sp)scratchEnd root fs ->branch_owners(memory s)root fs(w2n hp) ->evaluate(snd Yis,s)=(None,t) ->exists hp' sp' root' fs' mode,w2n hp<=w2n hp' /\ YaH t hp' fp sp' /\ YbA hp' fp sp' /\ Ya t Ybv root' /\ Ya t YeK(n2w mode) /\ witness_chain(memory t) (w2n sp')scratchEnd root' fs' /\ branch_owners(memory t)root' fs' (w2n hp') /\ ((mode=2/\ fs'<>[]) \/YaHD t mode hp') /\ tally(residual hp')fs' mode+306<=tally(residual hp)fs 1.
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
- unfold tally,residual;change(pending 0)with 0;change(pending 1)with 306;lia. }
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
End Qddc.
Module Qddd.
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
Import Qa10 QbB Qa1I Qa1E Qgn Qa0X Qa19 QfC Qa1J QdbR QdbO Qddc.
  Definition funded {F} (s:state 64 F)rank:= ((exists hp fp sp,YaH s hp fp sp/\ rank=16*residual hp) /\ Ya s go_key(n2w 0)) \/exists hp fp sp root fs mode,Ysa s hp fp sp root fs mode/\ rank=tally(residual hp)fs mode.
Lemma funded_branch {F} (s t:state 64 F)hp fp sp root rv slot fs:Ysa s hp fp sp root(BranchFrame slot::fs)0 ->Ya s(strlit "result")rv ->w2n rv+32<=w2n hp ->evaluate(snd Yis,s)=(None,t) ->exists rank,rank+Qddc.charge 0 t<=tally(residual hp) (BranchFrame slot::fs)0/\ funded t rank.
Proof.
intros(M&P&O&Top&Md&Ch&Own&_)Child Bound Run.
destruct(proj1 Own)as(br&Br&Room).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YaFw s t hp fp sp scratchEnd br root rv slot fs(residual hp)M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Run)as(newtop&frames&mode&T&Mode&Pt&Live&Rank&Cases).
destruct(YaHu s t hp fp sp scratchEnd br root rv slot fs M P O Top Child Md Br ltac:(lia)ltac:(lia)Cap Ch Own Run)as(owner&H&Kept).
unfold Ya in H;rewrite T in H;injection H as<-.
exists(tally(residual hp)frames mode);split;[|right;exists hp,fp,sp,newtop,frames,mode;split;[|reflexivity]].
{ destruct Cases as[(Lt&_& -> & ->)|(_&_& -> & ->)];unfold tally;cbn[stack_due frame_due];change(pending 0)with 0.
- change(pending 2)with 436.
assert(Z:Qddc.charge 0 t=1)by(unfold Qddc.charge;rewrite(proj2(bool_decide_spec _)Mode);reflexivity).
lia.
- pose proof(Qddc.YlLx t);lia. }
split;[exact(YI _ _ _ _ Run M)|split;[exact Pt|split;[exact O|split;[exact T|split;[exact Mode|split;[exact Live|]]]]]].
unfold YaHq in Kept;destruct Cases as[(Lt&_& -> & ->)|(-> &Result& -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Lt)in Kept;split;[exact Kept|left;split;[reflexivity|discriminate]].
- split;[exact Kept|right;left;split;[reflexivity|exists br;split;[exact Result|lia]]].
Qed.
Lemma funded_progress {F} (s t:state 64 F)hp fp sp root fs mode:Ysa s hp fp sp root fs mode ->evaluate(snd Yis,s)=(None,t) ->exists rank,rank+Qddc.charge mode t<=tally(residual hp)fs mode/\ funded t rank.
Proof.
intros Config Run;pose proof Config as(M&P&O&Top&Md&Ch&Own&Kind).
assert(Mt:mapped t)by exact(YI _ _ _ _ Run M).
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct Kind as[(-> &Nonempty)|[(-> &child&Res&Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(YaHI s t hp fp sp scratchEnd root f fs(residual hp)M P O Top Md Cap Ch Own Run)as(next&mode&Rise&Pt&Ot&T&Mode&Ct&Ow&Pending&Rank).
exists(tally(residual next) (f::fs)mode);split;[unfold YoK in Rank;assert(D:mode=0 \/mode=1)by lia;destruct D as[->| ->];unfold tally,residual;change(Qddc.charge 2 t)with 130;change(pending 2)with 436;try change(pending 1)with 306;try change(pending 0)with 0;lia|right;exists next,fp,sp,root,(f::fs),mode;split;[|reflexivity]].
unfold Ysa;repeat first[assumption|split];right;exact Pending.
- destruct fs as[|f fs].
+change(root=n2w 0)in Ch;subst root;rewrite(YaAB s Md Top)in Run.
destruct(YcZ _ _ _ _ Run)as(w& [= <-] & ->).
exists(16*residual hp);split;[unfold tally;match goal with|- context[Qddc.charge 0 ?u]=>pose proof(Qddc.YlLx u)end;lia|left;split;[exists hp,fp,sp;split;[exact P|reflexivity]|unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]].
+destruct f as[|slot];[|exact(funded_branch s t hp fp sp root child slot fs Config Res Room Run)].
assert(Safe:w2n child+32<=w2n sp)by(destruct O as(_&H&L&R&_);lia).
destruct(YaG4 s t hp fp sp scratchEnd root child fs(residual hp)M P O Top Res Md Safe Cap Ch Run)as(prev&T&R&Mode&Pt&Ot&Size&Ct&Rank).
pose proof(YaHk s t hp fp sp scratchEnd root child fs M P O Top Res Md Safe Cap Ch Own Run prev T)as Kept.
exists(tally(residual(Yac hp(n2w 56)))fs 0);split;[pose proof(proj1(proj2 Ot))as Upper;change(w2n(Yac hp(n2w 56))<=2952790016)in Upper;unfold tally,residual;cbn[stack_due frame_due];match goal with|- context[Qddc.charge 0 ?u]=>pose proof(Qddc.YlLx u)end;lia|right;exists(Yac hp(n2w 56)),fp,sp,prev,fs,0;split;[|reflexivity]].
unfold Ysa;repeat first[assumption|split];right;left;split;[reflexivity|exists hp;split;[exact R|lia]].
- destruct(paid_iteration_decreases s t hp fp sp root fs M P O Top Md Ch Own Run)as(next&sp' &top&fs' &mode&_&Pt&Ot&T&Mode&Ct&Ow&Next&Rank).
eexists;split;[exact Rank|right;exists next,fp,sp',top,fs',mode;split;[|reflexivity]].
unfold Ysa;repeat first[assumption|split].
Qed.
End Qddd.
Module Qdde.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL.
Import Qmb Qxj QsF QdIn.
Import IRBackCapDecoderItems(YkNe).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Definition read_cost:N:=200.
Definition short_read:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word p);panSem.Val(Word n)]=>w2n n<=8/\(forall k,k<=read_cost ->kx k) /\forall v w' k,k<=read_cost ->YrC p ->kr v w' k|_=>False end.
Definition header_cost:N:=300.
Definition header_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=header_cost ->kx k) /\ forall h b f w' k,k<=header_cost ->YrC p ->YDM len h b ->(f=n2w 0 \/0<w2n h) ->(k<=100 \/ (2<=w2n h/\ YrC(p+n2w 1)%w)) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k|_=>False end.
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
all:apply(Ye0(reading n));[eexists _,_,_;split;[reflexivity|split;[change(w2n(n2w 0:word 64))with 0;lia|unfold after;change(w2n(n2w 0:word 64))with 0;lia]]|].
all:intros l u a(p' &v&c& -> &Lc&La);reduce;visit;unfold after in*;tests;try solve[apply Hx;lia];try solve[apply Hr;[lia|assumption]].
all:assert(E:w2n(c+n2w 1)%w=w2n c+1)by(apply YXE;pose proof(Ykd n);lia).
all:eexists _,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
Lemma header_lookup:FLOOKUP Yi(strlit "rlp_item_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item_header,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Definition header_table:specs:=(strlit "rlp_read_length",short_read)::read_table.
Lemma header_table_ok:@specs_ok F header_table.
Proof. apply specs_cons;[exact read_ok|exact read_table_ok]. Qed.
Theorem header_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):(forall k,k<=header_cost ->kx k) -> (forall h b f w' k,k<=header_cost ->YrC p ->YDM len h b ->(f=n2w 0 \/0<w2n h) ->(k<=100 \/ (2<=w2n h/\ YrC(p+n2w 1)%w)) ->kr(panSem.RStruct[ValWord h;ValWord b;ValWord f])w' k) ->goes header_table 40(Yh guestFn_rlp_item_header) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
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
End Qdde.
Module Qddf.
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
Import Qom QT QN.
Import QaB QQ Qa0N Qbu Qap QaA QbY Qbe.
Import QrT Qa0P Qa0Q.
Import list.
Import QdW QhL QsF QdIn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import extra.
Import Qdde QbQ Qmb.
Lemma YlLy {F} name sh f args q(s t:state 64 F)k:evaluate(DecCall name sh f args q,s)=(None,t) ->source_work YF(DecCall name sh f args q)s=Some k ->exists vs body ls rt val mid final i j,OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)f vs=Some(body,(ls,rt)) /\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\ source_work YF body(set_locals ls(dec_clock s))=Some i/\ evaluate(q,set_var name val(set_locals(locals s)mid))=(None,final) /\ source_work YF q(set_var name val(set_locals(locals s)mid))=Some j/\ t=YcU s final name/\ k=YF(DecCall name sh f args q)+i+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:C;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
destruct(evaluate(q,_))as[r final]eqn:Q;injection E as -> <-.
destruct(YaD YF body(set_locals ls(dec_clock s)))as(i&I).
lazymatch type of Q with evaluate(_,?st)=_=>destruct(YaD YF q st)as(j&J)end.
rewrite I,J in W;injection W as<-.
eexists vs,body,ls,rt,_,mid,final,i,j;repeat split;try eassumption;lia.
Qed.
Lemma YlLz {F} (s u:state 64 F) (p len:word 64)pc ls sh h b f k:mapped s ->lookup_code Yi(strlit "rlp_item_header") [ValWord p;ValWord len]=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(YYc h b f)),u) ->source_work YF pc(set_locals ls(dec_clock s))=Some k ->YrC p/\ (k<=100 \/ (2<=w2n h/\ YrC(p+n2w 1)%w)).
Proof.
intros M L E W;unfold lookup_code in L;rewrite Qdde.header_lookup in L.
match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as<- <- _|discriminate L]end.
assert(Keep:forall(x y z:word 64)j, (j<=100 \/ (2<=w2n x/\ YrC(p+n2w 1)%w)) ->YYc x y z=YYc h b f ->j<=100 \/ (2<=w2n h/\ YrC(p+n2w 1)%w)).
{ intros x y z j D Eq;injection Eq as ->_ _;exact D. }
destruct(Qdde.header_ok F _ _ _ Qdde.header_lookup(set_locals _(dec_clock s))_[ValWord p;ValWord len] (fun _=>True) (fun v _ j=>YrC p/\ (v=YYc h b f ->j<=100 \/ (2<=w2n h/\ YrC(p+n2w 1)%w)))M(YEC F _)eq_refl eq_refl(conj(fun _ _=>I) (fun x y z _ _ _ B _ _ D=>conj B(Keep x y z _ D)))_ _ k E ltac:(discriminate)W)as(w&_&B&D);exact(conj B(D eq_refl)).
Qed.
Definition suffix:=Dec(strlit "payload")One Ya8t(Dec(strlit "after")One Ya8u Ya8d).
Lemma YlM0 F:@Yb9 F YF suffix 145.
Proof.
assert(Q:exists n,Ydr(YaN(affine_prices 0))suffix=Some n/\ n<=145)by(vm_compute;eexists;split;[reflexivity|discriminate]).
destruct Q as(n&Q&A);intros s r t k M E G W;exact(N.le_trans _ _ _(YeF _(YWg 0)_ _ Q s r t k M E G W)A).
Qed.
End Qddf.
Module Qddg.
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
Import QT QN Qxj Qa0N Qa0K QU QzG Qa0G Qa0F QaZ.
Import panSem panProps.
Import Qom QU QT QN.
Import QaM QaB QzG QQ Qa0O Qa0N Qxj Qa0F QcY Qaj Qbu Qap QaA QbY Qbe Qa0K.
Import QrT Qa0H Qa0P Qa0Q Qa0R QeQ Qmz Qb5.
Import list.
Import QdW QsF QdIn.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
Import Qddf.
  Definition walk_rank base limit pos(ends:list(word 64)):=87+350*Ykt(w2n base) (Ymb base pos)limit+47*N.of_nat(List.length ends).
Definition walk_invariant {F} base limit(s:state 64 F)n:= (Ya s(strlit "go") (n2w 0) /\n=0) \/exists pos finish top floor ends,Ys4 s base limit pos finish top floor ends/\n=walk_rank base limit pos ends.
Lemma read_moves base pos limit x:YrC pos ->Ymb base pos<x ->x<=limit ->1+Ykt(w2n base)x limit<=Ykt(w2n base) (Ymb base pos)limit.
Proof.
intros B L U;assert(E:pos=(base+(pos-base))%w)by stack_removeProof.wring.
rewrite E in B;pose proof(YkNV base(pos-base)%w B)as S0;fold(Ymb base pos)in S0.
pose proof(YkNU(w2n base) (Ymb base pos) (Ymb base pos+1)limit ltac:(lia)ltac:(lia)).
pose proof(Y2t(w2n base)x limit(Ymb base pos+1)limit ltac:(lia)ltac:(lia));lia.
Qed.
Lemma pop_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Ys4 s base limit pos finish top floor ends ->pos=finish ->top<>n2w 0 ->evaluate(Ya77,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros(P&E&T&le&chain&Floor) ->nz R.
destruct ends as[|outer rest];[destruct chain;contradiction|].
destruct(Ya79 _ _ _ _ _ _ _ _ _ T chain R)as(prev&tail&order&U).
exists(walk_rank base limit finish rest);split.
- unfold walk_rank;cbn[List.length];rewrite Nat2N.inj_succ;lia.
- right;exists finish,outer,prev,floor,rest;split;[|reflexivity].
unfold Ys4;subst t.
assert(Hfloor:Ya7A s floor)by(apply Floor;discriminate).
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try assumption. intros _;exact Hfloor.
Qed.
Lemma finish_walks {F} (s t:state 64 F)base limit pos finish top floor ends:Ys4 s base limit pos finish top floor ends ->pos=finish ->evaluate(Ya7E,s)=(None,t) ->exists n,n+47<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros I P E;rewrite complete_item_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct I as(Pos&End&Top&Ord&Stack&Floor).
rewrite Top in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(top=n2w 0))as[->|Diff].
- change(evaluate(Assign Local(strlit "go") (Const(n2w 0)),s)=(None,t))in E.
destruct(Ya3s _ _ _ _ E)as(v&H&L);injection H as<-.
exists 0;split;[unfold walk_rank;lia|left;split;[|reflexivity]].
unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- assert(Z:bool_decide(top=n2w 0)=false)by(destruct(bool_decide(top=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Z in E. apply(pop_walks s t base limit pos finish top floor ends); [unfold Ys4;auto 8|exact P|exact Diff|exact E].
Qed.
Theorem decision_walks {F} (s t:state 64 F)base limit pos finish top floor ends h b flag:mapped s ->Ys4 s base limit pos finish top floor ends ->FLOOKUP(locals s) (strlit "h")=Some(YYc h b flag) ->Ya s(strlit "payload") (pos+h)%w ->Ya s(strlit "after") (pos+h+b)%w ->YDM(finish-pos)%w h b -> (flag=n2w 0 \/0<w2n h) ->evaluate(Ya8d,s)=(None,t) ->exists pos' finish' top' floor' ends',Ys4 t base limit pos' finish' top' floor' ends' /\ Ymb base pos+w2n h<=Ymb base pos' /\ Ymb base pos<Ymb base pos' /\ Ymb base pos'<=limit/\ N.of_nat(List.length ends')<=N.of_nat(List.length ends)+1.
Proof.
intros M I H P A fit tagged E.
destruct I as(Pos&End&Top&L&stack&Floor).
pose proof(Ya5d _ _ _ _ _ _ _ stack)as U.
destruct(Ya5f _ _ _ _(N.of_nat(List.length ends))_ _ _ L U fit tagged)as[skip push].
destruct(Ya5c _ _ _ _ _ L fit)as(o1&o2&o3).
rewrite(evaluate_eqn Ya8d)in E;cbn[Ya8d evaluate_body eval local_word]in E;rewrite H in E.
change((if negb(bool_decide((if negb(bool_decide(flag=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0))then evaluate(Y6R,s)else evaluate(Assign Local(strlit "pos") (local_word "after"),s))=(None,t))in E.
destruct(bool_decide(flag=n2w 0))eqn:Z.
- change(evaluate(Assign Local(strlit "pos") (local_word "after"),s)=(None,t))in E.
apply(YMc _ _ _ _ _ A)in E;subst t.
exists(pos+h+b)%w,finish,top,floor,ends;split;[|unfold YDM in fit;repeat split;lia].
unfold Ys4,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;assumption.
- assert(nz:flag<>n2w 0)by(intros ->;discriminate Z).
change(evaluate(Y6R,s)=(None,t))in E.
destruct(Ya8c s t base limit pos finish top floor ends _ _ M ltac:(unfold Ys4;auto 8)P A ltac:(lia)o3 E)as[q I].
exists(pos+h)%w,(pos+h+b)%w,q,(w2n q),(finish::ends);split;[exact I|].
cbn[List.length];rewrite Nat2N.inj_succ;unfold YDM in fit;destruct tagged as[T|T];[contradiction|];repeat split;lia.
Qed.
Lemma YlM1 base pos limit x:YrC pos ->YrC(pos+n2w 1)%w ->Ymb base pos+2<=x ->x<=limit ->x<wrap ->2+Ykt(w2n base)x limit<=Ykt(w2n base) (Ymb base pos)limit.
Proof.
intros P Q L U R.
assert(E:Ymb base(pos+n2w 1)%w=Ymb base pos+1).
{ unfold Ymb in*;replace(pos+n2w 1-base)%w with((pos-base)+n2w 1)%w by stack_removeProof.wring.
apply YXE;lia. }
pose proof(read_moves base pos limit(Ymb base(pos+n2w 1)%w)P ltac:(lia)ltac:(lia)).
pose proof(read_moves base(pos+n2w 1)%w limit x Q ltac:(lia)U);lia.
Qed.
Theorem consume_walks {F} (s t:state 64 F)k base limit pos finish top floor ends:mapped s ->Ys4 s base limit pos finish top floor ends ->evaluate(Ya8s,s)=(None,t) ->source_work YF Ya8s s=Some k ->k<=429 ->exists n,n+k+8<=walk_rank base limit pos ends/\ walk_invariant base limit t n.
Proof.
intros M(Pos&End&Top&ord&chain&Floor)E K Max;rewrite Ya8v in E,K.
destruct(YlLy _ _ _ _ _ _ _ _ E K)as(vs&b&ls&sh&ret&z&u&i&j&Args&Look&B&W&U&T& -> &Eq).
cbn[extra.OPT_MMAP eval local_word]in Args;rewrite Pos,End,Pos in Args.
change(Some[ValWord pos;ValWord(finish-pos)%w]=Some vs)in Args;injection Args as<-.
rewrite(proj1 M)in Look.
destruct(Ya8S _ _ _ _ _(dec_clock s)_ _ M Look B)as(h&len&flag& -> &fit&tagged).
destruct(YlLz s z pos(finish-pos)%w _ _ _ _ _ _ _ M Look B W)as(Read&Guard).
assert(Tail:j<=145)by(exact(YlM0 F(set_var(strlit "h") (YYc h len flag) (set_locals(locals s)z))_ _ _(YI _ _ _ _ B(M:mapped(set_locals ls(dec_clock s))))U ltac:(discriminate)T)).
change(k=5+i+j)in Eq.
pose proof(Ya8r _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as keep.
unfold Yx in keep;injection keep as Mem Globals.
assert(Mz:mapped z)by(eapply YI;[exact B|exact M]).
set(s1:=set_var(strlit "h") (YYc h len flag) (set_locals(locals s)z))in*.
destruct(YdV _ _ _ _ _ _ U)as(pval&v&Vp&V& ->).
cbn[s1 Ya8t local_word eval set_var set_locals locals extra.OPT_MMAP]in Vp;rewrite !FLOOKUP_UPDATE in Vp.
cbn in Vp;rewrite Pos in Vp.
change(Some(ValWord(pos+(h+n2w 0))%w)=Some pval)in Vp;rewrite(proj1 WORD_ADD_0)in Vp;injection Vp as<-.
set(s2:=set_var(strlit "payload") (ValWord(pos+h)%w)s1)in*.
destruct(YdV _ _ _ _ _ _ V)as(aval&y&Va&Y& ->).
cbn[s2 s1 Ya8u local_word eval set_var set_locals locals extra.OPT_MMAP]in Va;rewrite !FLOOKUP_UPDATE in Va.
change(Some(ValWord((pos+h)+(len+n2w 0))%w)=Some aval)in Va;rewrite(proj1 WORD_ADD_0)in Va;injection Va as<-.
set(s3:=set_var(strlit "after") (ValWord(pos+h+len)%w)s2)in*.
assert(I:Ys4 s3 base limit pos finish top floor ends).
{ unfold Ys4,Ya;cbn[s3 s2 s1 set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Pos|split;[exact End|split;[exact Top|split;[exact ord|]]]].
cbn[s3 s2 s1 set_var set_locals memory];rewrite Mem;split;[exact chain|].
intros ne;specialize(Floor ne);unfold Ya7A in*;cbn[s3 s2 s1 set_var set_locals globals];rewrite Globals;exact Floor. }
destruct(decision_walks s3 y base limit pos finish top floor ends h len flag Mz I eq_refl eq_refl eq_refl fit tagged Y)as(pos' &end' &top' &floor' &ends' &post&Header&Moves&Room&Depth).
exists(walk_rank base limit pos' ends');split.
{ unfold walk_rank;destruct Guard as[Short|(Long&Second)].
- pose proof(read_moves base pos limit _ Read Moves Room);lia.
- pose proof(YlM1 base pos limit(Ymb base pos')Read Second ltac:(lia)Room(Ykd(pos'-base)%w));lia. }
right.
exists pos',end',top',floor',ends';split;[|reflexivity].
repeat(apply Ya7H;[repeat split;discriminate|]);exact post.
Qed.
Import QaR.
Theorem metered_work {F} charge g body(inv:state 64 F ->N ->Prop) (step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->forall k,source_work charge body(dec_clock s)=Some k ->match r with|None|Some panSem.Continue=>exists m,m<n/\ k+charge(While g body)+m<=n/\ inv u m|_=>k+charge(While g body)<=n end) :forall n s r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work charge(While g body)s=Some k ->k<=charge(While g body) +n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:C;[injection W as<-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as next.
destruct(YaD charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite<- YaW,J in W.
destruct res as[res|];[destruct res|];cbn[YkU]in W;try solve[injection W as<-;nia].
all:destruct next as(m&smaller&debit&next);destruct(YaD charge(While g body)u)as[h H];pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as<-;nia.
Qed.
Import QdZW.
Lemma completed_cheap {F} (s t:state 64 F)pos base limit top floor ends k r:mapped s ->Ys4 s base limit pos pos top floor ends ->evaluate(snd YoV,s)=(r,t) ->r<>Some TimeOut ->source_work YF(snd YoV)s=Some k ->k<=43.
Proof.
intros M(P&E&_)Run OK W.
rewrite Ya8y,evaluate_eqn in Run;cbn[evaluate_body eval local_word]in Run.
rewrite Ya8y,YaW in W;cbn[work_layer eval local_word]in W.
rewrite P,E in Run,W;cbn[ValWord word_cmp]in Run,W.
rewrite(proj2(bool_decide_spec _) (eq_refl pos))in Run,W.
change(evaluate(Ya7E,s)=(r,t))in Run.
change(YiW 4(work_layer YF(source_work YF)Ya7E s)=Some k)in W.
rewrite<-YaW in W.
destruct(YaD YF Ya7E s)as[j J].
rewrite J in W;change(Some(4+j)=Some k)in W;injection W as<-;change(4+j<=43).
assert(C:exists c,Ydr((fun _=>None))Ya7E=Some c/\ c<=39).
{ vm_compute;eexists;split;[reflexivity|discriminate]. }
destruct C as(c&Q&L).
pose proof(YeF(fun _=>None)ltac:(intros f ps b sh n D Void;discriminate Void)_ c Q s r t j M Run OK J)as Pay;exact(proj1(N.add_le_mono_l j 39 4) (N.le_trans _ _ _ Pay L)).
Qed.
Lemma walk_loop_fine {F} base limit n(s t:state 64 F)r k: @Yb9 F YF(snd YoV)433 ->mapped s ->walk_invariant base limit s n ->evaluate(While(fst YoV) (snd YoV),s)=(r,t) ->r<>Some TimeOut ->source_work YF(While(fst YoV) (snd YoV))s=Some k ->k<=4+n.
Proof.
intros paid M inv run good W.
eapply(metered_work YF(fst YoV) (snd YoV) (fun st j=>mapped st/\ walk_invariant base limit st j)); [|exact(conj M inv)|exact run|exact good|exact W].
intros st j v res u[Map I]G nz fuel B ok h H.
change(YF(While(fst YoV) (snd YoV)))with 4.
pose proof(paid(dec_clock st)res u h Map B ok H)as Fee.
destruct I as[[Go _]|(pos&finish&top&floor&ends&R& ->)].
- rewrite Ya91 in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord v))in G;injection G as<-;contradiction.
- assert(Bound:h+4<=walk_rank base limit pos ends).
{ unfold walk_rank;destruct(decide(pos=finish))as[Z|Ne].
- subst finish;pose proof(completed_cheap(dec_clock st)u _ _ _ _ _ _ _ _ Map R B ok H);lia.
- pose proof R as(P&End&T&O&Fs&_).
destruct(classic(YrC pos))as[In|Bad].
+assert(L:Ymb base pos<Ymb base finish).
{ assert(N:Ymb base pos<>Ymb base finish).
{ unfold Ymb;intro D;apply(f_equal(@n2w 64))in D;rewrite !n2w_w2n in D.
apply Ne;replace pos with((pos-base)+base)%w by stack_removeProof.wring.
rewrite D;stack_removeProof.wring. }
lia. }
pose proof(read_moves base pos limit _ In L(Ya5d _ _ _ _ _ _ _ Fs));lia.
+pose proof(no_byte(dec_clock st)u pos finish h res Map P End Ne Bad B ok H);lia. }
destruct res as[res|];[destruct res|];try exact Bound.
+exfalso;exact(Ya8x(snd YoV)eq_refl _ _ B).
+pose proof(YI _ _ _ _ B Map)as Mu.
assert(Rd:Ys4(dec_clock st)base limit pos finish top floor ends)by exact R.
remember(dec_clock st)as cur eqn:Cur in B,H,Rd.
pose proof B as Run.
rewrite Ya8y,evaluate_eqn in B;cbn[evaluate_body eval local_word]in B.
pose proof Rd as[P[End rest]].
rewrite P,End in B;cbn[ValWord word_cmp]in B.
assert(Mc:mapped cur)by(subst;exact Map).
destruct(bool_decide(pos=finish))eqn:Z.
*apply bool_decide_spec in Z;subst finish.
pose proof(completed_cheap _ _ _ _ _ _ _ _ _ _ Mc Rd Run ok H)as Small.
destruct(finish_walks _ _ _ _ _ _ _ _ _ Rd eq_refl B)as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
*rewrite Ya8y,YaW in H;cbn[work_layer eval local_word]in H.
rewrite P,End in H;cbn[ValWord word_cmp]in H;rewrite Z in H.
change(YiW 4(work_layer YF(source_work YF)Ya8s cur)=Some h)in H.
rewrite<-YaW in H.
destruct(YaD YF Ya8s cur)as[j J].
rewrite J in H;change(Some(4+j)=Some h)in H;assert(Pay:h=4+j)by congruence.
destruct(consume_walks cur u j base limit pos finish top floor ends Mc Rd B J ltac:(lia))as(m&L&Post).
exists m;split;[lia|split;[lia|auto]].
Qed.
Definition walk_cost(price size:N):N:=17+(87+350*size).
Lemma walk_entry_work {F} (s:state 64 F)p0 len0:@Yb9 F YF(snd YoV)433 ->mapped s ->Ya s(strlit "p")p0 ->Ya s(strlit "len")len0 ->Ybr s(Yh guestFn__rlp_validate_items_body) (walk_cost 433(Ykt(w2n p0)0(w2n len0))).
Proof.
intros paid M P0 L0 r t k E nt W;rewrite Ya9S in E,W.
unfold walk_cost;set(size:=Ykt(w2n p0)0(w2n len0)).
replace(17+(87+350*size))with((1+operand_steps(Const(n2w 0):exp 64))+((1+operand_steps(local_word "p"))+ ((1+operand_steps(Op Add[local_word "p";local_word "len"]))+ ((1+operand_steps(Const(n2w 1):exp 64))+(7+(87+350*size))))))by(change(2+(2+(4+(2+(7+(87+350*size)))))=17+(87+350*size));lia).
eapply YpU;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as<-.
refine(YpU _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine(YpU _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct(YBi _ _ _ _ End)as(base&len&Base&Len& ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as<-.
refine(YpU _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as<-.
match type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
set(limit:=Ymb base(base+len)%w).
assert(off:Ymb base base=0)by(unfold Ymb;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:walk_invariant base limit entry(walk_rank base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold Ys4,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite YaW in Work;cbn[work_layer]in Work.
set(loop:=While(fst YoV) (snd YoV))in*.
destruct(evaluate(loop,entry))as[res mid]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Run as<- _;contradiction).
destruct(YaD YF loop entry)as[q Q].
pose proof(walk_loop_fine base limit _ entry mid res q paid M ranked L ng Q)as bound.
change(q<=4+walk_rank base limit base[])in bound.
assert(upper:walk_rank base limit base[]<=87+350*size).
{ cbn[local_word eval set_var set_locals locals]in Len;rewrite !FLOOKUP_UPDATE in Len.
change(FLOOKUP(locals s) (strlit "len")=Some(ValWord len))in Len;change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base.
unfold Ya in P0,L0;rewrite P0 in Base;injection Base as<-;rewrite L0 in Len;injection Len as<-.
unfold walk_rank;rewrite off;unfold limit,Ymb;replace(p0+len0-p0)%w with len0 by stack_removeProof.wring;unfold size;cbn[List.length];lia. }
rewrite YaW in Q;unfold loop at 1 in Q;cbn[work_layer]in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as<-;change(1+q<=7+(87+350*size)) ||change(1+(q+2)<=7+(87+350*size));nia.
Qed.
End Qddg.
Module Qddh.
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
Import Qb5 QaR Qe3 QU QaA QbY Qap QT QN QQ QdW QhL.
Import Qmb Qxj QsX Qq5 QbQ Qbe Qmz QsF QdIo QdIn.
Import IRBackCapDecoderItems(YkNe).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import QdZV Qddg QdZY.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation Ybr:=(@Qb5.Ybr F).
Definition validate_steps size:N:=184+350*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ybr s(Yh guestFn_rlp_validate_items) (validate_steps(Ykt(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=Ykt(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with|- Ybr _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_=>assert(W:Ybr s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YF(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YF c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[->_].
intros r t k;exact(YeF(YaN Y8t)YaKl(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(YpU _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGP p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+apply handled_call_args;[exact Mu| |].
*intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as<-.
apply(walk_entry_work _ p len(walk_step_price F));[exact Mu|reflexivity|reflexivity].
*apply(YeF(YaN Y8t)YaKl(YaKk(strlit "RlpErr"))10);vm_compute;reflexivity.
+eapply(YeF(YaN Y8t)YaKl _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in*;unfold YF in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ykt(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply Yhrx.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as<- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YEC|exact(Hr _ _ _ I)].
Qed.
Definition total_rate:N:=350.
Definition total_table:specs:=[(strlit "rlp_item_header",Qdde.header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(Ykt(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(Qdde.header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
  Definition total_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*Ykt(w2n p)0(w2n len) ->kx k) /\ forall t w' k,YrC p ->1<=w2n t ->w2n t<=w2n len ->k<=total_rate*Ykt(w2n p)0(w2n t) ->kr(ValWord t)w' k|_=>False end.
Ltac fields:=repeat match goal with|- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Lemma YlM2(p len h b:word 64):YDM len h b ->YrC p ->YrC(p+n2w 1)%w ->2<=w2n h ->Ykt(w2n(p+h)%w)0(w2n b)+2<=Ykt(w2n p)0(w2n h+w2n b).
Proof.
intros[A B]In Next Pos;pose proof(Ykd len);pose proof(Ykd p).
pose proof(YkNe p h(w2n b)ltac:(unfold wrap in*;lia))as Re.
pose proof(YkNV p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact In))as First;change(w2n(n2w 0:word 64))with 0 in First.
pose proof(YkNV p(n2w 1)Next)as Second;change(w2n(n2w 1:word 64))with 1 in Second;change(1+1)with 2 in Second.
pose proof(YkNU(w2n p)1 2(w2n h+w2n b)ltac:(lia)ltac:(lia)).
pose proof(YkNU(w2n p)0 1(w2n h+w2n b)ltac:(lia)ltac:(lia))as J.
pose proof(Y2t(w2n p) (w2n h) (w2n h+w2n b)2(w2n h+w2n b)ltac:(lia)ltac:(lia))as K.
change(0+1)with 1 in*;lia.
Qed.
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx&Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see;unfold Qdde.header_spec;see.
all:unfold after,Qdde.header_cost,validate_steps,total_base,total_rate in*;try solve[apply Hx;lia].
all:try match goal with Fit:YDM _ ?h ?b,In:YrC _,Fl:_ \/0<w2n ?h|- _=>pose proof(fun P=>YlEN p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h ->_|- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0|- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YDM _ ?h ?b|- _=>destruct(item_span p len h b Fit)as(E&A&B&C&D)end;try solve[apply Hx;lia].
all:match goal with B0:YrC _,Fit:YDM _ ?h ?b|- _=>pose proof(YkNV p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact B0))as First;change(w2n(n2w 0:word 64))with 0 in First;change(0+1)with 1 in First;pose proof(Y2t(w2n p)0 1 0(w2n h+w2n b)ltac:(lia)ltac:(lia))end.
all:match goal with D:_<=100 \/ (2<=w2n ?h/\ YrC _),Fit:YDM _ _ ?b,In:YrC ?addr|- _=>destruct D as[D|[Long Next]];[|pose proof(YlM2 addr len h b Fit In Next Long)]end.
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
  Definition count_base:N:=560.
Definition count_rate:N:=370.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(Ykt(w2n p)0(w2n len)) ->kx k) /\ forall n w' k,w2n n<=Ykt(w2n p)0(w2n len) ->k<=count_steps(Ykt(w2n p)0(w2n len)) ->kr(ValWord n)w' k|_=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n o<=w2n len/\w2n c<=Ykt(w2n p)0(w2n o) /\a<=20+count_rate*Ykt(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YrC(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=Ykt(w2n p)0(w2n o) ->w2n(o+t)%w=w2n o+w2n t/\w2n o+w2n t<=w2n len/\w2n(c+n2w 1)%w<=w2n c+1/\ Ykt(w2n p)0(w2n o)+1<=Ykt(w2n p)0(w2n o+w2n t) /\ Ykt(w2n p)0(w2n o)+Ykt(w2n(p+o)%w)0(w2n t)<=Ykt(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Ykd len);pose proof(Ykd p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YkNV p o B);pose proof(YkNe p o(w2n t)ltac:(unfold wrap in*;lia)).
pose proof(YkNU(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(Y2t(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(YhvL c(n2w 1))as S1;rewrite Y1y in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):count_spec[ValWord p;ValWord len]w kx kr ->goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx&Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in*;try solve[apply Hx;lia].
apply(Ye0(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c&o& -> &Lo&Lc&La);pose proof(Y2t(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in*;reduce;unfold total_spec;see;unfold after in*;tests.
all:unfold count_base,total_base,total_rate in*.
all:try match goal with B:YrC _,T1:1<=w2n ?t,T2:w2n ?t<=_|- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E&A&C&D&G);pose proof(Y2t(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(YkNe p o(w2n(len-o)%w))as R;pose proof(Ykd p);pose proof(Ykd len);rewrite sub_value in*by lia;specialize(R ltac:(unfold wrap in*;lia));pose proof(YkNU(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;replace(w2n o+(w2n len-w2n o))with(w2n len)in*by lia;lia.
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
End Qddh.
Module Qddi.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL Qmb QbQ Qbe QsF QdIn QdZV Qddh QdZY.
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
Example YiC9:match YaN(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Yfq room_cost).
Proof.
apply(YuY F _ _ _ _ _ alloc_lookup);pose proof YiC9 as Q;destruct(YaN(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YWg 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Yfq room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yhb.
Lemma count_all(p len:word 64)k:k<=count_steps(Ykt(w2n p)0(w2n len)) ->k<=count_steps Yhb.
Proof. pose proof(YkNT(w2n p) (w2n len) (Ykd p) (N.lt_le_incl _ _(Ykd len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced].
Theorem item_price:@Yb9 F YF(Yh guestFn_rlp_item)item_cost.
Proof.
refine(YqD F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Yb9 F YF(Yh guestFn_rlp_list_count) (count_steps Yhb).
Proof.
refine(YqD F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,Yhb in*;try lia.
all:match goal with|- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(Ye0(fun l' _ a'=>l'=l/\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;repeat match goal with x:panSem.v 64|- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in*;lia.
Qed.
Definition decode_table:=affine_prices 0|+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Ydp F(YaN decode_table).
Proof.
apply set_price;[exact(YWg 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _<- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match Ydr(YaN decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Yb9 F YF(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(Ydr _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YeF _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps Yhb,item_cost,decode_cost).
End Qddi.
Module Qddj.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL Qmb QbQ QsF QdIn QdZV Qddh QdZY.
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
Example YiC9:match YaN(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Yfq room_cost).
Proof.
apply(YuY F _ _ _ _ _ alloc_lookup);pose proof YiC9 as Q;destruct(YaN(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(YWg 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Yfq room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps Yhb.
Lemma count_all(p len:word 64)k:k<=count_steps(Ykt(w2n p)0(w2n len)) ->k<=count_steps Yhb.
Proof. pose proof(YkNT(w2n p) (w2n len) (Ykd p) (N.lt_le_incl _ _(Ykd len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced].
Theorem item_price:@Yb9 F YF(Yh guestFn_rlp_item)item_cost.
Proof.
refine(YqD F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:tests;numbers;lia.
Qed.
Definition slices_cost:N:=1000+count_steps Yhb+400*Yhb.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ w2n i<=w2n count/\a<=500+count_steps Yhb+400*w2n i.
Theorem slices_price:@Yb9 F YF(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(YqD F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in*;try match goal with K:_<=count_steps _|- _=>apply count_all in K end;try solve[unfold count_steps,count_base in*;lia].
all:match goal with Sz:w2n ?n<=Ykt _ _ _|- goes _ _(While _ _)_ _ _ _ _ _ _=>assert(Bn:w2n n<=Yhb)by(eapply N.le_trans;[exact Sz|apply YkNT;[apply Ykd|apply N.lt_le_incl,Ykd]]);apply(Ye0(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|unfold count_steps,count_base in*;lia]. }
intros l u c(o&i&arr&p&len& -> &Li&Lc);reduce;look;unfold after,slot_cost in*;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YXE;pose proof(Ykd n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
End Items.
End Qddj.
Module Qddk.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL Qmb QsF QdIn QdZV Qddh QdZY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
  Import Qddj Qad QcJO.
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
Definition slices_cost:N:=1000+count_steps Yhb+400*15728640.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\ (w2n count<=15728640 \/ (w2n i=0/\ w2n(Yac arr(count*n2w 16)%w)<=w2n Yy)) /\ w2n i<=w2n count/\a<=500+count_steps Yhb+400*w2n i.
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
End Qddk.
Module Qddl.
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
Import QoO QdZV Qddh QdZY QdIn QsF.
Definition quick_read:=QdIq.capped_prices|+ (strlit "rlp_item",Qddj.item_cost) |+ (strlit "rlp_list_count",count_steps Yhb) |+ (strlit "rlp_list_to_slices",Qddk.slices_cost) |+ (strlit "rlp_decode_fully",Qddi.decode_cost).
Definition capped_prices:=List.fold_left YkNf YkNg quick_read.
Lemma capped_prices_sound F:@Ydp F(YaN capped_prices).
Proof.
unfold capped_prices;apply YkNi;unfold quick_read.
refine(YlN _ _ _ _ _ _ _ _(Qddi.decode_price F)).
refine(YlN _ _ _ _ _ _ _ _(Qddk.slices_price F)).
refine(YlN _ _ _ _ _ _ _ _(Qddi.count_price F)).
refine(YlN _ _ _ _ _ _(QdIq.capped_prices_sound F)_(Qddj.item_price F)).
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
End Qddl.
Module Qddm.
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
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa1D Qgn Qa0X QfC Qbu Qap QaA Qbe QbQ QcL.
Import QdIq Qddl QbY.
Definition slow {F}(s:state 64 F):N:=match FLOOKUP(locals s)YeK with Some(Val(panSem.Word w)) =>if bool_decide(w=n2w 1)then 41500000000000 else 0|_=>0 end.
Lemma slow_max {F}(s:state 64 F):slow s<=41500000000000.
Proof. unfold slow;destruct(FLOOKUP(locals s)YeK)as[[[w]| |]|];try destruct(bool_decide(w=n2w 1));lia. Qed.
Definition other:=match snd Yis with If _ _ b=>b|_=>panLang.Skip end.
Definition other_price:N:=Eval vm_compute in match Ydr(YaN capped_prices)other with Some k=>k|None=>0 end.
Print other_price.
Lemma other_quote:Ydr(YaN capped_prices)other=Some other_price.
Proof. vm_compute;reflexivity. Qed.
Lemma other_cost {F}(s t:state 64 F)j w:Ya s YeK w ->w<>n2w 1 ->mapped s ->evaluate(snd Yis,s)=(None,t) ->source_work YF(snd Yis)s=Some j ->j<=17000000000000.
Proof.
intros M Diff Map E W.
assert(G:eval s(Cmp Equal(Var Local YeK)(panLang.Const(n2w 1)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ M);destruct(bool_decide(w=n2w 1))eqn:D;[apply(proj1(bool_decide_spec _))in D;contradiction|reflexivity]. }
assert(A:evaluate(snd Yis,s)=evaluate(other,s))by(apply Ym2;exact G).
rewrite A in E.
destruct(YaD YF other s)as[k K].
assert(B:@Yb9 F YF other other_price)by exact(YeF _(capped_prices_sound F)_ _ other_quote).
pose proof(B s None t k Map E ltac:(discriminate)K)as L.
change(source_work YF(If(Cmp Equal(Var Local YeK)(panLang.Const(n2w 1)))YaHd other)s=Some j)in W.
rewrite YaW in W;cbn[work_layer]in W;rewrite G in W;cbn[negb]in W.
rewrite YaW in K;rewrite K in W;change(Some(4+k)=Some j)in W.
assert(J:j=4+k)by congruence;rewrite J;apply N.le_trans with(4+other_price);[apply N.add_le_mono_l;exact L|vm_compute;discriminate].
Qed.
End Qddm.
Module Qddn.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL Qmb QsF QdIn QdZV Qddh QdZY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import Qddj.
Definition string_item:spec:=fun _ _ kx kr=> (forall k,k<=item_cost ->kx k) /\ (forall v w' k,k<=1000 ->kr v w' k) /\ (forall p n t w' k,k<=item_cost ->kr(panSem.RStruct[ValWord(n2w 1);p;n;t])w' k).
Lemma item_decl:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Yfq,priced].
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
End Qddn.
Module Qddo.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW QhL Qmb QbQ QsF QdIn QdZV Qddh QdZY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import Qddj Qddn QdTp Qddl.
Definition pair_piece:prog 64:=match Yh guestFn__decode_step with|Dec _ _ _(Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(Dec _ _ _(Seq(If _ q _)_))))))=>q|_=>Skip end.
Definition fee f:=match YaN capped_prices(strlit f)with Some n=>n|None=>0 end.
Definition nib:=Eval vm_compute in fee "compact_to_nibbles".
Definition leaf:=Eval vm_compute in fee "node_new_leaf".
Definition scratch:=Eval vm_compute in fee "scratch_alloc".
Print nib. Print leaf. Print scratch.
Definition charges:specs:=[(strlit "rlp_item",string_item);(strlit "mpt_fail",fails 10); (strlit "compact_to_nibbles",Yfq nib);(strlit "node_new_leaf",Yfq leaf);(strlit "scratch_alloc",Yfq scratch)].
Theorem charges_ok F:@specs_ok F charges.
Proof.
apply specs_cons;[exact(string_ok F)|apply specs_cons;[exact(mpt_fail_ok F)|]].
assert(Dcompact_to_nibbles:exists ps sh,FLOOKUP Yi(strlit "compact_to_nibbles")=Some(ps,(Yh guestFn_compact_to_nibbles,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dcompact_to_nibbles as(pscompact_to_nibbles&shcompact_to_nibbles&Dcompact_to_nibbles).
apply specs_cons;[refine(YuY F _ _ _ _ _ Dcompact_to_nibbles(capped_prices_sound F _ _ _ _ _ Dcompact_to_nibbles _));vm_compute;reflexivity|].
assert(Dnode_new_leaf:exists ps sh,FLOOKUP Yi(strlit "node_new_leaf")=Some(ps,(Yh guestFn_node_new_leaf,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dnode_new_leaf as(psnode_new_leaf&shnode_new_leaf&Dnode_new_leaf).
apply specs_cons;[refine(YuY F _ _ _ _ _ Dnode_new_leaf(capped_prices_sound F _ _ _ _ _ Dnode_new_leaf _));vm_compute;reflexivity|].
assert(Dscratch_alloc:exists ps sh,FLOOKUP Yi(strlit "scratch_alloc")=Some(ps,(Yh guestFn_scratch_alloc,sh)))by(vm_compute;eexists;eexists;reflexivity).
destruct Dscratch_alloc as(psscratch_alloc&shscratch_alloc&Dscratch_alloc).
apply specs_cons;[refine(YuY F _ _ _ _ _ Dscratch_alloc(capped_prices_sound F _ _ _ _ _ Dscratch_alloc _));vm_compute;reflexivity|].
apply specs_nil.
Qed.
Definition pair_fee:=item_cost+nib+leaf+scratch+10000.
Ltac field_case:=match goal with|-context[EL ?i ?xs]=>is_var xs;destruct(EL i xs)as[[?]|?|? ?]end.
Theorem pair_budget F:@Yb9 F YF pair_piece pair_fee.
Proof.
refine(YqD F charges 40 _[]_(charges_ok F)_).
intros vs w L;destruct vs;[|discriminate].
unfold pair_piece;cbn[Yh guestFn__decode_step body].
open_step;unfold charges;repeat first[progress visit|progress unfold string_item,Yfq,priced|field_case].
all:unfold after,pair_fee in*;try lia.
all:match goal with|-context[EL 0[?x;?y;?z;?b]]=>change(EL 0[x;y;z;b])with x end.
all:cbn beta iota;split;[intros;split;intros;lia|intro Bad;vm_compute in Bad;discriminate].
Qed.
End Qddo.
Module Qddp.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaA QbY Qap QbP QT QN QQ.
Open Scope N_scope.
Import Qbe QmH.
Definition clean(r:option(panSem.result 64)):=match r with None|Some(panSem.Return _)=>True|_=>False end.
Definition YlM3 {F} p n:=forall(s:state 64 F)r t k,mapped s ->evaluate(p,s)=(r,t) ->clean r ->source_work YF p s=Some k ->k<=n.
Section Paths.
Context {F:Type}.
Variable marks:prog 64->option N.
Definition loop(_:exp 64)(_:prog 64):option N:=None.
Definition YlM4(xs:list(prog 64*N)):=forall p n,In(p,n)xs -> @YlM3 F p n.
Lemma separate a b:YlM4(a++b)->YlM4 a/\ YlM4 b.
Proof. unfold YlM4;intro H;split;intros;apply H;apply in_or_app;auto. Qed.
Variable callee:mlstring->option N.
Lemma YlM5 p:region_quote marks loop callee p=match marks p with Some n=>Some n|None=>YiW(YF p) (match p with|Dec _ _ _ b=>region_quote marks loop callee b|Seq a b=>Yog(region_quote marks loop callee a) (region_quote marks loop callee b) |If _ a b=>YyJ N.max(region_quote marks loop callee a) (region_quote marks loop callee b) |DecCall _ _ f _ b|panLang.Call(Some(_,Some(_,(_,b))))f _=>Yog(callee f) (region_quote marks loop callee b) |panLang.Call _ f _=>callee f|While g b=>loop g b|_=>Some 0 end)end.
Proof. destruct p;reflexivity. Qed.
Lemma YlM6 p:marked_regions marks p=match marks p with Some n=>[(p,n)]|None=>match p with|Seq a b|If _ a b=>marked_regions marks a++marked_regions marks b|Dec _ _ _ b|DecCall _ _ _ _ b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>marked_regions marks b|_=>[]end end.
Proof. destruct p;reflexivity. Qed.
Local Opaque Yi evaluate source_work.
Lemma YlM7: @Ydp F callee ->forall p n,YlM4(marked_regions marks p) ->region_quote marks loop callee p=Some n ->@YlM3 F p n.
Proof.
intros prices;fix IH 1;intros p n checked Q s r t k M E good W.
assert(Nt:r<>Some TimeOut)by(destruct r as[[]|];simpl in good;congruence).
rewrite YlM5 in Q;rewrite YlM6 in checked.
destruct(marks p)as[v|]eqn:Mark.
{ injection Q as<-;exact(checked p v(or_introl eq_refl)s r t k M E good W). }
pose proof W as full. rewrite YaW in W. destruct p;cbn beta iota in Q,checked;cbn[work_layer]in W;try solve[rewrite Q in W;injection W as<-;lia].
all:pose proof E as original;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(region_quote marks loop callee p)as[a|]eqn:A;[|discriminate Q]. injection Q as<-.
destruct(eval s e)as[v|];[destruct(bool_decide _)|];try solve[injection W as<-;lia].
rewrite<-YaW in W. match type of W with context[source_work _ _ ?entry] =>destruct(YaD YF p entry)as[j J];rewrite J in W;destruct(evaluate(p,entry))as[z u]eqn:B;injection E as<- _;pose proof(IH _ _ checked A entry _ _ j M B good J)end. injection W as<-;lia.
- destruct(separate _ _ checked)as[left right]. destruct(region_quote marks loop callee p1)as[a|]eqn:A,(region_quote marks loop callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-. destruct(evaluate(p1,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p1 s)as[j J];rewrite J in W.
+injection E as<- <-;pose proof(IH _ _ left A s _ _ _ M L good J);injection W as<-;change(1+j<=1+(a+b));lia.
+destruct(YaD YF p2 u)as[h H];rewrite H in W.
pose proof(IH _ _ left A s _ _ _ M L I J).
pose proof(IH _ _ right B u _ _ _(YI _ _ _ _ L M)E good H).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
- destruct(separate _ _ checked)as[left right]. destruct(region_quote marks loop callee p1)as[a|]eqn:A,(region_quote marks loop callee p2)as[b|]eqn:B;try discriminate Q.
injection Q as<-. destruct(eval s e)as[[[v]|fs|nm fs]|];try solve[injection W as<-;lia].
destruct(negb _);rewrite<-YaW in W;match type of E with evaluate(?q,_)=_=>destruct(YaD YF q s)as[j J];rewrite J in W;first[pose proof(IH _ _ left A s _ _ _ M E good J)|pose proof(IH _ _ right B s _ _ _ M E good J)]end;injection W as<-;lia.
- destruct(loop e p)as[a|]eqn:P;[|discriminate Q].
injection Q as<-;discriminate P.
- unfold Yhk in W. destruct(callee m)as[a|]eqn:A;destruct o as[[dst[[tag[var h]]|]]|];try discriminate Q.
all:try(destruct(region_quote marks loop callee h)as[b|]eqn:B;[|discriminate Q]);injection Q as<-.
all:destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;lia];unfold lookup_code in W,E;rewrite(proj1 M)in W,E;destruct(FLOOKUP Yi m)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia];destruct(andb _ _);[|injection W as<-;lia];destruct(clock s=?0);[injection W as<-;lia|];rewrite ?fix_clock_evaluate in E.
all:lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaD YF callee_body entry)as[j J];rewrite J in W;pose proof(prices _ _ _ _ _ L A entry _ _ _ M R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
all:destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(bool_decide(m0=tag));[destruct(FLOOKUP(eshapes s)m0)as[sh|];[destruct(bool_decide(shape_of v=sh) &&is_valid_value s Local var v)|]|];try solve[injection W as<-;lia].
match type of W with context[source_work _ h ?entry] =>destruct(YaD YF h entry)as[z H];rewrite H in W;pose proof(IH _ _ checked B entry _ _ _ mid E good H)end. injection W as<-;lia.
- destruct(callee m0)as[a|]eqn:A,(region_quote marks loop callee p)as[b|]eqn:B;try discriminate Q.
injection Q as<-. unfold Yhk in W.
destruct(OPT_MMAP _ _)as[vs|];[|injection W as<-;lia];unfold lookup_code in W,E;rewrite(proj1 M)in W,E.
destruct(FLOOKUP Yi m0)as[[ps[body ret]]|]eqn:L;[|injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia];destruct(clock s=?0);[injection W as<-;lia|].
rewrite ?fix_clock_evaluate in E. lazymatch type of W with context[evaluate(?callee_body,?entry)] =>destruct(evaluate(callee_body,entry))as[res u]eqn:R;assert(ok:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction);destruct(YaD YF callee_body entry)as[j J];rewrite J in W;pose proof(prices _ _ _ _ _ L A entry _ _ _ M R ok J)as body_bound;pose proof(YI _ _ _ _ R(M:mapped entry))as mid end.
destruct res as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as<-;lia].
destruct(andb _ _);[|injection W as<-;lia].
match type of W with context[source_work _ p ?entry] =>destruct(YaD YF p entry)as[z H];rewrite H in W;destruct(evaluate(p,entry))as[end_r end_s]eqn:T;injection E as<- _;pose proof(IH _ _ checked B entry _ _ _ mid T good H)end. injection W as<-;lia.
Qed.
End Paths.
End Qddp.
Module Qddq.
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
Import QaR Qe3 QaA QbY QT QN QdW QhL Qmb QbQ QsF QdIn QdZV Qddh QdZY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import Qddj Qddn Qddl Qddo Qddp QmH.
  Definition YlM8:=nib+leaf+scratch+10000.
Lemma YlM9 w:goes charges 40 pair_piece[]w 0(fun _=>True) (fun _ _ _=>True) (fun _ _ k=>k<=YlM8) (fun _ _ k=>k<=YlM8).
Proof.
unfold pair_piece;cbn[Yh guestFn__decode_step body].
open_step;unfold charges;repeat first[progress visit|progress unfold string_item,Yfq,priced|field_case].
all:unfold after,YlM8 in*;try exact I;try lia.
all:match goal with|-context[EL 0[?x;?y;?z;?b]]=>change(EL 0[x;y;z;b])with x end.
all:cbn beta iota;split;[intros;split;intros;exact I|intro Bad;vm_compute in Bad;discriminate].
Qed.
Lemma YlMA F:@YlM3 F pair_piece YlM8.
Proof.
intros s r t k M E G W.
assert(Nt:r<>Some TimeOut)by(intros ->;exact G).
pose proof(goes_sound charges 40(charges_ok F)pair_piece s[]_ 0 _ _ _ _ M(Yhri s) (YEC F s) (YlM9 _)r t k E Nt W)as Out.
rewrite N.add_0_l in Out.
destruct r as[[]|];try contradiction;cbn[outcome]in Out;first[destruct Out as(? &_&H);exact H|destruct Out as(? & ? &_&_&H);exact H].
Qed.
Definition YlMB(p:prog 64):option N:=match p with|DecCall x _ _ _ _=>if bool_decide(x=strlit "pi")then Some YlM8 else None|_=>None end.
Definition YlMC:N:=Eval vm_compute in match region_quote YlMB loop(YaN Qddl.capped_prices) (Yh guestFn__decode_step)with Some n=>n|None=>0 end.
Print YlMC.
Theorem YlMD F:@YlM3 F(Yh guestFn__decode_step)YlMC.
Proof.
apply(YlM7 YlMB _(Qddl.capped_prices_sound F)).
- assert(E:marked_regions YlMB(Yh guestFn__decode_step)=[(pair_piece,YlM8)])by(vm_compute;reflexivity).
rewrite E;intros q n[Eq|[]];injection Eq as<- <-;apply YlMA.
- vm_compute;reflexivity.
Qed.
End Qddq.
Module Qddr.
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
Import QT Q8U.
Import Ast.
Import Parameters.
Import Qa1D Qgn Qa0X QfC Qbu Qap QaA Qbe QbQ QcL QdbU Qddm.
Import QdIq Qddl QbY.
Import extra.
Import Qddq QdZV.
Lemma YlME {F} name sh f args q(s t:state 64 F)k:evaluate(DecCall name sh f args q,s)=(None,t) ->source_work YF(DecCall name sh f args q)s=Some k ->exists vs body ls rt val mid final i j,lookup_code(code s)f vs=Some(body,(ls,rt)) /\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\ source_work YF body(set_locals ls(dec_clock s))=Some i/\ evaluate(q,set_var name val(set_locals(locals s)mid))=(None,final) /\ source_work YF q(set_var name val(set_locals(locals s)mid))=Some j/\ k=YF(DecCall name sh f args q)+i+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(OPT_MMAP(eval s)args)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:C;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
destruct(evaluate(q,_))as[r final]eqn:Q;injection E as ->_.
destruct(YaD YF body(set_locals ls(dec_clock s)))as(i&I).
lazymatch type of Q with evaluate(_,?st)=_=>destruct(YaD YF q st)as(j&J)end.
rewrite I,J in W;injection W as<-.
eexists vs,body,ls,rt,_,mid,final,i,j;repeat split;try eassumption;lia.
Qed.
Lemma YlMF {F}(s t:state 64 F)j:Ya s YeK(n2w 1) ->mapped s ->evaluate(snd Yis,s)=(None,t) ->source_work YF(snd Yis)s=Some j ->j<=30500000000000.
Proof.
intros M Map E W.
rewrite(YaHe _ M)in E.
destruct(YaD YF YaHd s)as[k K].
assert(J:j=4+k).
{ change(source_work YF(If(Cmp Equal(Var Local YeK)(panLang.Const(n2w 1)))YaHd other)s=Some j)in W.
rewrite YaW in W;cbn[work_layer]in W;rewrite(branch_guard _ _ _ _ M)in W.
rewrite YaW in K;change(YiW 4(work_layer YF(source_work YF)YaHd s)=Some j)in W.
rewrite K in W;injection W;auto. }
destruct(YlME _ _ _ _ _ _ _ _ E K)as(vs&b&ls&sh&v&u&z&i&h&L&R&I&T&H&B).
rewrite(proj1 Map)in L.
destruct(table_body _ _ _ _ _[(strlit "db",One);(strlit "p",One);(strlit "n",One)] (Yh guestFn__decode_step) (Comb[One;One])L ltac:(vm_compute;reflexivity))as[->_].
pose proof(YlMD F(set_locals ls(dec_clock s))_ _ _ Map R ltac:(exact Logic.I)I)as Cost.
assert(End:@Yb9 F YF decode_tail 1000).
{ assert(Q:exists n,Ydr(YaN capped_prices)decode_tail=Some n/\ n<=1000)by(vm_compute;eexists;split;[reflexivity|discriminate]).
destruct Q as(n&Q&A);intros a r c k' P Run G X;exact(N.le_trans _ _ _(YeF _(capped_prices_sound F)_ _ Q a r c k' P Run G X)A). }
pose proof(YI _ _ _ _ R(Map:mapped(set_locals ls(dec_clock s))))as U.
pose proof(End(set_var(strlit "d")v(set_locals(locals s)u))_ _ _ U T ltac:(discriminate)H)as Tail.
change(k=YF YaHd+i+h)in B.
assert(S:YF YaHd<=100)by(vm_compute;discriminate).
assert(C:YlMC<=30400000000000)by(vm_compute;discriminate).
lia.
Qed.
End Qddr.
Module Qdds.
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
Import Qa1D Qgn Qa0X Qa0Y QfC Qa1J Qbu Qap QaA Qbe QdKZ QdKY QdKa QcL Qc6 QdbR QdbU Qddm.
Import QdbO Qddc Qddd QdIq Qddl QdbV QbY Qddr.
Definition YlMG(mode:N):N:=if mode=? 1 then 420 else 130.
Lemma other_exit {F} res(s t:state 64 F)j w:Ya s YeK w ->w<>n2w 1 ->mapped s ->evaluate(snd Yis,s)=(res,t) ->res<>Some TimeOut ->source_work YF(snd Yis)s=Some j ->j<=12900000000000.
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
Import QdbO Qddc Qddd.
Lemma scan_floor:floor_ok(snd Yis)=true.
Proof. vm_compute;reflexivity. Qed.
Section Funding.
Context {F:Type}.
Variable C price:N.
Hypothesis Paid:@Yb9 F YF(snd Yis)price.
Hypothesis Fits:price<=41900000000000/\ 1600000000000<=C.
Hypothesis Positive:0<C.
Definition bank(n:N):=C*(n+16)/16.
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
assert(Bill:j+YF witness_scan<=100000000000*YlMG mode).
{ assert(S:YF witness_scan<=100)by(vm_compute;discriminate).
unfold YlMG;destruct(mode=?1)eqn:Test;[lia|].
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
assert(Due:YlMG mode<=pending mode+130)by(unfold YlMG,pending;destruct(mode=?1);lia).
pose proof(N.mul_le_mono_r _ _(YlMG mode)High).
pose proof(N.mul_le_mono_l _ _ C Due).
unfold tally,residual;nia. }
assert(Exit:j+owed C res u<=bank(tally(residual hp)frames mode)+0).
{ unfold owed;destruct(resumes res)eqn:R;[destruct(Room eq_refl)as(L&_);pose proof(N.mul_le_mono_l _ _ C L);lia|lia]. }
destruct res as[exit|].
+destruct exit;try exact Exit;exfalso;exact(YaHw _ _ Body).
+destruct(funded_progress(dec_clock z)u hp fp sp root frames mode Config Body)as(d&Lt&Next).
assert(S:0<YF witness_scan)by(vm_compute;reflexivity).
assert(Step:j+YF witness_scan<=100000000000*Qddc.charge mode u).
{ unfold Qddc.charge;unfold YlMG in Bill;destruct(mode=?1)eqn:One.
{ apply N.eqb_eq in One;subst mode.
destruct Config as(Map&_&_&_&Md&_).
pose proof(YlMF(dec_clock z)u j Md Map Body J).
assert(Small:YF witness_scan<=100)by(vm_compute;discriminate);lia. }
destruct(mode=?0)eqn:Z;[|exact Bill].
destruct(bool_decide(Ya u YeK(n2w 2)))eqn:U;[|exact Bill].
apply N.eqb_eq in Z;subst mode;apply bool_decide_spec in U.
destruct Config as(Map&_&_&_&Md&_).
pose proof(YlHH(dec_clock z)u j Md U Map Body J).
assert(Small:YF witness_scan<=100)by(vm_compute;discriminate);lia. }
assert(Spend:bank d+(j+YF witness_scan)<=bank(tally(residual hp)frames mode)).
{ unfold bank;apply N.div_le_lower_bound;[discriminate|].
pose proof(N.mul_div_le(C*(d+16))16 ltac:(discriminate)).
pose proof(N.mul_le_mono_l _ _ C Lt).
pose proof(N.mul_le_mono_r _ _(Qddc.charge mode u)High);nia. }
exists(bank d);fold witness_scan;split;[lia|split].
*split;[exact(proj2(Room eq_refl))|exists d;auto].
*lia.
Qed.
End Funding.
End Qdds.
Module Qddt.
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
Import QaR Qe3 QaA QbY Qap QT QN Qbu QdW Qmb QbQ QsF QdIn QdZV Qddh QdZY.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import Qddj Qddn Qddo QmH QJ QdIq Qddl.
Definition at_pair(p:prog 64):option N:=match p with|DecCall x _ _ _ _=>if bool_decide(x=strlit "pi")then Some pair_fee else None|_=>None end.
Definition no_loop(_:exp 64)(_:prog 64):option N:=None.
Definition step_fee:N:=Eval vm_compute in match region_quote at_pair no_loop(YaN Qddl.capped_prices) (Yh guestFn__decode_step)with Some n=>n|None=>0 end.
Print step_fee.
Lemma step_checked:region_quote at_pair no_loop(YaN Qddl.capped_prices) (Yh guestFn__decode_step)=Some step_fee/\ marked_regions at_pair(Yh guestFn__decode_step)=[(pair_piece,pair_fee)].
Proof. vm_compute;split;reflexivity. Qed.
Theorem step_work F:@Yb9 F YF(Yh guestFn__decode_step)step_fee.
Proof.
destruct step_checked as(Q&Mark).
intros s r t k M.
refine(Y4f at_pair no_loop(YaN Qddl.capped_prices) (fun _(_:state 64 F)=>True) (fun _=>true)_ _ _ _ _ _ Q s r t k I M).
- intros;exact I.
- intros f ps b sh n D P u v w j _;exact(Qddl.capped_prices_sound F _ _ _ _ _ D P u v w j).
- apply YSN;intros q n In;rewrite Mark in In;destruct In as[Eq|[]];injection Eq as<- <-.
intros u v w j _;exact(pair_budget F u v w j).
- vm_compute;repeat split.
Qed.
End Qddt.
Module Qddu.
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
Import Qgn Qa0X Qa0Y QfC Qa1J Qbu Qap QaA Qbe QbQ QdKZ QdKY QcL Qc6.
Import panProps.
Import QdbO Qddc Qddd Qdds QbY.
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
Import QtT QdIq Qddl Qddt QoO.
Definition pair_table:=Qddl.capped_prices|+ (strlit "_decode_step",step_fee).
Lemma pair_env F:@Ydp F(YaN pair_table).
Proof.
unfold pair_table;refine(YlN _ _ _ _ _ _(Qddl.capped_prices_sound F)_(step_work F));vm_compute;reflexivity.
Qed.
Definition decoder_row:N:=Eval vm_compute in match Ydr(YaN pair_table)(snd Yis)with Some k=>k|None=>0 end.
Print decoder_row.
Lemma decoder_row_checked:Ydr(YaN pair_table)(snd Yis)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition witness_rate:N:=1600000000000.
Definition body_allowance C:=YF witness_scan+28*C.
Lemma witness_funded {F} C(s:state 64 F)hp fp sp:witness_rate<=C ->mapped s ->has_heap s ->YaH s hp fp sp ->YbA hp fp sp ->Yeh C s(Yh guestFn__decode_witness_node_body) (body_allowance C+100).
Proof.
intros Big M H P O.
assert(Paid:@Yb9 F YF(snd Yis)decoder_row)by exact(YeF _(pair_env F)_ _ decoder_row_checked).
assert(Fits:(decoder_row<=41900000000000/\ 1600000000000<=C) /\ 0<C).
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
unfold body_allowance;unfold bank,tally,residual in L;cbn[stack_due]in L;change(pending 1)with 306 in L;nia.
- exact(fun R=>proj2(YeC witness_scan entry t r ltac:(vm_compute;reflexivity)M H E R)).
- repeat match goal with|- context[YF ?p] =>let x:=eval vm_compute in(YF p)in change(YF p)with x end;lia.
Qed.
End Qddu.
Module Qddv.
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
Import QG QT QN Qcj Qas QcL Qddu QcN QcO Qdq.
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
End Qddv.
Module Qddw.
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
Import QbY QfM QdIq Qddu.
Definition core_name:=strlit "_decode_witness_node_body".
Definition chain_names:=List.map strlit["_decode_witness_node_mpt";"_decode_witness_node";"decode_witness_to_mpt";"mpt_from_witness"].
Definition decoder_table:=paid_table(YaN capped_prices) [(core_name,body_allowance witness_rate+100)]chain_names.
Import Qddv QcN QcO QJ QG.
Definition from_base:N:=50970446031453.
Definition decode_base:N:=50970446031347.
Definition funded_prices:=[(strlit "mpt_from_witness",from_base);(strlit "decode_witness_to_mpt",decode_base); (strlit "_decode_witness_node",44800000000158);(strlit "_decode_witness_node_mpt",44800000000125); (core_name,44800000000104)].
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
End Qddw.
Module Qddx.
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
Import QBd QyV QB5 QBM QyA QBR QB3 QfM QzC Qddw Qddu.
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
End Qddx.
Module QyC.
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
Import QCw QiX Qln QpF QcL Qka QDA QcX QtY Qf5 Quy QMm QL5 QDP Qu4 QFx QsT QMY QMN Qta QMZ QM0 Qxu.
Open Scope N_scope.
Local Opaque walk known Yb8 Yfb.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->YbF Qddu.witness_rate root start p n ->YbF lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:Qddu.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YeC p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers) ->List.Forall(Ycq lean_rate root start)Qddx.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 Qddx.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 Qddx.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import QGD QGX QtG.
Definition split_rows price m:=Yff lean_rate(known m sharp_rows)Yfb 200 YFc(Qddx.hot_rows++YkkO lean_rate m[Yeu price]).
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
Theorem marked_dispatch {F} root(start:state 64 F)gs price q:Ycq lean_rate root start(Yeu price) -> (let m:=Yb8 gs in Yyg lean_rate m(split_rows price m)split_all=Some q) ->List.Forall(Ya9 root start)gs ->Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers) ->YbF lean_rate root start(Yh guestFn_op_dispatch)q.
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
intros Sm Given;refine(Ybn _ _ _(Yae _ _(Yae _ _(Yae _ _ Given QdZQ.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds)) (Yae _ _ Qddx.hot_environment(Yae _ _ YZK undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(Ya9 YR s)YlO).
{ constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycu Qddu.witness_rate YR s(QfM.Ybu Qddx.hot_layers)).
{ intros f ps body rt n D Q;exact(YiE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycu lean_rate YR s(QfM.Ybu[(dispatch_name,done_flat)])).
{ apply Yz8.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YXZ in D;injection D as _<- _;exact(marked_dispatch _ _ YlO pre_new done_flat(QGD.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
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
End QyC.
Module Qddy.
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
Import QcN QcO Qgr QaR QbY.
Open Scope N_scope.
Import QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX QpF QdW Qf5 QcL.
Import words.
Import QGX QJl Qn9 QcN QcO QtG QdNj Quh Qxu.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import QGD.
Import Qq0 QHt.
Local Opaque grow YiY Yb8 known Yff.
Import QNz.
Lemma leaf_given {F} root(start:state 64 F):Ya9 root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(Ya9 root start)trie_given).
{ constructor;[refine(Yeq _ _ "trie_lookup" _ _ _(YdP _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Y6D root start trie_given(YFW trie_given)(strlit "ws_account_leaf") (YPo root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(Ya9 root start)extras ->Ycq lean_rate root start(strlit "ws_get_account_optional",([top],fast_price)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Yi1 root start fast_extras(fast_rows root start)) (YjR root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Theorem quick_given quick_price(checked:Yei(YiY account_rates lean_rate extras[84;85;240;245]paid_ranges)quick_price=true):YjJ Yfe ->covered_starts(fun _ _ s0 k=>YLQ QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Ybn _ _ _(Yae _ _ G(Yae _ _ Ywz QdZQ.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ya9 YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(Yeq _ _ "calculate_blob_gas_price" _ _ _(YdP _ _ _ _(QdUh.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(YkkP YR s account_rates lean_rate extras[84;85;240;245]paid_ranges quick_price Gm _(YeG _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ynw;[exact(Yi1 _ _ _ Gm)|apply YjR|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Qddy.
Module Q7u.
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
Import Qgr QaR QbY.
Open Scope N_scope.
Import QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import QGX QJl Qxu.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import Qq0 QHt.
Definition quick_price:N:=Eval vm_compute in match YiY account_rates lean_rate extras[84;85;240;245]paid_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:Yei(YiY account_rates lean_rate extras[84;85;240;245]paid_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Q7u.
Module QIR.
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
Import QCw QiX QpF QcL Qka QDA QcX QtY Qf5 Quy QMm QL5 Qu4 QFx QsT QMY QMN Qta QIy QMZ QM0 Qxu.
Open Scope N_scope.
Local Opaque walk known Yb8 Yfb.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->YbF Qddu.witness_rate root start p n ->YbF lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:Qddu.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YeC p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers) ->List.Forall(Ycq lean_rate root start)Qddx.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 Qddx.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 Qddx.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Import QGD QtG QyC QBj QBs.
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
intros Sm Given;refine(Ybn _ _ _(Yae _ _(Yae _ _(Yae _ _ Given QdZQ.done_pairs_hold) (Yae _ _ Sm scratch_inside_rounds)) (Yae _ _ Qddx.hot_environment(Yae _ _ YZK undo_inside_rounds)))).
intros input ctxt s0 k(((G&Pair) &Site&Union) &E&Logs&Undo)s t At Run M H.
specialize(G s At).
assert(Gm:List.Forall(Ya9 YR s)YlO).
{ constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycu Qddu.witness_rate YR s(QfM.Ybu Qddx.hot_layers)).
{ intros f ps body rt n D Q;exact(YiE _ _ _ _ _ _ _ At(E f ps body rt n D Q)). }
assert(P:Ycu lean_rate YR s(QfM.Ybu[(dispatch_name,done_flat)])).
{ apply Yz8.
- intros f ps body rt n D Q;discriminate Q.
- intros ps body rt D;rewrite YXZ in D;injection D as _<- _;exact(marked_dispatch _ _ YlO pre_new done_flat(QGD.pre_entry _ _ _(run_precompile_paid _ _ G(Pair s t At Run)))done_checked Gm B). }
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
End QIR.
Module Q7B.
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
Import QCw QiX Qln QpF QcL Qka QDA QcX QtY Qf5 Quy QMm QL5 QDP Qu4 QFx QsT QMY QMN Qta QMZ QM0 Qxu.
Open Scope N_scope.
Local Opaque walk known Yb8 Yfb.
Lemma hot_rate_lift {F} root(start:state 64 F)p n:floor_ok p=true ->YbF Qddu.witness_rate root start p n ->YbF lean_rate root start p n.
Proof.
intros B Pay u Site Mu H r t j Run Nt W.
destruct(Pay u Site Mu H _ _ _ Run Nt W)as(L&G).
split;[|exact G].
assert(Le:Qddu.witness_rate<=lean_rate)by(vm_compute;discriminate).
unfold owed in*;destruct(resumes r)eqn:R;[|nia].
pose proof(proj1(YeC p u t r B Mu H Run R));nia.
Qed.
Lemma hot_valid {F} root(start:state 64 F):Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers) ->List.Forall(Ycq lean_rate root start)Qddx.hot_rows.
Proof.
intros Env;constructor;[|constructor;[|constructor]].
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sstore")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj1 Qddx.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
- intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "op_sload")=Some(ps,(body,sh)))in D.
pose proof(Env _ _ _ _ _ D(proj2 Qddx.hot_prices_checked))as P.
assert(B:floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(hot_rate_lift root start body _ B P s Site M H).
Qed.
Definition split_rows m:=Yff lean_rate(known m sharp_rows)Yfb 200 YFc(Qddx.hot_rows++Ykf0 lean_rate m).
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
Theorem marked_dispatch {F} root(start:state 64 F)gs q: (let m:=Yb8 gs in Yyg lean_rate m(split_rows m)split_all=Some q) ->List.Forall(Ya9 root start)gs ->Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers) ->YbF lean_rate root start(Yh guestFn_op_dispatch)q.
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
intros Sm Given;refine(Ybn _ _ _(Yae _ _(Yae _ _ Given(Yae _ _ Sm scratch_inside_rounds)) (Yae _ _ Qddx.hot_environment(Yae _ _ YZK undo_inside_rounds)))).
intros input ctxt s0 k((G&Site&Union) &E&Logs&Undo)s At M H.
specialize(G s At).
assert(Gm:List.Forall(Ya9 YR s)YlO).
{ constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail G)]. }
assert(B:Ycu Qddu.witness_rate YR s(QfM.Ybu Qddx.hot_layers)).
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
End Q7B.
Module Qddz.
Import QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA QeI.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QAZ QgA Qet.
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
Import Qg1 Qfg QcU QN QaI.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qki Qdu QcL QfM QtY QpF.
Open Scope N_scope.
Import ListNotations.
Import QI3 Qfg.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QfM QyC QMO QdXa Qddy Q7u QIR.
Import Quh Qxu Q7B.
Definition low_total:N:=Eval vm_compute in ledger_total 98 quick_price done_exit revert_exit YCx(YCx+98).
Theorem low_frames:YjJ Yfe ->YAy lean_rate(Yh guestFn_run_frames)low_total.
Proof.
intros G;change low_total with(ledger_total 98 quick_price done_exit revert_exit YCx(YCx+98)).
refine(system_rated_frames _ _ _ _ _ _(quick_given quick_price Q7u.checked G)(revert_dear Ywz G)(finished_dear Ywz G));vm_compute;discriminate.
Qed.
End Qddz.
Module Qde0.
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
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Open Scope N_scope.
Import Qyh QJ QBV.
Import QkB Ql7 Qfc FrameIterationWork.
Import QiX Qln QdW Qf5 QcL.
Import words.
Import QGX QJl Qxu.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import Qq0 QHt.
Local Opaque grow YiY Yb8 known Yff.
Import QNz.
Import ListNotations.
Definition auth_names:=List.map(fun f=>(strlit f,tops f)) ["get_pre_state_account_optional";"get_pre_state_account";"get_account_optional";"get_account";"account_exists";"validate_authorization_checks";"set_code";"increment_nonce"].
Definition base_names:=List.firstn 6 auth_names.
Definition base_rates:=Yff lean_rate(known(Yb8 extras)sharp_rows)Yfb 200 base_names[(strlit "htab_set",([top;top;top],QdVM.YL2));(strlit "get_code",([top;top],QdaE.code_price));(strlit "ws_get_account_optional",([top],fast_price))].
Definition base_walk:=walk lean_rate(known(Yb8 extras)sharp_rows)Yfb base_rates 200[].
  Definition tail_price:N:=Eval vm_compute in match base_walk QdaF.code_tail with Some x=>x|None=>0 end.
Print tail_price.
Definition account_price:N:=Eval vm_compute in match base_walk(Yh guestFn_get_account)with Some x=>x|None=>0 end.
Print account_price.
Definition copy_flat:N:=3825909825733.
Definition nonce_price:N:=Eval vm_compute in match base_walk QdaF.nonce_tail with Some x=>x|None=>0 end.
Print nonce_price.
Definition code_row:N:=Eval vm_compute in QdaF.YlF6+(84+(tail_price-lean_rate*32)).
Definition nonce_row:N:=Eval vm_compute in QdaF.YlF7+(account_price+(1+(copy_flat+(nonce_price-lean_rate*56)))).
Definition auth_rates:=(strlit "set_code",([top;top;top],code_row))::(strlit "increment_nonce",([top],nonce_row))::base_rates.
Definition auth_walk:=walk lean_rate(known(Yb8 extras)sharp_rows)Yfb auth_rates 200[].
Import QcL QdaH QkB.
Definition auth_byte:N:=2000000000000.
Lemma tail_checked:base_walk QdaF.code_tail=Some tail_price.
Proof. vm_cast_no_check(eq_refl(Some tail_price)). Qed.
Lemma account_checked:base_walk(Yh guestFn_get_account)=Some account_price.
Proof. vm_cast_no_check(eq_refl(Some account_price)). Qed.
Lemma nonce_checked:base_walk QdaF.nonce_tail=Some nonce_price.
Proof. vm_cast_no_check(eq_refl(Some nonce_price)). Qed.
Lemma copy_checked:QHh.Yx3 YlFI QdaF.nonce_copy=Some copy_flat.
Proof. vm_cast_no_check(eq_refl(Some copy_flat)). Qed.
Lemma alloc_checked:YaN YlFI(strlit "alloc")=Some 84.
Proof. vm_cast_no_check(eq_refl(Some 84)). Qed.
Lemma code_code:body_of(FLOOKUP Yi(strlit "set_code"))=Yh guestFn_set_code.
Proof. vm_compute;reflexivity. Qed.
Lemma nonce_code:body_of(FLOOKUP Yi(strlit "increment_nonce"))=Yh guestFn_increment_nonce.
Proof. vm_compute;reflexivity. Qed.
Lemma account_code:body_of(FLOOKUP Yi(strlit "get_account"))=Yh guestFn_get_account.
Proof. vm_compute;reflexivity. Qed.
End Qde0.
Module Qde1.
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
Import QQ Qap QaA QT QU QN QdP QNL QaR QwQ QAh QyN Qej Qem Qae QaK Q1H Qad Qr7 QZ Qbc Qab Qa37 QdJq Qc6 QAK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdJt QdLd QdLf QXj QD2 QdTQ QbA1 Q7e QaR QwQ Qbc.
Definition short_walk_price:N:=4+46*(2+4194304).
Theorem short_walk {F}(s t:state 64 F)nodes bits(next:word 64)tag root d k:YqP s nodes bits(fun i=>0<w2n i<w2n next)tag ->Ya s(strlit "nodes")nodes ->Ya s(strlit "d")d ->w2n d<=w2n bits ->Ya s(strlit "n")root -> (root=n2w 0 \/0<w2n root<w2n next) ->w2n next<=4194304 ->evaluate(Ys0,s)=(None,t) ->source_work YF Ys0 s=Some k ->k<=short_walk_price.
Proof.
intros O B D Cut I L Small E W.
assert(Tick:clock s<=2+4194304+clock t).
{ destruct L as[->|L].
- rewrite insert_shape,evaluate_eqn in E;cbn[evaluate_body YCO eval]in E;rewrite I in E.
cbn[ValWord word_cmp]in E;destruct(bool_decide _)eqn:Z in E;[injection E as<-;lia|vm_compute in Z;discriminate].
- pose proof(Yl4H s nodes bits next tag root d _ t O B D Cut I L E ltac:(discriminate));lia. }
destruct(Ya4d YF(YCO(strlit "n"))YJO 42(proj2 insert_prices)s)as(j&Loop&Bound).
pose proof(YaDS _ _ _ _ _ Loop)as Work.
change(source_work YF Ys0 s=Some j)in Work;rewrite W in Work;injection Work as<-.
rewrite<-insert_shape in Bound;rewrite(proj1 insert_prices),E in Bound;cbn[snd]in Bound;unfold short_walk_price;lia.
Qed.
Theorem scratch_setup_credit {F} (s t:state 64 F)tail nodes root ret k bits(idx:word 64)tag d:YqP s nodes bits(fun i=>0<w2n i<w2n idx)tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->w2n idx<=4194304 ->Ya s(strlit "d")d ->w2n d<=w2n bits ->mapped s ->eval s(YxP 40)=Some(ValWord nodes) ->eval s(YxP 56)=Some(ValWord root) ->evaluate(YFY tail,s)=(Some(panSem.Return ret),t) ->source_work YF(YFY tail)s=Some k ->exists(u fin:state 64 F)h,mapped u/\ Yl u=Yl s/\ FLOOKUP(locals u)(strlit "t")=FLOOKUP(locals s)(strlit "t") /\ FLOOKUP(locals u)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\ evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ source_work YF tail u=Some h/\ room t=room fin/\ k<=13+short_walk_price+h.
Proof.
intros O Live Small D Cut M Nodes Root E W.
destruct(YPd _ _ _ _ _ _ _ _ E W)as(n&last&a&Read&Body&A&R1& ->).
change(eval s(YxP 40)=Some n)in Read;rewrite Nodes in Read;injection Read as<-.
destruct(YPd _ _ _ _ _ _ _ _ Body A)as(zero&next&b& [= <-] &More&B&R2& ->).
destruct(YPd _ _ _ _ _ _ _ _ More B)as(i&fin&c&Read&Run&C&R3& ->).
change(eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YxP 56)=Some i)in Read.
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YxP 56)=eval s(YxP 56))by(unfold YxP;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as<-.
set(entry:=YabR s nodes root)in*.
destruct(YaaU _ _ _ _ _ _(@YacT F)Run C)as(u&j&h&Loop&J&End&H& ->).
pose proof(short_walk entry u nodes bits idx tag root d j O ltac:(unfold entry,YabR;apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]])ltac:(unfold entry,YabR;repeat(apply Yat;[discriminate|]);exact D)Cut(YaT _ _ _)Live Small Loop J)as Cost.
pose proof(proj1(YacS(strlit "t")Ys0 eq_refl entry u _ Loop)I)as Obs.
pose proof(proj1(YacS(strlit "value")Ys0 eq_refl entry u _ Loop)I)as Val.
unfold YacO in Obs,Val;pose proof(f_equal fst Obs)as Frame;pose proof(f_equal snd Obs)as Table;pose proof(f_equal snd Val)as Value;cbn[fst snd]in Frame,Table,Value.
unfold entry,YabR in Table,Value;cbn[set_var set_locals locals]in Table,Value;try rewrite !FLOOKUP_UPDATE in Table;try rewrite !FLOOKUP_UPDATE in Value.
exists u,fin,h;split;[exact(YI _ entry _ _ Loop M)|split;[exact Frame|split;[exact Table|split;[exact Value|split;[exact End|split;[exact H|]]]]]].
split;[congruence|].
change(5+(2+(5+(1+(j+h))))<=13+short_walk_price+h);lia.
Qed.
Definition scratch_insert_fee size:=option_map(fun p=>8+p+(13+short_walk_price)+(1300+96*Yt6 size)) (Yab7 size).
Theorem scratch_new_key_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price tag:YqP s nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n idx)tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->w2n idx<=4194304 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "klen") (n2w size) ->size*8<dimword 64 ->Yao s tab 56 root ->Ydt s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->Ynt s tab keys nodes order pos size stride cap ->scratch_insert_fee size=Some price ->evaluate(YacU,s)=(Some(panSem.Return ret),t) ->source_work YF YacU s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros O Live Small M T V K Wbit(Dr&R)Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_insert_fee in Quote;destruct(Yab7 size)as[p|]eqn:Price;try discriminate Quote.
change(Some(8+p+(13+short_walk_price)+(1300+96*Yt6 size))=Some price)in Quote.
assert(P:price=8+p+(13+short_walk_price)+(1300+96*Yt6 size))by congruence.
destruct(YkZE _ _ _ _ _ _ _ M K Wbit Price E W)as(cont&z&d&j&Same&D&Bound&Map&Setup&J&R1&Search).
set(st:=set_clock(clock cont) (set_var(strlit "d") (ValWord d)s))in*.
assert(Ts:Ya st(strlit "t")tab)by(unfold st,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof Layout as(_&_&_&_&_&_&_&_&_& (Dn&N) &_).
rewrite Same in Setup,J,D,Map.
destruct(scratch_setup_credit st z Ykg nodes root ret j(n2w size*n2w 8)%w idx tag d O Live Small D ltac:(rewrite word_mul_n2w,w2n_n2w,N.mod_small;assumption)Map(Ydv st tab 40 nodes Ts Dn N) (Ydv st tab 56 root Ts Dr R)Setup J)as(u&fin&h&Mu&Frame&Tu&Vu&Alloc&H&R2&Prefix).
change(Yl u=Yl s)in Frame.
assert(Mem:memory u=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Globals:globals u=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Tu':Ya u(strlit "t")tab)by(unfold Ya;rewrite Tu;exact Ts).
assert(Vu':FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Vu;unfold st;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Hu:Ydt u tab(n2w 0)idx cap stride)by(unfold Ydt,Yj in*;rewrite Mem,Dom;exact Head).
assert(Lu:Ynt u tab keys nodes order pos size stride cap)by(unfold Ynt,Yao,Yj in*;rewrite Mem,Dom;exact Layout).
destruct(Yf5Q cap stride Cap Wide)as(Fit&Large).
assert(Lo:scratch_room u tab heap cap)by(unfold scratch_room,Yao,Yj in*;rewrite Mem,Dom;exact Low).
pose proof Lu as(_&_&_&_&Sz&_& (D0&Len) &_).
pose proof(Ykjq u fin tab heap idx cap stride size ret h keys nodes order pos value Mu Tu' Hu ltac:(unfold Yn;rewrite Globals;exact Hp)Lo Limit D0 Len ltac:(change(cap<18446744073709551616);lia)Sz Fit Large Next Pos Lu Vu' Alloc H rate Rate)as Cost.
assert(Eq:room u=room s)by(unfold room;rewrite Globals;reflexivity).
rewrite R1,R2,<-Eq;lia.
Qed.
End Qde1.
Module Qde2.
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
Import QQ Qap QaA QT QU QN QbA1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QaR Qem Qae QaK Qab Qad Qe3 QbY QQd Qc6 QcL QdJu Qde1 QdLd QXj.
Definition scratch_compare_fee size:=match scratch_insert_fee size with Some rest=>Yaca size rest|None=>None end.
Theorem scratch_occupied_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price tag:YqP s nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n idx)tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->0<w2n idx<=4194304 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "klen") (n2w size) ->size*8<dimword 64 ->Yao s tab 56 root ->Ydt s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->Ynt s tab keys nodes order pos size stride cap ->scratch_compare_fee size=Some price ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->source_work YF Yr0 s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros Link Live Num M T V K Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_compare_fee in Quote;destruct(scratch_insert_fee size)as[rest|]eqn:R;try discriminate Quote.
assert(Fit:size+32<dimword 64)by(change(dimword 64)with 18446744073709551616 in*;lia).
eapply(YkZI s t size rest price ret k rate ltac:(exists 0,heap;split;[exact Hp|lia])M K Fit);[|exact Quote|exact E|exact W].
intros fuel val u h;cbv zeta;intros Run Work;set(cont:=set_clock fuel(set_var(strlit "eq")val s))in*.
refine(scratch_new_key_credit cont u tab heap idx size stride keys nodes order pos cap root value ret h rest tag Link Live(proj2 Num)M _ _ _ Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout R Run Work rate Rate).
all:unfold cont,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
End Qde2.
Module Qde3.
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
Import QQ Qap QaA QT QU QN QdTO QbA1.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QaR QhR Qbc Qem Qae QaK Qab Qad Qib Qr7 QZ QrI Qbe QlH Qe3 QbY QeL QxM Qn4 Qej QdJr QdJq Qc6 QcL QAK QdJw QdLd QdLe Qde2 QXj QD2.
Lemma scratch_publish_credit {F} (s t:state 64 F)tab heap idx size stride cap ret k rate:96<=rate ->mapped s ->Ya s(strlit "t")tab ->Ydt s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->Yao s tab 0(n2w size) ->cap<dimword 64 ->size+32<dimword 64 ->Yj8 cap stride ->Ykk cap stride ->evaluate(Ysx,s)=(Some(panSem.Return ret),t) ->source_work YF Ysx s=Some k ->k+rate*room t<=655+96*Yt6 size+rate*room s.
Proof.
intros Rate Map T Head Hp Low Lim[Dom Cell]Small Size Fits Large E W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&b&ls&rt&val&z&u&j&h&A&L&Call&J&Tail&H&Last& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals s) (strlit "key")), (FLOOKUP(locals s) (strlit "value"));try discriminate A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Map),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(Ykjn entry z tab heap idx cap stride size val j Map eq_refl Head Hp Low Lim Dom Cell Small Size Fits Large Call J rate Rate)as Bound.
pose proof(YI _ _ _ _ Call(Map:mapped entry))as Mz.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(YeF Yvu Yzf _ _ YaaK st _ _ _ Mz Tail ltac:(discriminate)H)as Publish end.
assert(Hs:has_heap entry)by(exists 0,heap;split;[exact Hp|lia]).
pose proof(proj2(YeC(Yh guestFn_htab_new_leaf)entry z _ ltac:(vm_compute;reflexivity)Map Hs Call eq_refl))as Hz.
lazymatch type of Tail with evaluate(?q,?st)=_=>pose proof(N.mul_le_mono_l _ _ rate(proj1(YeC q st u _ ltac:(vm_compute;reflexivity)Mz Hz Tail eq_refl)))as Drop end.
change(rate*room u<=rate*room z)in Drop.
rewrite Last;change(4+(j+h)+rate*room u<=655+96*Yt6 size+rate*room entry);lia.
Qed.
Definition scratch_set_fee size:=option_map(fun comparison=>18+180355139+N.max(5+(655+96*Yt6 size)) (6+comparison)) (scratch_compare_fee size).
Theorem scratch_set_credit {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price tag:YqP s nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n idx)tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->0<w2n idx<=4194304 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yao s tab 56 root ->Ydt s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->Ynt s tab keys nodes order pos size stride cap ->scratch_set_fee size=Some price ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YF(Yh guestFn_htab_set)s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros Link Live Num M T V Root Head Hp Low Lim Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold scratch_set_fee in Quote;destruct(scratch_compare_fee size)as[cmp|]eqn:Cmp;try discriminate Quote.
change(Some(18+180355139+N.max(5+(655+96*Yt6 size)) (6+cmp))=Some price)in Quote.
assert(P:price=18+180355139+N.max(5+(655+96*Yt6 size)) (6+cmp))by congruence.
pose proof Layout as(_&_&_&Width&_&_&Len&_).
pose proof(Yf5Q cap stride Cap Wide)as Fits.
assert(Small:cap<dimword 64/\ size+32<dimword 64/\ size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;split;[lia|split;nia]).
destruct(YPd _ _ _ _ _ _ _ _ E W)as(len&u&a&Read&Body&A&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv s tab 0 _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(YPd _ _ _ _ _ _ _ _ Body A)as(v&mid&b&_&B&J&R2& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(bind_credit _ _ _ _ _ _ _ _ _ B J)as(vs&body&ls&sh&val&z&u2&j&h&Args&L&Call&Cost&Tail&H&R3& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Tb in Args;destruct(FLOOKUP(locals before)(strlit "key"));try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Price:j<=180355139).
{ pose proof Layout as(_&_&_&_&_&_&_&_&_&Ns&_).
pose proof(lookup_ticks entry z tab(n2w size)nodes root idx tag val ltac:(reflexivity)Len Ns Root Link Live(proj1 Num)Call)as Tick.
refine(Yl4D _(1+4194304)_ entry z _ _ _ _ Call Cost);[vm_compute;reflexivity|lia]. }
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(YPd _ _ _ _ _ _ _ _ Tail H)as(keyptr&last&h1&_&End&H1&R4& ->).
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(Mem:memory st0=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs st0=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Map:mapped st0)by exact(YI _ entry _ _ Call M).
assert(Ts:Ya st0(strlit "t")tab)by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Vs:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Len0:Ya st0(strlit "klen") (n2w size))by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hu:Ydt st0 tab(n2w 0)idx cap stride)by(unfold Ydt,Yj in*;rewrite Mem,Dom;exact Head).
assert(Hp0:Yn st0 heap)by(unfold Yn;rewrite Gl;exact Hp).
assert(Slots:forall off w,Yao s tab off w ->Yao st0 tab off w)by(unfold Yao,Yj;intros;rewrite Mem,Dom;assumption).
assert(Lu:Ynt st0 tab keys nodes order pos size stride cap)by(unfold Ynt,Yao,Yj in*;rewrite Dom,Mem;exact Layout).
assert(Lo:scratch_room st0 tab heap cap)by(unfold scratch_room,Yao,Yj in*;rewrite Mem,Dom;exact Low).
assert(Li:YqP st0 nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n idx)tag)by(unfold YqP,Ylx,Qbc.YfR in*;rewrite Mem,Dom;exact Link).
pose proof(YkZM st0 last ret h1(655+96*Yt6 size)cmp rate(fun u n=>scratch_publish_credit st0 u tab heap idx size stride cap ret n rate Rate Map Ts Hu Hp0 Lo Lim(Slots _ _ Len) (proj1 Small) (proj1(proj2 Small)) (proj1 Fits) (proj2 Fits)) (fun u n Run Work=>scratch_occupied_credit st0 u tab heap idx size stride keys nodes order pos cap root value ret n cmp tag Li Live Num Map Ts Vs Len0(proj2(proj2 Small)) (Slots _ _ Root)Hu Hp0 Lo Lim Min Next Pos Cap Wide Lu Cmp Run Work rate Rate)End H1)as Branch.
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
rewrite R1,R2,R3,R4,<-Same;change(5+(5+(3+(j+(5+h1))))+rate*room last<=price+rate*room st0);lia.
Qed.
End Qde3.
Module Qde4.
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
Import QQ Qap QaA QT QU QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdP QaR Qab Qe3 QbY Qc6 QcL QdLd QD2 Qde3.
Definition scratch_fee:N:=373309044.
Lemma scratch_sizes size:size=20 \/size=52 ->exists p,scratch_set_fee size=Some p/\p<=scratch_fee.
Proof. intros[->| ->];(eexists;split;[vm_compute;reflexivity|vm_compute;discriminate]). Qed.
Theorem deletion_set_credit {F}(s t:state 64 F)tab keys nodes ord cap size stride value ret k rate:cap<=4194304 ->YnC s tab keys nodes ord cap size stride ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->96<=rate ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YF(Yh guestFn_htab_set)s=Some k ->k+rate*room t<=scratch_fee+rate*room s.
Proof.
intros Origin(ks&ns&os&pos&next&root&tag&c& (Link&Head&Lay&Slot) &_&_&Shape&Next&_&Min&Cap&Wide&_&Sizes&Al&Hi& (heap&Hp&_&Lim) &Place)M T V Rate E W.
assert(Pos:w2n pos<c)by(clear -Shape Min Next;destruct Shape as[(_&_&Z)|(_&N)];lia).
assert(Lo:scratch_room s tab heap c).
{ pose proof Lay as((End&_&_&Apart&_) &_&_&_&_&_&_&_&_&Ns&_).
split;[exact Hi|split;[exact End|exists ns;split;[exact Ns|split;[exact Al|split;[exact Apart|]]]]].
destruct Place as[(_&_&_&_&P)|(_&_&B&hp&Ptr&L&_)].
- left;exact P.
- rewrite Hp in Ptr;injection Ptr as<-;right;lia. }
assert(Live:root=n2w 0 \/0<w2n root<w2n next)by(destruct Shape as[(_&A&_)|(A&_)];auto).
assert(Num:0<w2n next<=4194304).
{ split;[destruct Shape as[(A&_)|(A&_)];lia|].
destruct Place as[(_&_&_&Eq&_)|(A&B&C&h&_&U&L)].
- lia.
- assert(S20:20<=stride)by(pose proof Lay as(_&_&_&Wid&_);clear -Sizes Wid;destruct Sizes as[-> | ->];lia).
pose proof(N.mul_le_mono_l _ _(c+1)S20)as Mul.
change(2701131776<=w2n ks)in A;change(w2n h<=2952790016)in L;clear -A B C U L Mul Next;lia. }
destruct(scratch_sizes _ Sizes)as(p&P&Bound).
pose proof(scratch_set_credit s t tab heap next size stride ks ns os pos c root value ret k p tag Link Live Num M T V Slot Head Hp Lo Lim Min Next Pos Cap Wide Lay P E W rate Rate)as Cost.
exact(N.le_trans _ _ _ Cost(proj1(N.add_le_mono_r _ _ _)Bound)).
Qed.
End Qde4.
Module Qde5.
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
Import QT QN QU Qaz QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QbAH Qeg QT7.
Import Parameters.
Import Qdk Qnr Qau Qc6 QcL QbY Qap QaA QJ.
Open Scope N_scope.
Import QD2 Qde4 QlP.
Definition scratch_setters {F} root(start:state 64 F):=forall u,reached root start YIe u ->exists tab ks ns os c size stride,code start=Yi/\Ya start(strlit "dst")tab/\c<=4194304/\YnC u tab ks ns os c size stride/\ root=Yh guestFn_htab_union_into.
Theorem union_write_credit {F} root(start s t:state 64 F)k rate:scratch_setters root start ->reached root start YIe s ->mapped s ->96<=rate ->evaluate(YIe,s)=(None,t) ->source_work YF YIe s=Some k ->k+rate*room t<=373309054+rate*room s.
Proof.
intros P At M Rate Run Work.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")YbkR(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(Ykw _ _ _ _ Run))]. }
destruct(P s At)as(tab&ks&ns&os&c&size&stride&Code&Dst&Origin&Ready& ->).
set(en:=set_locals ls(dec_clock s))in*.
destruct(YbkW start en tab Code Dst(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Entry)))as(caller&key&val&_&T&K&V&_).
destruct(YaD YF(Yh guestFn_htab_set)en)as(j&J).
pose proof(deletion_set_credit en z tab ks ns os c size stride(Word val)rv j rate Origin Ready M T V Rate Exec J)as Cost.
unfold scratch_fee in Cost.
unfold YIe in Work;rewrite YaW in Work;cbn[work_layer]in Work;unfold Yhk in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(Ykw _ _ _ _ Run)),Exec,J in Work;injection Work as<-.
change(6+(j+0)+rate*room z<=373309054+rate*room en);lia.
Qed.
End Qde5.
Module Qde6.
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
Import QT QN QQ QlH.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDs QaZ QbAH Qeg QT7 QI4.
Import Parameters.
Import Qnr Qau Qc6 QcL QbY Qap QaA QJ.
Open Scope N_scope.
Import Qde5 Qbe.
Lemma select_credit {F} root(start s t:state 64 F)k rate:scratch_setters root start ->reached root start item_if s ->mapped s ->96<=rate ->evaluate(item_if,s)=(None,t) ->source_work YF item_if s=Some k ->k+rate*room t<=373309059+rate*room s.
Proof.
intros P A M Rate E W;rewrite guard_shape in A,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W.
destruct(eval s item_guard)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ YIe Skip s w G))as At.
destruct(negb _).
- rewrite<-YaW in W.
destruct(YaD YF YIe s)as(j&J);rewrite J in W;injection W as<-.
pose proof(union_write_credit root start s t j rate P At M Rate E J).
change(5+j+rate*room t<=373309059+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as<-;injection W as<-.
change(6+rate*room s<=373309059+rate*room s);lia.
Qed.
Lemma item_seq_credit {F} root(start s t:state 64 F)k rate:scratch_setters root start ->reached root start YMs s ->mapped s ->96<=rate ->evaluate(YMs,s)=(None,t) ->source_work YF YMs s=Some k ->k+rate*room t<=373309064+rate*room s.
Proof.
intros P A M Rate E W;rewrite Ybkc in A,E,W.
destruct(Ya1 _ _ _ _ E)as(u&L&R).
rewrite YaW in W;cbn[work_layer]in W;rewrite L,<- !YaW in W.
destruct(YaD YF item_if s)as(j&J).
destruct(YaD YF Ybka u)as(h&H).
rewrite J,H in W;injection W as<-.
pose proof(select_credit root start s u j rate P(reached_child _ _ _ _ _ _ A(seq_left_run _ _ _))M Rate L J).
pose proof(YeF Yvu Yzf Ybka 4 eq_refl u _ _ h(YI _ _ _ _ L M)R ltac:(discriminate)H).
assert(Same:room t=room u)by(unfold room;rewrite(proj2(Yb8O Ybka eq_refl _ _ R));reflexivity).
change(1+(j+h)+rate*room t<=373309064+rate*room s);rewrite Same;lia.
Qed.
Theorem row_credit {F} root(start s t:state 64 F)k rate:scratch_setters root start ->reached root start YCU s ->mapped s ->has_heap s ->96<=rate ->evaluate(YCU,s)=(None,t) ->source_work YF YCU s=Some k ->k+rate*room t<=373309120+rate*room s.
Proof.
intros P At M Heap Rate E W;rewrite Ybkb in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "src");Var Local(strlit "i")]b ls rt).
{exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
rewrite(proj1 M)in L;lookup_merge_table_body L(Yh guestFn_htab_item).
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(_,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
apply Bool.andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of E with context[evaluate(YMs,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YMs,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaD YF(Yh guestFn_htab_item)entry)as(j&J);rewrite J in W.
destruct(YaD YF YMs cont)as(h&H);rewrite H in W;injection W as<-.
assert(C:reached root start YMs cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
pose proof(item_seq_credit root start cont u h rate P C(YI _ _ _ _ B M)Rate Q H).
pose proof(YeF Yvu Yzf(Yh guestFn_htab_item)53 eq_refl entry _ _ j M B ltac:(discriminate)J).
assert(D:rate*room cont<=rate*room s)by(exact(N.mul_le_mono_l _ _ rate(proj1(YeC(Yh guestFn_htab_item)entry z _ eq_refl M Heap B eq_refl)))).
change(3+(j+h)+rate*room u<=373309120+rate*room s);lia.
Qed.
End Qde6.
Module Qde7.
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
Import QT QN QU QmX QQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QaDs QdB QaO QbAH Qeg QT7.
Import Parameters.
Import Qnr Qau QcL QbY QJ.
Open Scope N_scope.
Import Qde5 Qbe QcZ QcE Qde6 QdL4 QdJG QVM.
Import lemmas.
Definition scan_guard:exp 64:=Cmp Less(Var Local(strlit "i")) (Var Local(strlit "cap")).
Definition union_scan:=While scan_guard YCU.
Theorem scan_credit {F} root(start s:state 64 F)count rate:scratch_setters root start ->reached root start union_scan s ->mapped s ->has_heap s ->96<=rate ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->Yeh rate s union_scan(union_step+4+373309124*YGz count).
Proof.
intros P A M H Rate Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YCU).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
assert(Falls:falls_through body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)fuel=>Ya st bound count/\ exists i,Ya st index_key i/\ fuel=Ye6 count-Ye6 i).
refine(paid_early_exit rate root start scan_guard body Inv 373309120 union_step _ _ _(YGz count)s A M H _).
- apply Ys1;[vm_compute;reflexivity|].
intros x r t k _;exact(@YeF F _ YLu _ _ union_step_checked x r t k).
- intros x r t k R Map Hp E[->| ->]Work.
+exact(row_credit root start x t k rate P R Map Hp Rate E Work).
+exfalso;exact(YiI body Falls _ _ _ E).
- intros st fuel flag res u _ Ms(Nval&i&Ival& ->)G NZ Live B Good.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:Ye6 i<Ye6 count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
destruct res as[res|];[destruct res;try lia;exfalso;exact(YiI body Falls _ _ _ B)|].
pose proof(YhZ index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YQT i 1(Ye6 count)Lt ltac:(rewrite N.add_0_r;unfold Ye6;apply N.mod_lt;discriminate))as Step.
exists(Ye6 count-Ye6(i+n2w 1)%w);split;[lia|].
split;[unfold Ya;rewrite(Ybf bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w;auto.
- split;[exact Count|exists(n2w 0);auto].
Qed.
End Qde7.
Module Qde8.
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
Import QQ Qap QaA QT QU QN QdP QNL QaR QwQ QAh QyN Qej Qem Qae QaK Q1H Qad Qr7 QZ Qbc Qab Qa37 QdJq Qc6 QAK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdJt QdLd QdLf QXj QD2 QdTQ QbA1 Q7e QaR QwQ Qbc.
  Definition step_walk(n:N):N:=4+46*(2+n).
Theorem YlMH {F}(s t:state 64 F)nodes bits(next:word 64)tag root d k:YqP s nodes bits(fun i=>0<w2n i<w2n next)tag ->Ya s(strlit "nodes")nodes ->Ya s(strlit "d")d ->w2n d<=w2n bits ->Ya s(strlit "n")root -> (root=n2w 0 \/0<w2n root<w2n next) ->w2n next<=4194304 ->evaluate(Ys0,s)=(None,t) ->source_work YF Ys0 s=Some k ->k<=step_walk(w2n next).
Proof.
intros O B D Cut I L Small E W.
assert(Tick:clock s<=2+w2n next+clock t).
{ destruct L as[->|L].
- rewrite insert_shape,evaluate_eqn in E;cbn[evaluate_body YCO eval]in E;rewrite I in E.
cbn[ValWord word_cmp]in E;destruct(bool_decide _)eqn:Z in E;[injection E as<-;lia|vm_compute in Z;discriminate].
- pose proof(Yl4H s nodes bits next tag root d _ t O B D Cut I L E ltac:(discriminate));lia. }
destruct(Ya4d YF(YCO(strlit "n"))YJO 42(proj2 insert_prices)s)as(j&Loop&Bound).
pose proof(YaDS _ _ _ _ _ Loop)as Work.
change(source_work YF Ys0 s=Some j)in Work;rewrite W in Work;injection Work as<-.
rewrite<-insert_shape in Bound;rewrite(proj1 insert_prices),E in Bound;cbn[snd]in Bound;unfold step_walk;lia.
Qed.
Theorem YlMI {F} (s t:state 64 F)tail nodes root ret k bits(idx:word 64)tag d:YqP s nodes bits(fun i=>0<w2n i<w2n idx)tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->w2n idx<=4194304 ->Ya s(strlit "d")d ->w2n d<=w2n bits ->mapped s ->eval s(YxP 40)=Some(ValWord nodes) ->eval s(YxP 56)=Some(ValWord root) ->evaluate(YFY tail,s)=(Some(panSem.Return ret),t) ->source_work YF(YFY tail)s=Some k ->exists(u fin:state 64 F)h,mapped u/\ Yl u=Yl s/\ FLOOKUP(locals u)(strlit "t")=FLOOKUP(locals s)(strlit "t") /\ FLOOKUP(locals u)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\ evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ source_work YF tail u=Some h/\ room t=room fin/\ k<=13+step_walk(w2n idx)+h.
Proof.
intros O Live Small D Cut M Nodes Root E W.
destruct(YPd _ _ _ _ _ _ _ _ E W)as(n&last&a&Read&Body&A&R1& ->).
change(eval s(YxP 40)=Some n)in Read;rewrite Nodes in Read;injection Read as<-.
destruct(YPd _ _ _ _ _ _ _ _ Body A)as(zero&next&b& [= <-] &More&B&R2& ->).
destruct(YPd _ _ _ _ _ _ _ _ More B)as(i&fin&c&Read&Run&C&R3& ->).
change(eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YxP 56)=Some i)in Read.
assert(Eq:eval(set_var(strlit "p") (ValWord(n2w 0)) (set_var(strlit "nodes") (ValWord nodes)s)) (YxP 56)=eval s(YxP 56))by(unfold YxP;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as<-.
set(entry:=YabR s nodes root)in*.
destruct(YaaU _ _ _ _ _ _(@YacT F)Run C)as(u&j&h&Loop&J&End&H& ->).
pose proof(YlMH entry u nodes bits idx tag root d j O ltac:(unfold entry,YabR;apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]])ltac:(unfold entry,YabR;repeat(apply Yat;[discriminate|]);exact D)Cut(YaT _ _ _)Live Small Loop J)as Cost.
pose proof(proj1(YacS(strlit "t")Ys0 eq_refl entry u _ Loop)I)as Obs.
pose proof(proj1(YacS(strlit "value")Ys0 eq_refl entry u _ Loop)I)as Val.
unfold YacO in Obs,Val;pose proof(f_equal fst Obs)as Frame;pose proof(f_equal snd Obs)as Table;pose proof(f_equal snd Val)as Value;cbn[fst snd]in Frame,Table,Value.
unfold entry,YabR in Table,Value;cbn[set_var set_locals locals]in Table,Value;try rewrite !FLOOKUP_UPDATE in Table;try rewrite !FLOOKUP_UPDATE in Value.
exists u,fin,h;split;[exact(YI _ entry _ _ Loop M)|split;[exact Frame|split;[exact Table|split;[exact Value|split;[exact End|split;[exact H|]]]]]].
split;[congruence|].
change(5+(2+(5+(1+(j+h))))<=13+step_walk(w2n idx)+h);lia.
Qed.
Definition YlMJ n size:=option_map(fun p=>8+p+(13+step_walk n)+(1300+96*Yt6 size)) (Yab7 size).
Theorem YlMK {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price tag:YqP s nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n idx)tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->w2n idx<=4194304 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "klen") (n2w size) ->size*8<dimword 64 ->Yao s tab 56 root ->Ydt s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->Ynt s tab keys nodes order pos size stride cap ->YlMJ(w2n idx)size=Some price ->evaluate(YacU,s)=(Some(panSem.Return ret),t) ->source_work YF YacU s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros O Live Small M T V K Wbit(Dr&R)Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold YlMJ in Quote;destruct(Yab7 size)as[p|]eqn:Price;try discriminate Quote.
change(Some(8+p+(13+step_walk(w2n idx))+(1300+96*Yt6 size))=Some price)in Quote.
assert(P:price=8+p+(13+step_walk(w2n idx))+(1300+96*Yt6 size))by congruence.
destruct(YkZE _ _ _ _ _ _ _ M K Wbit Price E W)as(cont&z&d&j&Same&D&Bound&Map&Setup&J&R1&Search).
set(st:=set_clock(clock cont) (set_var(strlit "d") (ValWord d)s))in*.
assert(Ts:Ya st(strlit "t")tab)by(unfold st,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof Layout as(_&_&_&_&_&_&_&_&_& (Dn&N) &_).
rewrite Same in Setup,J,D,Map.
destruct(YlMI st z Ykg nodes root ret j(n2w size*n2w 8)%w idx tag d O Live Small D ltac:(rewrite word_mul_n2w,w2n_n2w,N.mod_small;assumption)Map(Ydv st tab 40 nodes Ts Dn N) (Ydv st tab 56 root Ts Dr R)Setup J)as(u&fin&h&Mu&Frame&Tu&Vu&Alloc&H&R2&Prefix).
change(Yl u=Yl s)in Frame.
assert(Mem:memory u=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Globals:globals u=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Tu':Ya u(strlit "t")tab)by(unfold Ya;rewrite Tu;exact Ts).
assert(Vu':FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Vu;unfold st;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Hu:Ydt u tab(n2w 0)idx cap stride)by(unfold Ydt,Yj in*;rewrite Mem,Dom;exact Head).
assert(Lu:Ynt u tab keys nodes order pos size stride cap)by(unfold Ynt,Yao,Yj in*;rewrite Mem,Dom;exact Layout).
destruct(Yf5Q cap stride Cap Wide)as(Fit&Large).
assert(Lo:scratch_room u tab heap cap)by(unfold scratch_room,Yao,Yj in*;rewrite Mem,Dom;exact Low).
pose proof Lu as(_&_&_&_&Sz&_& (D0&Len) &_).
pose proof(Ykjq u fin tab heap idx cap stride size ret h keys nodes order pos value Mu Tu' Hu ltac:(unfold Yn;rewrite Globals;exact Hp)Lo Limit D0 Len ltac:(change(cap<18446744073709551616);lia)Sz Fit Large Next Pos Lu Vu' Alloc H rate Rate)as Cost.
assert(Eq:room u=room s)by(unfold room;rewrite Globals;reflexivity).
rewrite R1,R2,<-Eq;lia.
Qed.
End Qde8.
Module Qde9.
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
Import Qej Qbe QlH Qae QhS Qad Qr7 Qa6 Qbb Qgv Qem Qn4 QyN QaK.
Import Qa37 QNL QAh QQd QaBx QaBD QaBB QT QN QU Qao Qab Qax QrI QdP QZ QlW QeU Qbc QQ QaR Qap QaA QfC Qqm QJ.
Import alignment.
Import Qbc Qae Qad Qej Qn4 Qbb QU Qao QaK Qar QZ Qa6 Qr7 QN QT Qnr QQ QbA1 QeU.
Import Parameters SourceSemantics.
Import Qem.
Import QeU Qa6 Qar QQ Qap QaA QT QU QN QbA1 QdP QNL QaR Qbc QAh QyN Qej Qem Qae QaK Qax Qab Qn4 Qad Qr7 QZ Qa37 QrI Qbe QlH Qe3 QbY.
Import QXj Q2b Q7P QQd Qa2x QD2 QdJr Qc6 QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma YlML {F}(s fin:state 64 F)(tab keys nodes ord pos next root d:word 64)live tag size stride cap value ret f g:Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbZ nodes i(n2w k))) ->w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->size*8<dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->YqP s nodes(n2w size*n2w 8)%w live tag ->live root ->Yao s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->w2n d<size*8 ->evaluate(YFY Ykg,set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) ->Yj fin tab 64=panSem.Word(next+n2w 1+n2w 1)%w.
Proof.
intros Lay Head KN Mapped Nx Ps Small Bsz Live O Lr Rs M T V Dsm New.
pose proof Lay as(Dist&_&_&_&_&_&_&_&_&Ns&_).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(Yf4M pre fin Ykg nodes root(n2w size*n2w 8)%w live tag d ret O Lr ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Bits;lia) (Ydv _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(Ydv _ _ _ _ Tp(proj1 Rs)(proj2 Rs))New)as(u&fin2& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
destruct(Yf4v u fin2 tab keys nodes ord pos next i p d root size stride cap value ret live tag ltac:(change(Ynt(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)ltac:(change(Ydt(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head)KN ltac:(intros j k Bj In;change(memaddrs(Yl u)(YbZ nodes j(n2w k)));rewrite Fr;exact(Mapped j k Bj In))Nx Ps Small Live ltac:(change(YqP(Yl u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)Li Lp ltac:(rewrite Bits;lia)ltac:(change(Yao(Yl u)tab 56 root);rewrite Fr;exact Rs)Mu Tu Du Vu I P Tail)as(Lf&Hf&Yf&Rf&Df).
change(Yj(Yl fin)tab 64=panSem.Word(next+n2w 1+n2w 1)%w);rewrite<-End;exact(proj2(Hf 64 _(or_intror(or_introl eq_refl)))).
Qed.
Lemma YlMM {F}(s fin:state 64 F)(tab keys nodes ord pos next root d heap:word 64)live tag size stride cap value ret f g:Ynt s tab keys nodes ord pos size stride cap ->Ydt s tab(n2w 0)next cap stride ->YU keys((cap+1)*stride)nodes((cap+1)*32) -> (forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(YbZ nodes i(n2w k))) ->w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->size*8<dimword 64 ->Yn s heap ->sourceBase<=w2n heap ->w2n heap<=w2n Yy ->w2n Yy<=w2n tab ->aligned 3 nodes -> ((w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->Yj8 cap stride ->Ykk cap stride -> (forall i,live i ->0<w2n i<w2n next) ->YqP s nodes(n2w size*n2w 8)%w live tag ->live root ->Yao s tab 56 root ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->w2n d<size*8 ->evaluate(YFY Ykg,set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) ->Yj fin tab 64=panSem.Word(next+n2w 1+n2w 1)%w.
Proof.
intros Lay Head KN Mapped Nx Cap1 Ps Small Bsz Hp Base Lim Hi An Place Fit Large Live O Lr Rs M T V Dsm New.
pose proof Lay as(Dist&_&_&_&_&_&_&_&_&Ns&_).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(Yf4M pre fin Ykg nodes root(n2w size*n2w 8)%w live tag d ret O Lr ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Bits;lia) (Ydv _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(Ydv _ _ _ _ Tp(proj1 Rs)(proj2 Rs))New)as(u&fin2& (i&p&I&Li&P&Lp) &Fr&Keep&Tail&End).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Hpu:Yn u heap)by(unfold Yn;change(FLOOKUP(globals(Yl u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
destruct(Yf5J u fin2 tab keys nodes ord pos next i p d root heap size stride cap value ret live tag ltac:(change(Ynt(Yl u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)ltac:(change(Ydt(Yl u)tab(n2w 0)next cap stride);rewrite Fr;exact Head)KN Nx Cap1 Ps Small Hpu Base Lim Hi An Place Fit Large Live ltac:(change(YqP(Yl u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)Li Lp ltac:(rewrite Bits;lia)ltac:(change(Yao(Yl u)tab 56 root);rewrite Fr;exact Rs)Mu Tu Du Vu I P Tail)as(ns&os&hp&Arr&Lf&Hf&Yf&Rf&Df).
change(Yj(Yl fin)tab 64=panSem.Word(next+n2w 1+n2w 1)%w);rewrite<-End;exact(proj2(Hf 64 _(or_intror(or_introl eq_refl)))).
Qed.
Theorem YlMN {F} (s t:state 64 F)a b size p ret k rate:has_heap s ->mapped s ->Ya s(strlit "key")b ->eval s Ypd=Some(ValWord a) ->Ya s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->YXT size=Some p ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->source_work YF Yr0 s=Some k ->k+rate*room t<=8+p+19+rate*room s \/exists f u h,evaluate(YacU,set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))=(Some(panSem.Return ret),u) /\ source_work YF YacU(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))=Some h/\ Yl t=Yl u/\k<=8+p+6+h/\ exists g d fin,w2n d<size*8/\evaluate(YFY Ykg,set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\Yl u=Yl fin.
Proof.
intros Hs M B A Len Width Price E W;rewrite YacX in E,W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W)as(vs&body&ls&sh&val&z&u&j&h&Args&Look&Call&J&Tail&H&Same& ->).
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs2&pc2&ls2&sh2&val2&z2&u2&Args2&Look2&Call2&Tail2&Et).
rewrite Args in Args2;injection Args2 as<-;rewrite Look in Look2;injection Look2 as<- <- <-;rewrite Call in Call2;injection Call2 as<- <-;rewrite Tail in Tail2;injection Tail2 as<-.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b))in B;change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size)))in Len;rewrite A,B,Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Fit:size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
pose proof(YaZm entry size p j Price eq_refl Fit J)as Cmp.
pose proof(Y0T entry z _(proj1 M)Call)as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s))by(apply YaXv;[reflexivity|exact Frame]).
assert(Frames:Yl t=Yl u)by(rewrite Et;reflexivity).
rewrite Recover in Tail,H;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s))in*.
assert(Mp:mapped pre)by exact M.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val)by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold YacW in Tail,H;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
rewrite YaW in H;cbn[work_layer]in H;rewrite(evaluate_eqn(If _ _ _))in H;cbn[evaluate_body]in H.
unfold YacV in Tail,H;cbn[eval]in Tail,H;rewrite V in Tail,H;destruct val as[[w]| | ];try discriminate Tail.
cbn[ValWord word_cmp]in Tail,H;destruct(bool_decide(w=n2w 0))eqn:Zero.
- apply bool_decide_spec in Zero;subst w;right.
change(evaluate(YacU,pre)=(Some(panSem.Return ret),u))in Tail.
change(negb(bool_decide((if negb true then n2w 1 else n2w 0:word 64)=n2w 0)))with false in H;cbn iota in H;rewrite(evaluate_eqn panLang.Skip)in H;cbn[evaluate_body]in H.
rewrite<-YaW in H;destruct(YaD YF YacU pre)as(h1&H1);rewrite H1 in H;injection H as<-.
assert(Key:eval pre Ypd=Some(ValWord a))by(unfold pre,Ypd in*;cbn[eval extra.OPT_MMAP set_clock set_var set_locals locals]in*;rewrite !FLOOKUP_UPDATE;exact A).
assert(Bp:Ya pre(strlit "key")b)by(change(Ya(set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "key")b);apply Yat;[discriminate|exact B]).
assert(Lp:Ya pre(strlit "klen")(n2w size))by(change(Ya(set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "klen")(n2w size));apply Yat;[discriminate|exact Len]).
pose proof(YbZ0 entry z a b size M eq_refl eq_refl eq_refl Width Call)as D.
destruct(Ybb5 pre u(YFY Ykg)a b size ret M Bp Key Lp ltac:(destruct Width as[->| ->];reflexivity) (YbYx pre entry _ _ _ eq_refl D)Tail)as(d&g&fin&Small&Run&Fr).
exists(clock cont),u,h1;split;[exact Tail|split;[exact H1|split;[exact Frames|split;[|exists g,d,fin;auto]]]].
change(8+(j+(1+(5+h1)))<=8+p+6+h1);lia.
- left;change(negb(bool_decide((if negb false then n2w 1 else n2w 0:word 64)=n2w 0)))with true in Tail,H;cbn iota in Tail,H.
destruct(evaluate(YR4,pre))as[[rr|]fin]eqn:Up;[injection Tail as -> <-|contradiction(YacY _ _ Up)].
rewrite<-YaW in H;destruct(YaD YF YR4 pre)as(h1&H1);rewrite H1 in H;injection H as<-.
pose proof(YeF _ Yzf _ _ YacZ pre _ _ _ Mp Up ltac:(discriminate)H1).
pose proof(N.mul_le_mono_l _ _ rate(proj1(YeC YR4 pre fin _ ltac:(vm_compute;reflexivity)Mp Hs Up eq_refl)))as Drop.
rewrite Same;change(rate*room fin<=rate*room s)in Drop;change(8+(j+(1+(4+h1)))+rate*room fin<=8+p+19+rate*room s);lia.
Qed.
End Qde9.
Module QdeA.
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
Import QAK Qae QhS Qad Qr7 Qa6 QaZ Qbb Qgv Qem QaK QhR.
Import QQd QT QN QU Qao Qab Qib QrI QdP QZ QlW Qbc QQ QaR Qap QaA QfC Qqm QJ.
Import alignment.
Import Qbc Qae Qad Qbb QU Qao QaK QZ Qa6 Qr7 QN QT Qnr QQ QbA1 QhR.
Import Parameters SourceSemantics.
Import Qem QaZ.
Import Qa6 QQ Qap QaA QT QU QN QdTO QbA1 QdP QaR QhR Qbc Qem Qae QaK Qab Qad Qib Qr7 QZ QrI Qe3 QbY.
Import Q2b QQd QdJr QdJq QdJu Qc6 QcL QAK QdJw QdLd QXj QD2 QbQ QkF Qde8.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Lemma YlMO m:YaJw(Yh guestFn_htab_find_leaf)m=Some(24+43*m).
Proof.
unfold YaJw;assert(Q:loop_prices YF(Yh guestFn_htab_find_leaf)=Some(24,43))by(vm_compute;reflexivity).
rewrite Q;reflexivity.
Qed.
Definition YlMP n size:=match YlMJ n size with Some rest=>Yaca size rest|None=>None end.
Theorem YlMQ {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price tag:YqP s nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n idx)tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->0<w2n idx<=4194304 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "klen") (n2w size) ->size*8<dimword 64 ->Yao s tab 56 root ->Ydt s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->Ynt s tab keys nodes order pos size stride cap ->YlMP(w2n idx)size=Some price ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->source_work YF Yr0 s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros Link Live Num M T V K Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold YlMP in Quote;destruct(YlMJ(w2n idx)size)as[rest|]eqn:R;try discriminate Quote.
assert(Fit:size+32<dimword 64)by(change(dimword 64)with 18446744073709551616 in*;lia).
eapply(YkZI s t size rest price ret k rate ltac:(exists 0,heap;split;[exact Hp|lia])M K Fit);[|exact Quote|exact E|exact W].
intros fuel val u h;cbv zeta;intros Run Work;set(cont:=set_clock fuel(set_var(strlit "eq")val s))in*.
refine(YlMK cont u tab heap idx size stride keys nodes order pos cap root value ret h rest tag Link Live(proj2 Num)M _ _ _ Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout R Run Work rate Rate).
all:unfold cont,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.
Definition YlMR n size:=option_map(fun comparison=>18+(67+43*n)+N.max(5+(655+96*Yt6 size)) (6+comparison)) (YlMP n size).
Theorem YlMS {F} (s t:state 64 F)tab heap idx size stride keys nodes order pos cap root value ret k price tag:YqP s nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n idx)tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->0<w2n idx<=4194304 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yao s tab 56 root ->Ydt s tab(n2w 0)idx cap stride ->Yn s heap ->scratch_room s tab heap cap ->w2n heap<=w2n Yy ->2<=cap ->w2n idx<=cap ->w2n pos<cap ->cap<134217728 ->stride<1048576 ->Ynt s tab keys nodes order pos size stride cap ->YlMR(w2n idx)size=Some price ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YF(Yh guestFn_htab_set)s=Some k ->forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros Link Live Num M T V Root Head Hp Low Lim Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold YlMR in Quote;destruct(YlMP(w2n idx)size)as[cmp|]eqn:Cmp;try discriminate Quote.
change(Some(18+(67+43*w2n idx)+N.max(5+(655+96*Yt6 size)) (6+cmp))=Some price)in Quote.
assert(P:price=18+(67+43*w2n idx)+N.max(5+(655+96*Yt6 size)) (6+cmp))by congruence.
pose proof Layout as(_&_&_&Width&_&_&Len&_).
pose proof(Yf5Q cap stride Cap Wide)as Fits.
assert(Small:cap<dimword 64/\ size+32<dimword 64/\ size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;split;[lia|split;nia]).
destruct(YPd _ _ _ _ _ _ _ _ E W)as(len&u&a&Read&Body&A&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv s tab 0 _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(YPd _ _ _ _ _ _ _ _ Body A)as(v&mid&b&_&B&J&R2& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(bind_credit _ _ _ _ _ _ _ _ _ B J)as(vs&body&ls&sh&val&z&u2&j&h&Args&L&Call&Cost&Tail&H&R3& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Tb in Args;destruct(FLOOKUP(locals before)(strlit "key"));try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Price:j<=(67+43*w2n idx)).
{ pose proof Layout as(_&_&_&_&_&_&_&_&_&Ns&_).
pose proof(lookup_ticks entry z tab(n2w size)nodes root idx tag val ltac:(reflexivity)Len Ns Root Link Live(proj1 Num)Call)as Tick.
pose proof(Yl4D _(1+w2n idx)_ entry z _ _(YlMO _)Tick Call Cost);lia. }
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(YPd _ _ _ _ _ _ _ _ Tail H)as(keyptr&last&h1&_&End&H1&R4& ->).
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(Mem:memory st0=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs st0=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Map:mapped st0)by exact(YI _ entry _ _ Call M).
assert(Ts:Ya st0(strlit "t")tab)by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Vs:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Len0:Ya st0(strlit "klen") (n2w size))by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hu:Ydt st0 tab(n2w 0)idx cap stride)by(unfold Ydt,Yj in*;rewrite Mem,Dom;exact Head).
assert(Hp0:Yn st0 heap)by(unfold Yn;rewrite Gl;exact Hp).
assert(Slots:forall off w,Yao s tab off w ->Yao st0 tab off w)by(unfold Yao,Yj;intros;rewrite Mem,Dom;assumption).
assert(Lu:Ynt st0 tab keys nodes order pos size stride cap)by(unfold Ynt,Yao,Yj in*;rewrite Dom,Mem;exact Layout).
assert(Lo:scratch_room st0 tab heap cap)by(unfold scratch_room,Yao,Yj in*;rewrite Mem,Dom;exact Low).
assert(Li:YqP st0 nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n idx)tag)by(unfold YqP,Ylx,Qbc.YfR in*;rewrite Mem,Dom;exact Link).
pose proof(YkZM st0 last ret h1(655+96*Yt6 size)cmp rate(fun u n=>Qde3.scratch_publish_credit st0 u tab heap idx size stride cap ret n rate Rate Map Ts Hu Hp0 Lo Lim(Slots _ _ Len) (proj1 Small) (proj1(proj2 Small)) (proj1 Fits) (proj2 Fits)) (fun u n Run Work=>YlMQ st0 u tab heap idx size stride keys nodes order pos cap root value ret n cmp tag Li Live Num Map Ts Vs Len0(proj2(proj2 Small)) (Slots _ _ Root)Hu Hp0 Lo Lim Min Next Pos Cap Wide Lu Cmp Run Work rate Rate)End H1)as Branch.
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
rewrite R1,R2,R3,R4,<-Same;change(5+(5+(3+(j+(5+h1))))+rate*room last<=price+rate*room st0);lia.
Qed.
End QdeA.
Module QdeB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab Qib QrI QdP QZ.
Import asm.
Import QlW Qbc QQ QaR Qap QaA QfC Qqm QJ.
Import alignment.
Import Qbc Qae Qbb QU Qao QaK QZ Qa6 Qr7 QN QT Qnr QQ QbA1.
Import Parameters SourceSemantics.
Import QXj QyN Qbc QQ QeL QQd QNL QAh Qab QrI QxM Q2b QPh.
Import SourceAllocation.
Import QhS Qao Qbb Qgv.
Import Qa6 QQ Qap QaA QT QU QN QdTO QbA1 QdP QNL QaR Qbc QAh QyN Qae QaK Qab Qib Qr7 QZ QrI Qe3 QbY.
Import Q2b Qa2x.
Import QQd QeL QxM Qc6 QcL QXj QD2 Qde9.
Import QXj QD2 Qde9 QdeA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YlMT {F} key sh e q(s t:state 64 F)out k:evaluate(Dec key sh e q,s)=(Some(panSem.Return out),t) ->source_work YF(Dec key sh e q)s=Some k ->exists v u j,eval s e=Some v/\ evaluate(q,set_var key v s)=(Some(panSem.Return out),u) /\ source_work YF q(set_var key v s)=Some j/\ Yl t=Yl u/\ k=1+operand_steps e+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite YaW in W;cbn[work_layer]in W.
destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
set(entry:=set_locals _ s)in*;rewrite<-YaW in W.
destruct(YaD YF q entry)as(j&J);rewrite J in W.
destruct(evaluate(q,entry))as[r u]eqn:R;injection E as -> <-;injection W as<-.
exists v,u,j;auto.
Qed.
Lemma YlMU {F} key sh f es q(s t:state 64 F)out k:evaluate(DecCall key sh f es q,s)=(Some(panSem.Return out),t) ->source_work YF(DecCall key sh f es q)s=Some k ->exists vs b ls rt val z u j h,extra.OPT_MMAP(eval s)es=Some vs/\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ source_work YF b(set_locals ls(dec_clock s))=Some j/\ let cont:=set_var key val(set_locals(locals s)z)in evaluate(q,cont)=(Some(panSem.Return out),u) /\ source_work YF q cont=Some h/\ Yl t=Yl u/\ k=YF(DecCall key sh f es q)+(j+h).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(b,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set(cont:=st)in*end.
destruct(evaluate(q,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaD YF b entry)as(j&J);rewrite J in W.
destruct(YaD YF q cont)as(h&H);rewrite H in W;injection W as<-.
exists vs,b,ls,rt,v,z,u,j,h;repeat split;assumption.
Qed.
  Theorem YlMV {F}(s t:state 64 F)(tab keys nodes ord pos next root b:word 64)tag size stride cap value ret k rate p:Ynt s tab keys nodes ord pos size stride cap -> (size=20 \/size=52) ->cap<134217728 ->YqP s nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n next)tag ->0<w2n root<w2n next ->Yao s tab 56 root ->mapped s ->has_heap s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) -> (forall(st fin:state 64 F)f g d,Yl st=Yl s ->Ya st(strlit "t")tab ->FLOOKUP(locals st)(strlit "value")=Some(Val value) ->w2n d<size*8 ->evaluate(YFY Ykg,set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))st))))=(Some(panSem.Return ret),fin) ->Yj fin tab 64=panSem.Word(next+n2w 1+n2w 1)%w) ->YXT size=Some p ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YF(Yh guestFn_htab_set)s=Some k ->k+rate*room t<=122+p+43*w2n next+rate*room s \/Yj t tab 64=panSem.Word(next+n2w 1+n2w 1)%w.
Proof.
intros Layout Sz Cap Link Rr Root M Hs T K V Grow Price E W.
assert(Live:root=n2w 0 \/0<w2n root<w2n next)by(right;exact Rr).
assert(Num:0<w2n next)by lia.
pose proof Layout as(_&_&_&Width&_&_&Len&_).
assert(Small:cap<dimword 64/\ size+32<dimword 64/\ size*8<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YlMT _ _ _ _ _ _ _ _ E W)as(len&u&a&Read&Body&A&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv s tab 0 _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(YlMT _ _ _ _ _ _ _ _ Body A)as(v&mid&bw&RV&B&J&R2& ->).
lazymatch type of B with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(YlMU _ _ _ _ _ _ _ _ _ B J)as(vs&body&ls&sh&val&z&u2&j&h&Args&L&Call&Cost&Tail&H&R3& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Tb in Args;destruct(FLOOKUP(locals before)(strlit "key"));try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(PriceJ:j<=(67+43*w2n next)).
{ pose proof Layout as(_&_&_&_&_&_&_&_&_&Ns&_).
pose proof(lookup_ticks entry z tab(n2w size)nodes root next tag val ltac:(reflexivity)Len Ns Root Link Live Num Call)as Tick.
pose proof(Yl4D _(1+w2n next)_ entry z _ _(YlMO _)Tick Call Cost);lia. }
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(YlMT _ _ _ _ _ _ _ _ Tail H)as(keyptr&last&h1&KR&End&H1&R4& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(Mem:memory st0=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Dom:memaddrs st0=memaddrs s)by exact(f_equal(@memaddrs 64 F)Frame).
assert(Gl:globals st0=globals s)by exact(f_equal(@globals 64 F)Frame).
assert(Map:mapped st0)by exact(YI _ entry _ _ Call M).
assert(Ts:Ya st0(strlit "t")tab)by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Vs:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Len0:Ya st0(strlit "klen") (n2w size))by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hs0:has_heap st0)by(destruct Hs as(lo&hp&Hp&Rest);exists lo,hp;split;[unfold Yn in*;rewrite Gl;exact Hp|exact Rest]).
pose proof Layout as(_&_&_&_&_&_&_&_&_&Ns&_).
assert(NZ:forall i:word 64,0<w2n i<w2n next ->i<>n2w 0)by(intros i Li Eq;subst;change(w2n(n2w 0:word 64))with 0 in Li;lia).
destruct(Yf4K entry z tab(n2w size)nodes root(fun i:word 64=>0<w2n i<w2n next)tag val eq_refl Len Ns Root Link Rr Call)as(leaf&Lval&Valid&Tag).
assert(Lf:Ya st0(strlit "leaf")leaf)by(subst val;unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Kb:Ya st0(strlit "key")b)by(unfold st0,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
assert(Split:exists h2,h1=6+h2/\evaluate(Yr0,st0)=(Some(panSem.Return ret),last) /\source_work YF Yr0 st0=Some h2).
{ change(evaluate(Seq(If Ynf Ysx panLang.Skip)Yr0,st0)=(Some(panSem.Return ret),last))in End.
change(source_work YF(Seq(If Ynf Ysx panLang.Skip)Yr0)st0=Some h1)in H1.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
rewrite YaW in H1;cbn[work_layer]in H1;rewrite(evaluate_eqn(If _ _ _))in H1;cbn[evaluate_body]in H1.
assert(G:eval st0 Ynf=Some(ValWord(if bool_decide(leaf=n2w 0)then n2w 1 else n2w 0))).
{ unfold Ynf;cbn[eval];rewrite Lf;reflexivity. }
rewrite G in End,H1;destruct(bool_decide(leaf=n2w 0))eqn:Z.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
unfold ValWord in End,H1;cbn iota beta in End,H1.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End,H1;cbn iota in End,H1.
rewrite(evaluate_eqn panLang.Skip)in End,H1;cbn[evaluate_body]in End,H1.
rewrite<-YaW in H1;destruct(YaD YF Yr0 st0)as(h2&H2);rewrite H2 in H1;injection H1 as<-.
exists h2;split;[change(1+(5+h2)=6+h2);lia|split;[exact End|exact H2]]. }
assert(Rt:room t=room last)by(change(room(Yl t)=room(Yl last));rewrite R1,R2,R3,R4;reflexivity).
destruct Split as(h2& -> &Cmp&H2).
assert(Adr:exists a,eval st0 Ypd=Some(ValWord a)).
{ pose proof Layout as(_&_&_&_&_&_&_&Str&Ks&_).
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yl z)tab 32 keys);rewrite Frame;exact Ks).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval lookup_end(YeX 32)=Some keyptr)in KR;rewrite(Ydv _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeX 8)=Some v)in RV.
rewrite(Ydv _ _ _ _ T1(proj1 Str)(proj2 Str))in RV;injection RV as<-.
exists(keys+leaf*n2w stride)%w;subst val.
unfold Ypd,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct Adr as(a&Adr).
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
destruct(YlMN st0 last a b size p ret h2 rate Hs0 Map Kb Adr Len0 Sz Price Cmp H2)as[Low|(f&u3&h&_&_&Fr&_&g&d&fin&Dsm&New&Fr2)].
- left;rewrite Rt,<-Same;change(5+(5+(3+(j+(5+(6+h2)))))+rate*room last<=122+p+43*w2n next+rate*room st0);lia.
- right;change(Yj(Yl t)tab 64=panSem.Word(next+n2w 1+n2w 1)%w);rewrite R1,R2,R3,R4,Fr,Fr2.
exact(Grow st0 fin f g d ltac:(exact Frame)Ts Vs Dsm New).
Qed.
End QdeB.
Module QdeC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao Qab QdP QZ.
Import asm.
Import QlW QeU QQ QaR Qap QaA QfC Qqm QJ.
Import alignment.
Import Qae Qad Qbb QU Qao QaK QZ Qa6 QN QT Qnr QQ QbA1 QeU.
Import Parameters SourceSemantics.
Import Qem.
Import QXj Qem QQ QQd QNL Qab Q7P Q2b QPh.
Import SourceAllocation.
Import QhS Qao Qbb Qgv.
Import QeU Qa6 QQ Qap QaA QT QU QN QbA1 QdP QNL QaR Qem Qae QaK Qab Qad QZ Qe3 QbY.
Import Q2b Q7P Qa2x.
Import QQd Qc6 QcL QAK QdLd QXj QD2 Qde8 Qde9.
Import QdLd QXj QD2 Qde8 Qde9 QdeA QdeB.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YlMW:N:=16077.
Definition YlMX(n m c:N):= (c<=YlMW+43*n/\(m=n \/m=n+2 \/(n=1/\m=2))) \/(c<=YlMW+89*n/\m=n+2).
Definition YlMY {F}(s:state 64 F)(tab:word 64)(n:N):=exists w,Yj s tab 64=panSem.Word w/\w2n w=n.
Lemma YlMZ {F}(s:state 64 F)tab n m:YlMY s tab n ->YlMY s tab m ->n=m.
Proof. intros(a&A& <-)(b&B& <-);rewrite A in B;injection B as ->;reflexivity. Qed.
Lemma YlMa size n:size=20 \/size=52 ->exists p q,YlMR n size=Some p/\p<=15988+89*n/\YXT size=Some q/\122+q<=YlMW.
Proof.
assert(A:Yab7 20=Some 4591)by(vm_compute;reflexivity).
assert(B:Yab7 52=Some 11919)by(vm_compute;reflexivity).
assert(C:YXT 20=Some 1075)by(vm_compute;reflexivity).
assert(D:YXT 52=Some 1587)by(vm_compute;reflexivity).
intros[->| ->];unfold YlMR,YlMP,YlMJ,Yaca;[rewrite A,C|rewrite B,D];cbn[option_map];do 2 eexists;(split;[reflexivity|split;[unfold step_walk;change(Yt6 20)with ltac:(let x:=eval vm_compute in(Yt6 20)in exact x);change(Yt6 52)with ltac:(let x:=eval vm_compute in(Yt6 52)in exact x);lia|split;[reflexivity|vm_compute;discriminate]]]).
Qed.
Import QdKr.
Lemma YlMb {F}(s:state 64 F)tab ks ns os c size stride:YnC s tab ks ns os c size stride ->c<4194304 ->exists n,YlMY s tab n/\0<n<=2097152.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap& (_&Head&Lay&_) &_&_&Shape&Next&Capacity&_&_&_&_&Sizes&_&_&_&Place)Origin.
exists(w2n next);split;[exists next;split;[exact(proj2(Head 64 _(or_intror(or_introl eq_refl))))|reflexivity]|].
split;[destruct Shape as[(A&_)|(A&_)];lia|].
enough(Low:cap<4194304)by(pose proof(YkhI cap Capacity Low);lia).
destruct Place as[(_&_&_&Eq&_)|(A&B&C&h&_&U&L)].
- lia.
- assert(S20:20<=stride)by(pose proof Lay as(_&_&_&Wid&_);clear -Sizes Wid;destruct Sizes as[-> | ->];lia).
pose proof(N.mul_le_mono_l _ _(cap+1)S20)as Mul.
change(2701131776<=w2n keys)in A;change(w2n h<=2952790016)in L;clear -A B C U L Mul;lia.
Qed.
Theorem YlMc {F}(s t:state 64 F)tab okeys onodes oord b ocap size stride value ret k rate n:ocap<4194304 ->YnC s tab okeys onodes oord ocap size stride ->YlMY s tab n ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->96<=rate ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YF(Yh guestFn_htab_set)s=Some k ->exists m c,YlMY t tab m/\YlMX n m c/\k+rate*room t<=c+rate*room s.
Proof.
intros Origin Ready Size M T K V Rate Run W.
pose proof(YlMb _ _ _ _ _ _ _ _ Ready Origin)as(n1&Size1&Num);rewrite(YlMZ _ _ _ _ Size1 Size)in Num;clear Size1 n1.
destruct Ready as(keys&nodes&ord&pos&next&root&tag&cap&Post&KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Post as(O&Head&Lay&Rs).
pose proof(proj2(Head 64 _(or_intror(or_introl eq_refl))))as Cell.
assert(Sn:YlMY s tab(w2n next))by(exists next;auto).
pose proof(YlMZ _ _ _ _ Size Sn)as ->;clear Sn Size.
pose proof Lay as Lay0;destruct Lay0 as((End&_&_&Apart&_) &_&_&_&_&_&_&_&_&Ns&_).
destruct(Yf5Q cap stride Cb Sb)as(Fit&Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Floor as(hp&Hpg&Lo&Up).
assert(Heap:has_heap s)by(exists 0,hp;split;[exact Hpg|lia]).
assert(PlaceX:(w2n Yy<=w2n nodes/\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_&_&_&_&P1&P2)|(_&_&NO& (hp2&Hpg2&L2&_))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as<-;lia. }
assert(Room:scratch_room s tab hp cap).
{ split;[exact Hi|split;[exact End|exists nodes;split;[exact Ns|split;[exact An|split;[exact Apart|]]]]].
destruct PlaceX as[P|P];[left;exact P|right;lia]. }
assert(Pos:w2n pos<cap)by(clear -Shape C2 Nc;destruct Shape as[(_&_&Z)|(_&N)];lia).
destruct(YlMa size(w2n next)Width)as(p&q&P&Pb&Q&Qb).
assert(Live:root=n2w 0 \/0<w2n root<w2n next)by(destruct Shape as[(_&A&_)|(A&_)];auto).
assert(Wide:0<w2n next<=4194304)by(clear -Num;lia).
pose proof(YlMS s t tab hp next size stride keys nodes ord pos cap root value ret k p tag O Live Wide M T V Rs Head Hpg Room Up C2 Nc Pos Cb Sb Lay P Run W rate Rate)as High.
assert(After:forall w,(Yj t tab 64=panSem.Word w) ->YlMY t tab(w2n w))by(intros w G;exists w;auto).
assert(Next2:w2n next+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Two:w2n(next+n2w 1+n2w 1)%w=w2n next+2).
{ rewrite Yf54 with(n:=dimword 64);try rewrite Yf54 with(n:=dimword 64);lia. }
destruct Shape as[(N1& -> &P0)|(Rr&Np)].
- destruct(Yf51 s t tab next size stride keys nodes ord pos cap value ret M T V(proj2 Rs)Head ltac:(lia)Pos Lay Run)as(_& (_&Ht&_)).
exists(w2n(next+n2w 1)%w),p;split;[apply After;exact(proj2(Ht 64 _(or_intror(or_introl eq_refl))))|].
split;[left;unfold YlMW;rewrite Yf54 with(n:=dimword 64);lia|exact High].
- assert(Grow:w2n next<cap \/w2n next=cap)by lia.
assert(Keep:Yj t tab 64=panSem.Word next \/Yj t tab 64=panSem.Word(next+n2w 1+n2w 1)%w).
{ destruct Grow as[Lt|Eq].
- destruct(Yf4z s t tab keys nodes ord pos next root b(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped ltac:(lia)Pos Small Bsz Width ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(_& [(_&Ht&_)|(bit&root' &_&_& (_&Ht&_))]); [left|right];exact(proj2(Ht 64 _(or_intror(or_introl eq_refl)))).
- destruct(Yf5L s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped Eq ltac:(lia)Pos Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O Rr Rs M T K V Run)as(_& [(_&Ht&_)|(bit&root' &ns&os&hp' &_&_&_& (_&Ht&_))]); [left|right];exact(proj2(Ht 64 _(or_intror(or_introl eq_refl)))). }
assert(Two':Yj t tab 64=panSem.Word(next+n2w 1+n2w 1)%w ->exists m c,YlMY t tab m/\YlMX(w2n next)m c/\k+rate*room t<=c+rate*room s).
{ intros G;exists(w2n next+2),p;split;[rewrite<-Two;apply After;exact G|split;[right;unfold YlMW;lia|exact High]]. }
destruct(YlMV s t tab keys nodes ord pos next root b tag size stride cap value ret k rate q Lay Width Cb O Rr Rs M Heap T K V)as[Low|G];[|exact Q|exact Run|exact W| |exact(Two' G)].
+intros st fin f g d Fr Tst Vst Dsm New.
assert(L0:Ynt st tab keys nodes ord pos size stride cap)by(change(Ynt(Yl st)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(H0:Ydt st tab(n2w 0)next cap stride)by(change(Ydt(Yl st)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(M0:forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs st(YbZ nodes i(n2w k)))by(intros i k0 Bi In;change(memaddrs(Yl st)(YbZ nodes i(n2w k0)));rewrite Fr;exact(Mapped i k0 Bi In)).
assert(O0:YqP st nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n next)tag)by(change(YqP(Yl st)nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n next)tag);rewrite Fr;exact O).
assert(R0:Yao st tab 56 root)by(change(Yao(Yl st)tab 56 root);rewrite Fr;exact Rs).
assert(Mm:mapped st)by(change(mapped(Yl st));rewrite Fr;exact M).
destruct Grow as[Lt|Eq].
*exact(YlML st fin tab keys nodes ord pos next root d _ tag size stride cap value ret f g L0 H0 KN M0 ltac:(lia)Pos Small Bsz ltac:(intros i L;exact L)O0 Rr R0 Mm Tst Vst Dsm New).
*exact(YlMM st fin tab keys nodes ord pos next root d hp _ tag size stride cap value ret f g L0 H0 KN M0 Eq ltac:(lia)Pos Small2 Bsz ltac:(change(Yn(Yl st)hp);rewrite Fr;exact Hpg)Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L)O0 Rr R0 Mm Tst Vst Dsm New).
+destruct Keep as[G|G];[|exact(Two' G)].
exists(w2n next),(122+q+43*w2n next);split;[apply After;exact G|split;[left;split;[lia|left;reflexivity]|exact Low]].
Qed.
End QdeC.
Module QdeD.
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
Import QT Qap QQ QN QbY QaA QaR QJ Qc6 QcL.
Open Scope N_scope.
Import Lia ZArith.
Local Opaque evaluate Yi.
  Theorem paid_potential {F} C root(start:state 64 F)g body(inv:state 64 F ->N ->Prop)terminal:0<YF(While g body) ->YbF C root start body terminal -> (forall s V v r u k,reached root start(While g body)s ->mapped s ->has_heap s ->inv s V ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->(r=None \/r=Some panSem.Continue) ->source_work YF body(dec_clock s)=Some k ->exists W,inv u W/\YF(While g body)+k+C*room u+W<=V+C*room s) ->forall n s V,V+C*room s<=n ->reached root start(While g body)s ->mapped s ->has_heap s ->inv s V ->Yeh C s(While g body) (terminal+YF(While g body)+V).
Proof.
intros S1 Pay step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s V Le Re M H I r t k E good W.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
pose proof(evaluate_eqn(While g body)s)as E0;rewrite E in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E0,W;[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as ->_;contradiction).
destruct(YaD YF body(dec_clock s))as[j J].
destruct(Pay(dec_clock s) (reached_child _ _ _ _ _ _ Re(while_body_run g body s v G Nz K))M H _ _ _ B nt J)as(X&Y);change(room(dec_clock s))with(room s)in X.
assert(Next:(res=None \/res=Some panSem.Continue) ->exists W',inv u W' /\YF(While g body)+j+C*room u+W'<=V+C*room s)by(intros Go;exact(step s V v res u j Re M H I G Nz ltac:(lia)B Go J)).
rewrite<-YaW,J in W.
destruct res as[res|];[destruct res|];cbn[YkU]in W;cbn[owed resumes]in X;try solve[injection W as<-;injection E0 as -> ->;split;[cbn[owed resumes];lia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:destruct(Next ltac:(auto))as(W' &Iu&Drop);destruct(YaD YF(While g body)u)as[h Hw];destruct(IH(W'+C*room u)ltac:(lia)u W' ltac:(lia) (reached_child _ _ _ _ _ _ Re(while_next_run g body s v _ u G Nz K B ltac:(auto))) (YI _ _ _ _ B M) (Y eq_refl)Iu _ _ _(eq_sym E0)good Hw)as(X2&Y2);rewrite Hw in W;injection W as<-;split;[lia|exact Y2].
Qed.
  Definition YlMd(M r n:N):N:=if 2*r<=?M-n then 356*(n*r+r*r)else 89*(M-n)*(2*n+(M-n))+86*M*(2*r-(M-n)).
Lemma rest_low M r n:n<=M ->172*n+YlMd M r n<=YlMd M(r+1)n.
Proof.
intros L;unfold YlMd;remember(M-n)as d eqn:D;assert(EM:M=n+d)by lia;clear D L;subst M.
destruct(N.leb_spec(2*r)d);destruct(N.leb_spec(2*(r+1))d);try lia.
assert(C:d=2*r \/d=2*r+1)by lia;destruct C as[-> | ->]; [replace(2*(r+1)-2*r)with 2 by lia|replace(2*(r+1)-(2*r+1))with 1 by lia];lia.
Qed.
Lemma YlMe M r n:n+2<=M ->356*n+YlMd M r(n+2)<=YlMd M(r+1)n.
Proof.
intros L;unfold YlMd;remember(M-(n+2))as e eqn:D;assert(EM:M=n+2+e)by lia;clear D L;subst M.
replace(n+2+e-n)with(e+2)by lia.
destruct(N.leb_spec(2*r)e);destruct(N.leb_spec(2*(r+1))(e+2));try lia.
Qed.
Lemma YlMf M r:2<=M ->172+YlMd M r 2<=YlMd M(r+1)1.
Proof.
intros L;unfold YlMd;remember(M-2)as e eqn:D;assert(EM:M=2+e)by lia;clear D L;subst M.
replace(2+e-1)with(e+1)by lia.
destruct(N.leb_spec(2*r)e);destruct(N.leb_spec(2*(r+1))(e+1));try lia.
- assert(e=2*r)as ->by lia;replace(2*(r+1)-(2*r+1))with 1 by lia;lia.
Qed.
End QdeD.
Module QdeE.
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
Import QT QN QU Qaz QQ QlH QaDs QaZ Qeg QT7.
Import Parameters.
Import Qdk Qnr Qau Qc6 QcL QbY Qap QaA QJ QD2 Qbe.
Import lemmas.
Import QT QN QU Qao Qab QrI QdP QlW QQ QaR Qap QaA QfC Qqm QJ.
Import alignment.
Import Qbb QU Qaz Qao Qa6 QN QT Qnr QQ.
Import Parameters SourceSemantics.
Import QaZ.
Import QQ Qab QrI Q2b QT7 QPh.
Import SourceAllocation.
Import QD2 QdeC QrI.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Section Row.
Context {F:Type} (start:state 64 F) (tab ks ns os:word 64) (c size stride rate:N).
Local Abbreviation root:=(Yh guestFn_htab_union_into).
Hypothesis Code:code start=Yi.
Hypothesis Dst:Ya start(strlit "dst")tab.
Hypothesis Origin:c<4194304.
Hypothesis Rate:96<=rate.
Definition holds(s:state 64 F)n:=YnC s tab ks ns os c size stride/\YlMY s tab n.
Lemma YlMg s t n:Yl t=Yl s ->holds s n ->holds t n.
Proof. intros E H;change(holds(Yl t)n);rewrite E;exact H. Qed.
Definition moves(fee:N)(s t:state 64 F)(n k:N):=exists m p,holds t m/\YlMX n m p/\k+rate*room t<=p+fee+rate*room s.
Theorem YlMh s t k n:holds s n ->reached root start YIe s ->mapped s ->evaluate(YIe,s)=(None,t) ->source_work YF YIe s=Some k ->moves 10 s t n k.
Proof.
intros[Ready Size]At M Run Work.
destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z&Args&Look&Exec&_& ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look(Yh guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")YbkR(Yh guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(Ykw _ _ _ _ Run))]. }
set(en:=set_locals ls(dec_clock s))in*.
destruct(YbkW start en tab Code Dst(reached_child _ _ _ _ _ _ At(called_run _ _ _ _ _ _ _ Entry)))as(caller&key&val&_&T&K&V&_).
destruct(YaD YF(Yh guestFn_htab_set)en)as(j&J).
destruct(Yf5S en z tab ks ns os key c size stride(Word val)rv Ready M T K V Exec)as(Ready' &_).
destruct(YlMc en z tab ks ns os key c size stride(Word val)rv j rate n Origin Ready Size M T K V Rate Exec J)as(m&p&Size' &Cost&Paid).
unfold YIe in Work;rewrite YaW in Work;cbn[work_layer]in Work;unfold Yhk in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite(proj2(N.eqb_neq _ _)(Ykw _ _ _ _ Run)),Exec,J in Work;injection Work as<-.
exists m,p;split;[exact(conj Ready' Size')|split;[exact Cost|]].
change(6+(j+0)+rate*room z<=p+10+rate*room en);lia.
Qed.
Lemma stays fee s t n k:Yl t=Yl s ->0<n ->holds s n ->k<=fee ->moves fee s t n k.
Proof.
intros E Z H K;exists n,0;split;[exact(YlMg _ _ _ E H)|split;[left;split;[lia|left;reflexivity]|]].
replace(room t)with(room s)by(change(room(Yl s)=room(Yl t));rewrite E;reflexivity);lia.
Qed.
Lemma YlMi s t k n:0<n ->holds s n ->reached root start item_if s ->mapped s ->evaluate(item_if,s)=(None,t) ->source_work YF item_if s=Some k ->moves 15 s t n k.
Proof.
intros Z H A M E W;rewrite guard_shape in A,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W.
destruct(eval s item_guard)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ YIe Skip s w G))as At.
destruct(negb _).
- rewrite<-YaW in W.
destruct(YaD YF YIe s)as(j&J);rewrite J in W;injection W as<-.
destruct(YlMh s t j n H At M E J)as(m&p&H' &C&B);exists m,p;split;[exact H'|split;[exact C|]].
change(5+j+rate*room t<=p+15+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as<-;injection W as<-;apply stays;[reflexivity|exact Z|exact H|vm_compute;discriminate].
Qed.
Lemma YlMj s t k n:0<n ->holds s n ->reached root start YMs s ->mapped s ->evaluate(YMs,s)=(None,t) ->source_work YF YMs s=Some k ->moves 20 s t n k.
Proof.
intros Z H A M E W;rewrite Ybkc in A,E,W.
destruct(Ya1 _ _ _ _ E)as(u&L&R).
rewrite YaW in W;cbn[work_layer]in W;rewrite L,<- !YaW in W.
destruct(YaD YF item_if s)as(j&J).
destruct(YaD YF Ybka u)as(h&Hw).
rewrite J,Hw in W;injection W as<-.
pose proof(YI _ _ _ _ L M)as Mu.
destruct(YlMi s u j n Z H(reached_child _ _ _ _ _ _ A(seq_left_run _ _ _))M L J)as(m&p&H' &C&B).
pose proof(YeF Yvu Yzf Ybka 4 eq_refl u _ _ h Mu R ltac:(discriminate)Hw).
assert(Fr:Yl t=Yl u)by exact(@YF5 F Ybka eq_refl u t _(proj1 Mu)R).
exists m,p;split;[exact(YlMg _ _ _ Fr H')|split;[exact C|]].
replace(room t)with(room u)by(change(room(Yl u)=room(Yl t));rewrite Fr;reflexivity).
change(1+(j+h)+rate*room u<=p+20+rate*room s);lia.
Qed.
Theorem YlMk s t k n:0<n ->holds s n ->reached root start YCU s ->mapped s ->evaluate(YCU,s)=(None,t) ->source_work YF YCU s=Some k ->moves 76 s t n k.
Proof.
intros Z Hs At M E W;rewrite Ybkb in At,E,W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite YaW in W;cbn[work_layer]in W;unfold Yhk in W.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "src");Var Local(strlit "i")]b ls rt).
{exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
rewrite(proj1 M)in L;lookup_merge_table_body L(Yh guestFn_htab_item).
set(entry:=set_locals ls(dec_clock s))in*.
destruct(evaluate(_,entry))as[[r|]z]eqn:B;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Shapes;[|discriminate E].
apply Bool.andb_true_iff in Shapes as(S1&S2);apply bool_decide_spec in S1,S2.
lazymatch type of E with context[evaluate(YMs,?st)]=>set(cont:=st)in*end.
destruct(evaluate(YMs,cont))as[o u]eqn:Q;injection E as -> <-.
destruct(YaD YF(Yh guestFn_htab_item)entry)as(j&J);rewrite J in W.
destruct(YaD YF YMs cont)as(h&H);rewrite H in W;injection W as<-.
assert(C:reached root start YMs cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
assert(Fr:Yl cont=Yl s)by exact(@YF5 F(Yh guestFn_htab_item)eq_refl entry z _(proj1 M)B).
destruct(YlMj cont u h n Z(YlMg _ _ _ Fr Hs)C(YI _ _ _ _ B M)Q H)as(m&p&H' &Cs&Bd).
pose proof(YeF Yvu Yzf(Yh guestFn_htab_item)53 eq_refl entry _ _ j M B ltac:(discriminate)J).
exists m,p;split;[exact H'|split;[exact Cs|]].
replace(room s)with(room cont)by(change(room(Yl cont)=room(Yl s));rewrite Fr;reflexivity).
change(3+(j+h)+rate*room u<=p+76+rate*room cont);lia.
Qed.
End Row.
End QdeE.
Module QdeF.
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
Import QT QN QU QmX QQ QaDs QdB QaO Qeg.
Import Parameters.
Import Qnr Qau Qc6 QcL QbY QJ Qbe QcZ QcE QdJG QVM.
Import lemmas.
Import Qde7.
Import alignment.
Import Qau Qa7 QQ QJ QU QT QN QEc Qnr Qao Qeg Qab QD2 Qde7 QdeC QdeD QdeE.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YlMl:N:=2097152.
Definition YlMm(r n:N):N:=16157*r+YlMd YlMl r n/4.
Lemma quarter a x y:4*a+x<=y ->a+x/4<=y/4.
Proof.
intros L;pose proof(N.Div0.div_le_mono _ _ 4 L)as D;rewrite N.mul_comm,N.div_add_l in D by discriminate;exact D.
Qed.
Lemma YlMn r n m p:0<n ->n<=YlMl ->m<=YlMl ->YlMX n m p ->80+p+YlMm r m<=YlMm(r+1)n.
Proof.
intros Z Ln Lm C;unfold YlMm,YlMX,YlMW in*.
destruct C as[(C& [->|[->|(-> & ->)]])|(C& ->)].
- pose proof(quarter(43*n)_ _ ltac:(rewrite N.mul_assoc;exact(rest_low YlMl r n Ln)));lia.
- pose proof(quarter(89*n)_ _ ltac:(rewrite N.mul_assoc;exact(YlMe YlMl r n Lm)));lia.
- pose proof(quarter 43 _ _(YlMf YlMl r Lm));lia.
- pose proof(quarter(89*n)_ _ ltac:(rewrite N.mul_assoc;exact(YlMe YlMl r n Lm)));lia.
Qed.
Section Loop.
Context {F:Type} (start:state 64 F) (tab ks ns os:word 64) (c size stride rate:N).
Local Abbreviation root:=(Yh guestFn_htab_union_into).
Hypothesis Code:code start=Yi.
Hypothesis Dst:Ya start(strlit "dst")tab.
Hypothesis Origin:c<4194304.
Hypothesis Rate:96<=rate.
Local Abbreviation ready:=(fun(s:state 64 F)n=>QdeE.holds tab ks ns os c size stride s n).
Lemma YlMo s n:ready s n ->0<n<=YlMl.
Proof.
intros[R S];destruct(YlMb _ _ _ _ _ _ _ _ R Origin)as(m&Sm&B);rewrite(YlMZ _ _ _ _ S Sm);exact B.
Qed.
Theorem scan_rest s count n:reached root start union_scan s ->mapped s ->has_heap s ->ready s n ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->Yeh rate s union_scan(union_step+4+YlMm(YGz count)n).
Proof.
intros A M H Hs Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YCU).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)v=>Ya st bound count/\exists i m,Ya st index_key i/\ready st m/\v=YlMm(Ye6 count-Ye6 i)m).
refine(paid_potential rate root start scan_guard body Inv union_step eq_refl _ _ _ s _(N.le_refl _)A M H _).
- apply Ys1;[vm_compute;reflexivity|].
intros x r t k _;exact(@YeF F _ YLu _ _ union_step_checked x r t k).
- intros st v flag res u k R Ms Hp(Nval&i&m&Ival&Hm& ->)G NZ Live B Good Work.
destruct Good as[->| ->];[|exfalso;exact(YiI body eq_refl _ _ _ B)].
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
pose proof G as Gd;cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:Ye6 i<Ye6 count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
pose proof(YhZ index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YQT i 1(Ye6 count)Lt ltac:(rewrite N.add_0_r;unfold Ye6;apply N.mod_lt;discriminate))as Step.
pose proof(YlMo _ _ Hm)as(Z&Lm).
destruct(YlMk start tab ks ns os c size stride rate Code Dst Origin Rate(dec_clock st)u k m Z Hm(reached_child _ _ _ _ _ _ R(while_body_run scan_guard body st flag Gd NZ ltac:(lia)))Ms B Work)as(m' &p&Hu&Cost&Paid).
pose proof(YlMo _ _ Hu)as(_&Lu).
change(room(dec_clock st))with(room st)in Paid.
pose proof(YlMn(Ye6 count-Ye6(i+n2w 1)%w)m m' p Z Lm Lu Cost)as Drop.
replace(Ye6 count-Ye6(i+n2w 1)%w+1)with(Ye6 count-Ye6 i)in Drop by lia.
exists(YlMm(Ye6 count-Ye6(i+n2w 1)%w)m');split.
+split;[unfold Ya;rewrite(Ybf bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w,m';auto.
+change(4+k+rate*room u+YlMm(Ye6 count-Ye6(i+n2w 1)%w)m'<=YlMm(Ye6 count-Ye6 i)m+rate*room st);lia.
- split;[exact Count|exists(n2w 0),n;auto].
Qed.
End Loop.
End QdeF.
Module QdeG.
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
Import QaR Qe3 QU QaA QbY Qap QT QN QaO QdW Qfc Qo8 QJs QHK Qii QJi QcZ QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import words.
Import QT QN QU QmX QQ QaDs QdB QaO Qeg.
Import Parameters.
Import Qnr Qau Qc6 QcL QbY Qap QaA QJ QcZ QcE Qde7.
Import alignment.
Import Qau Qa7 QQ QJ QU QT QN QEc Qnr Qao Qeg Qab QD2 Qde7 QdeE Qkr QdeF.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem alive_potential {F} C(inv:state 64 F ->N ->Prop)g p:0<YF(While g p) -> (forall st V v u j,inv st V ->eval st g=Some(ValWord v) ->v<>n2w 0 ->0<clock st ->evaluate(p,dec_clock st)=(None,u) ->source_work YF p(dec_clock st)=Some j ->exists W,inv u W/\YF(While g p)+j+C*room u+W<=V+C*room st) -> (forall st V r u,inv st V ->evaluate(p,dec_clock st)=(r,u) ->alive r=true ->r=None) ->(forall st V,inv st V ->has_heap st) ->forall n s V,V+C*room s<=n ->inv s V ->YcR C s(While g p) (YF(While g p)+V).
Proof.
intros S1 Step Only Heap n;induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s V Le I0 r t k E Nt W A.
rewrite YaW in W;cbn[work_layer]in W;unfold Yan in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[v|]eqn:Ev;[|injection E as<- <-;discriminate A].
destruct v as[[v]| |];try(injection E as<- <-;discriminate A).
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in*.
- injection W as<-;injection E as<- <-;split;[lia|exact(Heap s V I0)].
- assert(Nz:v<>n2w 0)by(intro X;pose proof(proj2(bool_decide_spec(v=n2w 0))X);congruence).
destruct(N.eqb_spec(clock s)0)as[C0|C0];cbn[negb]in*;[injection E as<- _;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(p,dec_clock s))as[o u]eqn:Q.
rewrite<-?YaW in W;destruct(YaD YF p(dec_clock s))as[j Jq];rewrite Jq in W.
assert(On:o=None).
{ refine(Only s V o u I0 Q _);destruct o as[[]|];try reflexivity;injection E as<- _;exact A. }
subst o;cbn[YkU]in W.
destruct(Step s V v u j I0 Ev Nz ltac:(lia)Q Jq)as(V' &Iu&Pay).
destruct(YaD YF(While g p)u)as[h Hh].
change(source_work YF(While g p)u)with(source_work YF(While g p)u)in W;rewrite Hh in W.
assert(Qk:YF(While g p)+(j+h)=k)by(injection W as X;lia).
destruct(IH(V'+C*room u)ltac:(lia)u V' (N.le_refl _)Iu r t h E Nt Hh A)as(X&Y);split;[lia|exact Y].
Qed.
Lemma YlMp:QdUm.quiet QdUm.table_names YCU=true.
Proof. vm_compute;reflexivity. Qed.
Lemma row_alive_none {F} (s t:state 64 F)r:mapped s ->evaluate(YCU,s)=(r,t) ->alive r=true ->r=None.
Proof.
intros M E A;pose proof(YiI YCU ltac:(vm_compute;reflexivity)_ _ _ E)as X;destruct r as[[]|];try discriminate A;try reflexivity;try(exfalso;exact X).
cbn[alive]in A;destruct(QdW.YdD m evm_tag)as[->|];[|discriminate A].
destruct(QdUm.quiet_ok(clock s)YCU s t _(N.le_refl _)M YlMp E).
Qed.
Section Loop.
Context {F:Type} (start:state 64 F) (tab ks ns os:word 64) (c size stride rate:N).
Local Abbreviation root:=(Yh guestFn_htab_union_into).
Hypothesis Code:code start=Yi.
Hypothesis Dst:Ya start(strlit "dst")tab.
Hypothesis Origin:c<4194304.
Hypothesis Rate:96<=rate.
Local Abbreviation ready:=(fun(s:state 64 F)n=>QdeE.holds tab ks ns os c size stride s n).
Theorem scan_live s count n:reached root start union_scan s ->mapped s ->has_heap s ->ready s n ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->YcR rate s union_scan(4+YlMm(YGz count)n).
Proof.
intros A M H Hs Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YCU).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)v=>(reached root start union_scan st/\mapped st/\has_heap st) /\Ya st bound count/\exists i m,Ya st index_key i/\ready st m/\v=YlMm(Ye6 count-Ye6 i)m).
refine(alive_potential rate Inv scan_guard body eq_refl _ _ _ _ s _(N.le_refl _)_).
- intros st v flag u k((R&Ms&Hp) &Nval&i&m&Ival&Hm& ->)G NZ Live B Work.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
pose proof G as Gd;cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:Ye6 i<Ye6 count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
pose proof(YhZ index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YQT i 1(Ye6 count)Lt ltac:(rewrite N.add_0_r;unfold Ye6;apply N.mod_lt;discriminate))as Step.
pose proof(YlMo tab ks ns os c size stride Origin _ _ Hm)as(Z&Lm).
destruct(YlMk start tab ks ns os c size stride rate Code Dst Origin Rate(dec_clock st)u k m Z Hm(reached_child _ _ _ _ _ _ R(while_body_run scan_guard body st flag Gd NZ ltac:(lia)))Ms B Work)as(m' &p&Hu&Cost&Paid).
pose proof(YlMo tab ks ns os c size stride Origin _ _ Hu)as(_&Lu).
change(room(dec_clock st))with(room st)in Paid.
pose proof(YlMn(Ye6 count-Ye6(i+n2w 1)%w)m m' p Z Lm Lu Cost)as Drop.
replace(Ye6 count-Ye6(i+n2w 1)%w+1)with(Ye6 count-Ye6 i)in Drop by lia.
exists(YlMm(Ye6 count-Ye6(i+n2w 1)%w)m');split.
+split;[split;[exact(reached_child _ _ _ _ _ _ R(while_next_run _ _ _ _ _ _ Gd NZ ltac:(lia)B(or_introl eq_refl)))|split;[exact(YI _ _ _ _ B Ms)|exact(proj2(YeC body(dec_clock st)u _ ltac:(vm_compute;reflexivity)Ms Hp B eq_refl))]]|].
split;[unfold Ya;rewrite(Ybf bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w,m';auto.
+change(4+k+rate*room u+YlMm(Ye6 count-Ye6(i+n2w 1)%w)m'<=YlMm(Ye6 count-Ye6 i)m+rate*room st);lia.
- intros st v r u((_&Ms&_) &_)B Al;exact(row_alive_none(dec_clock st)u r Ms B Al).
- intros st v((_&_&Hp) &_);exact Hp.
- split;[auto|split;[exact Count|exists(n2w 0),n;auto]].
Qed.
End Loop.
End QdeG.
Module QdeH.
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
Import QaR Qe3 QU QaA QbY Qap QT QN QaO QdW Qfc Qo8 QJs QHK Qii QJi QcZ QQ Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import words.
Import QT QN QU QZ QmX Qaz QQ QaDs QdB QaO QdM Qeg.
Import Parameters.
Import Qnr Qau QcL QbY Qap QaA QJ QcZ QVM Qde7.
Import alignment.
Import Qau Qa7 QQ QJ QU QT QN QEc Qnr Qao Qeg Qab QD2 Q0M Qde7 QdeC QdeE Qkr QdeF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdeG Qkr.
Local Opaque evaluate Yi.
  Lemma YlMq n m c:YlMX n m c ->m<=n+2.
Proof. unfold YlMX;lia. Qed.
Lemma YlMr {F}(s:state 64 F)tab ks ns os c size stride n:YnC s tab ks ns os c size stride ->YlMY s tab n ->exists pos,Yj s tab 24=panSem.Word pos/\w2n pos=n/2.
Proof.
intros(keys&nodes&ord&pos&next&root&tag&cap& (_&Head&Lay&_) &_&_&Shape&_)Size.
assert(Sn:YlMY s tab(w2n next))by(exists next;split;[exact(proj2(Head 64 _(or_intror(or_introl eq_refl))))|reflexivity]).
pose proof(YlMZ _ _ _ _ Size Sn)as ->.
destruct Lay as(_&_&_&_&_&_&_&_&_&_& (_&Cell) &_).
exists pos;split;[exact Cell|].
destruct Shape as[(A&_&Z)|(_&E)].
- rewrite Z;first[rewrite A|rewrite<-A];reflexivity.
- apply(N.div_unique(w2n next)2(w2n pos)0);[reflexivity|clear -E;lia].
Qed.
Section Loop.
Context {F:Type} (start:state 64 F) (tab ks ns os:word 64) (c size stride:N).
Local Abbreviation root:=(Yh guestFn_htab_union_into).
Hypothesis Code:code start=Yi.
Hypothesis Dst:Ya start(strlit "dst")tab.
Hypothesis Origin:c<4194304.
Local Abbreviation ready:=(fun(s:state 64 F)n=>QdeE.holds tab ks ns os c size stride s n).
Theorem YlMs:forall d s t count i n,reached root start union_scan s ->mapped s ->ready s n ->Ya s(strlit "cap")count ->Ya s(strlit "i")i ->Ye6 count-Ye6 i=d ->evaluate(union_scan,s)=(None,t) ->exists m,ready t m/\m<=n+2*d.
Proof.
intro d;induction d as[d IH]using(well_founded_induction N.lt_wf_0).
intros s t count i n R Ms Hm Nval Ival Dist E.
set(index_key:=strlit "i")in*;set(bound:=strlit "cap")in*;set(body:=YCU).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
pose proof E as E0;unfold union_scan in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s scan_guard)as[v|]eqn:G0;[|discriminate E].
change(eval s(Cmp Less(Var Local index_key) (Var Local bound))=Some v)in G0;pose proof G0 as G.
cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count))as[Less|_].
2:{ injection G as<-;cbn[ValWord]in E.
destruct(bool_decide _)eqn:Z0 in E;[|exfalso;pose proof(proj2(bool_decide_spec(n2w 0=(n2w 0:word 64)))eq_refl)as T;unfold ValWord in Z0;congruence].
cbn[negb]in E;injection E as<-;exists n;split;[exact Hm|lia]. }
injection G as<-;cbn[ValWord]in E.
assert(NZ:(n2w 1:word 64)<>n2w 0)by(vm_compute;discriminate).
destruct(bool_decide _)eqn:Z0 in E;[apply bool_decide_spec in Z0;contradiction|cbn[negb]in E].
destruct(clock s=?0)eqn:C0;[discriminate E|];pose proof(proj1(N.eqb_neq _ _)C0)as Tick.
destruct(evaluate(YCU,dec_clock s))as[o u]eqn:B.
assert(Lt:Ye6 i<Ye6 count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
pose proof(reached_child _ _ _ _ _ _ R(while_body_run scan_guard body s _ G0 NZ Tick))as Inside.
destruct(classic(alive o=true))as[Al|Dead].
2:{ exfalso;apply Dead;destruct o as[[]|];try discriminate E;reflexivity. }
pose proof(row_alive_none(dec_clock s)u o Ms B Al)as ->.
pose proof(YhZ index_key body 1 Stride(dec_clock s)i Ival)as Next;fold body in B;rewrite B in Next.
pose proof(YQT i 1(Ye6 count)Lt ltac:(rewrite N.add_0_r;unfold Ye6;apply N.mod_lt;discriminate))as Step.
pose proof(QdeF.YlMo tab ks ns os c size stride ltac:(first[exact Origin|lia])_ _ Hm)as(Z&Lm).
destruct(YaD YF body(dec_clock s))as[k K].
destruct(YlMk start tab ks ns os c size stride 96 Code Dst ltac:(first[exact Origin|lia]) (N.le_refl _) (dec_clock s)u k n Z Hm Inside Ms B K)as(m' &p&Hu&Cost&_).
pose proof(YlMq _ _ _ Cost)as Few.
change(While scan_guard YCU)with union_scan in E.
destruct(IH(Ye6 count-Ye6(i+n2w 1)%w)ltac:(lia)u t count(i+n2w 1)%w m')as(m&Hm' &Le).
- exact(reached_child _ _ _ _ _ _ R(while_next_run _ _ _ _ _ _ G0 NZ Tick B(or_introl eq_refl))).
- exact(YI _ _ _ _ B Ms).
- exact Hu.
- unfold Ya;rewrite(Ybf bound body Keeps _ _ _ B Logic.I);exact Nval.
- exact Next.
- reflexivity.
- exact E.
- exists m;split;[exact Hm'|lia].
Qed.
End Loop.
Theorem YlMt {F}(s t:state 64 F)tab ks ns os c size stride src count v:mapped s ->Ya s(strlit "dst")tab ->c<4194304 ->YnC s tab ks ns os c size stride ->Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=YkhN ->evaluate(Yh guestFn_htab_union_into,s)=(Some(panSem.Return v),t) ->exists p q,Yj s tab 24=panSem.Word p/\Yj t tab 24=panSem.Word q/\w2n q<=w2n p+w2n count.
Proof.
intros M Dst Origin Rd Src Count Le E.
destruct(YlMb _ _ _ _ _ _ _ _ Rd ltac:(first[exact Origin|lia]))as(n&Sn&Bn).
destruct(YlMr _ _ _ _ _ _ _ _ _ Rd Sn)as(p&Cp&Hp).
pose proof(reached_root(Yh guestFn_htab_union_into)s)as R0.
change(Yh guestFn_htab_union_into)with(Dec(strlit "cap")One(panLang.Load One(Op Add[Var Local(strlit "src");Const(n2w 24)]))(Dec(strlit "i")One(Const(n2w 0))(Seq union_scan(panLang.Return(Const(n2w 0))))))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(panLang.Load One(Op Add[Var Local(strlit "src");Const(n2w 24)])))as[cap|]eqn:A;[|discriminate E].
pose proof(YtG _ _ _ _ _ _ Src Count A)as ->.
destruct(bool_decide _)in E;[|discriminate E].
destruct(evaluate _)as[o1 z1]eqn:E1 in E;injection E as -> <-.
rewrite evaluate_eqn in E1;cbn[evaluate_body eval]in E1.
destruct(bool_decide _)in E1;[|discriminate E1].
destruct(evaluate _)as[o2 z2]eqn:E2 in E1;injection E1 as -> <-.
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
change(evaluate(Seq union_scan(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return v),z2))in E2.
assert(At:reached Yzz s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
destruct(YdE union_scan(panLang.Return(Const(n2w 0)))_ _ _ ltac:(intros a b w Q;exact(YfQ union_scan eq_refl a b _ Q))E2)as(u&Loop&Fin).
destruct(YlMs s tab ks ns os c size stride(proj1 M)Dst Origin(Ye6 count-Ye6(n2w 0:word 64))entry u count(n2w 0)n At M(conj Rd Sn))as(m& (Ru&Su) &Lm);[| |reflexivity|exact Loop|].
1,2:unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
destruct(YlMr _ _ _ _ _ _ _ _ _ Ru Su)as(q&Cq&Hq).
apply YpX in Fin;subst z2.
exists p,q;split;[exact Cp|split;[exact Cq|]].
pose proof(YkTN count(w2n count) (N.le_refl _))as V.
assert(B:Ye6 count-Ye6(n2w 0:word 64)<=w2n count).
{ apply V;unfold YkhN in Le;change(2^63)with 9223372036854775808;lia. }
rewrite Hp,Hq;assert(m<=n+w2n count*2)by lia.
rewrite<-(N.div_add n(w2n count)2)by discriminate;apply N.div_le_mono;[discriminate|assumption].
Qed.
End QdeH.
Module QdeI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import alignment.
Import list.
Import words alignment.
Import panSem.
Import lemmas.
Import asm.
Import extra.
Import pan_commonProps.
Import alist.
Import Ast.
Import HostMemory.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import SourceSemantics Parameters.
Import Parameters.
Import QlL QlS Q6n QhE QcLJ QcPG QcPI QcPO.
Import QcPR QcPQ QcPN QcPM QTt QaQ Qaj.
Import BBCopy QbZ FrameIterationWork Qa5 QbR QaG Qkt Qbr QaR QaI QbF Qh3 QaA QJ Qab QjP QcKJ QcPs QcPo QcPq Qj1 QcPp QcPu Qap.
Import Qht QcPU QdU QcKC QcQ0 QoW QcNk QcNb Qji QcPr QcPw QqA Qa3 QiA Qhv Qgi Qvv QyQ QgG.
Import QN QT QU QZ Qa6 QlW QQ Qbb QqB Qaa QaP Qcqx Qd0x QcKa Qar Qd21 Qd22 Qao Qcr5.
Import Qa7 Qd24.
Import QcRv.
Import Qd1y Qd2A Qd2B QbDe QeN.
Import QiQ.
Import QbWi Qbes Qbs.
Import Qbex QbnC.
Import QUQ QbBs.
Import SiteTracker.
Import Qc2F Qd29 Qtk Qbez Qau QDI QxH Qbeu QFp Qbew QcK Qjd Qjt QjS Qud QvH Qpv QlU.
Import QbWc Qgi Qhv QAk Qa3 QiA Qd2C Qd28 Qd0x QdAG QdAH QcVV QcRt QcR1 QqA Qxx.
Import BBCopy FrameIterationWork Qa5 Qbr QaR QaI QiH QhE QcUa QcUe QqO.
Import QcVU Qji Qh3 Qqe QqM QcVW Qqv QcR2 QfL QcSB Qkt QcVp QcW1 QcW8 Qht Qkf QdU Qat Qd5 QbR QbF QjP QlL QJx Qj1 QaQ QoW Qccw QcS5 QwJ Qpg Ql6 Qd1w Qd1x Qxf Qd1z Qd20 QcKa QcTv Qgw Q6n QfJ.
Import Qd2G QcPr QgA Qjw BBPc.
Import QbxR Q8Z QaA QJ Qap QaT QaG QZ QT QU QD2 Qaa Qao QQ Qab QlS QN Qd9u Qaj Q4Y Qar Qd9v QdA0 Qd2D Qd2E Qd2H Qd9z QdA1 QdA2 QdAB QdA3.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdA3 QdAP QdAN.
Local Opaque evaluate Yi guestAst.
  Definition YHR(s:S)(p:word 64):N:=match Yj s p 136 with panSem.Word tab=>match Yj s tab 24 with panSem.Word w=>w2n w end end.
Definition Y3z(s:S)(frames:list(word 64*word 64)):N:=List.fold_right(fun f n=>YHR s(fst f)+n)0 frames.
Definition tally(s:S)(N:N):Prop:=forall ev rec tail,YaI s ev rec tail ->Y3z s((ev,rec)::tail)<=N.
Lemma YlMu(s t:S)p:memory t(p+n2w 136)%w=memory s(p+n2w 136)%w -> (forall tab,Yj s p 136=panSem.Word tab ->memory t(tab+n2w 24)%w=memory s(tab+n2w 24)%w) ->YHR t p=YHR s p.
Proof.
intros A B;unfold YHR;replace(Yj t p 136)with(Yj s p 136)by(symmetry;exact A).
destruct(Yj s p 136)as[tab]eqn:E.
replace(Yj t tab 24)with(Yj s tab 24)by(symmetry;exact(B tab eq_refl));reflexivity.
Qed.
Lemma YlMv(s t:S)p:(forall a,YRF s p a ->memory t a=memory s a) ->YHR t p=YHR s p.
Proof.
intro K;apply YlMu;[exact(K _(or_introl eq_refl))|].
intros tab T;apply K;right;exists tab;split;[exact T|left;exists 24;split;[cbn;tauto|reflexivity]].
Qed.
Lemma YlMw(s t:S)frames:(forall p r,List.In(p,r)frames ->YHR t p=YHR s p) ->Y3z t frames=Y3z s frames.
Proof.
induction frames as[|[p r]rest IH];intro K;[reflexivity|].
change(YHR t p+Y3z t rest=YHR s p+Y3z s rest).
rewrite(K p r(or_introl eq_refl)),IH;[reflexivity|intros p0 r0 I;exact(K p0 r0(or_intror I))].
Qed.
Lemma YlMx(s:S)N M:N<=M ->tally s N ->tally s M.
Proof. intros L O ev rec tail C;exact(N.le_trans _ _ _(O ev rec tail C)L). Qed.
Lemma YlMy(s t:S)N:Yx t=Yx s ->tally s N ->tally t N.
Proof.
intros E O ev rec tail(A&C&Ch).
rewrite(f_equal snd E:globals t=globals s)in C;unfold YE in A;rewrite(f_equal snd E:globals t=globals s)in A.
rewrite(YlMw s t);[exact(O ev rec tail(conj A(conj C(YhJ t s ev rec _(eq_sym(f_equal fst E))Ch))))|].
intros p r _;apply YlMv;intros a _;exact(f_equal(fun m=>fst m a)E).
Qed.
Lemma YlMz(a u:S)root stack ev rec tail N:nested_frames root stack((ev,rec)::tail) ->YaI a ev rec tail ->YaB u ev rec ->Yd9 a u ev rec -> (forall p r c,List.In(p,r)((ev,rec)::tail) ->YRF a p c ->memory u c=memory a c) ->tally a N ->tally u N.
Proof.
intros Nest Ca Ex Obs Keep O e r t C.
pose proof(YiMq a u ev rec tail root stack Ca Nest(proj1 Ex)Obs)as Cu.
rewrite(YJC u _ _ _ _ _ _ C Cu),(YlMw a u);[exact(O ev rec tail Ca)|].
intros p r0 I;apply YlMv;intros c;exact(Keep p r0 c I).
Qed.
Lemma YlN0(s t:S)root stack ev rec tail l:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall a,YjqZ s ev rec a ->memory t a=memory s a) -> (forall a,w2n ev+280<=w2n a ->memory t a=memory s a) -> (forall p r b len a,List.In(p,r)((ev,rec)::tail) ->YeP s p b len ->YA b len a ->memory t a=memory s a) ->Y3z t((ev,rec)::tail)=Y3z s((ev,rec)::tail).
Proof.
intros N X Band High Heap;apply YlMw;intros p r I;apply YlMv;intros a O.
destruct I as[E|I].
- injection E as<- <-;destruct(Yjqa s root stack ev rec tail l a N X O)as[B|(b&len&R&W)]; [exact(Band a B)|exact(Heap ev rec b len a(or_introl eq_refl)R W)].
- destruct(Yjqc s root stack ev rec tail l p r a N X I O)as[B|(b&len&R&W)]; [exact(High a B)|exact(Heap p r b len a(or_intror I)R W)].
Qed.
  Lemma YlN1(s t:S)tab ks ns os b c size stride value ret:c<4194304 ->YnC s tab ks ns os c size stride ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists p q,Yj s tab 24=panSem.Word p/\Yj t tab 24=panSem.Word q/\w2n q<=w2n p+1.
Proof.
intros Origin Rd M T K V E.
destruct(QdeC.YlMb _ _ _ _ _ _ _ _ Rd ltac:(first[exact Origin|lia]))as(n&Sn&Bn).
destruct(QdeH.YlMr _ _ _ _ _ _ _ _ _ Rd Sn)as(p&Cp&Hp).
destruct(YaD YF(Yh guestFn_htab_set)s)as(k&W).
destruct(Yf5S s t tab ks ns os b c size stride value ret Rd M T K V E)as(Rt&_).
destruct(QdeC.YlMc s t tab ks ns os b c size stride value ret k 96 n ltac:(first[exact Origin|lia])Rd Sn M T K V(N.le_refl _)E W)as(m&f&Sm&Cost&_).
destruct(QdeH.YlMr _ _ _ _ _ _ _ _ _ Rt Sm)as(q&Cq&Hq).
exists p,q;split;[exact Cp|split;[exact Cq|]];rewrite Hp,Hq.
pose proof(QdeH.YlMq _ _ _ Cost)as L.
rewrite<-(N.div_add n 1 2)by discriminate;apply N.div_le_mono;[discriminate|lia].
Qed.
  Theorem YlN2 start(x a u y:S)root stack ev rec tail l lower bs tx msg fence first:let frames:=cons(ev,rec)tail in Yl a=Yl x ->Yl y=Yl u ->nested_frames root stack frames ->YaI x ev rec tail ->xinv ev rec tail l a -> (qbb a ev rec u \/YWx start a a u ev rec tail lower) -> (YE u ev \/exists child,YE u child/\YjrU u child) -> (forall p,frame_cell a ev rec p ->memory u p=memory a p) ->YsS a bs tx msg fence first ->Ys2 x msg -> (forall owns b len q,YZ a bs tx msg fence first owns ->owns b len ->YA b len q ->w2n msg+176<=w2n b ->memory u q=memory a q) ->forall N,tally x N ->tally y N.
Proof.
intros frames Begin End Nest Cx Xa Route Start Band(owns&R&All)Floor Words N O.
assert(Ca:YaI a ev rec tail)by exact(Yjf3 a x ev rec tail Begin Cx).
assert(Obs:Yd9 a u ev rec)by(destruct Route as[((_&O1) &_)|(O1&_)];exact O1).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
assert(High:forall c,w2n ev+280<=w2n c ->memory u c=memory a c).
{ intros c C;apply Obs;split;[now right|].
intros ->;rewrite Yo in C by(pose proof(w2n_lt ev);lia);lia. }
assert(Heap:forall p r b len c,List.In(p,r)frames ->YeP a p b len ->YA b len c ->memory u c=memory a c).
{ intros p r b len c I Rs C.
exact(Words owns b len c R(All ev rec tail Ca p r I b len(or_introl Rs))C(Yzm x a msg Begin Floor ev rec tail Ca p r I b len(or_introl Rs))). }
assert(Oa:Y3z a frames<=N)by exact(YlMy x a N(f_equal(@Yx _)Begin)O ev rec tail Ca).
pose proof(Yqp a u ev rec _ _(proj2(proj2 Ca))(proj1(YqF _ _ _ _ _ Nest))Obs)as Sp.
apply(YlMy u y);[exact(f_equal(@Yx _)End)|].
intros e r t C.
destruct Route as[((((Ev&Cur&_) &_) &_) &_)|(_&_&_&child&fresh&kind&m&Ev&Cur&Fc&Gc&Below&NZ&Link&_)].
- rewrite(YJC u _ _ _ _ _ _ C(conj Ev(conj Cur Sp))).
pose proof(YlN0 a u root stack ev rec tail l Nest Xa Band High Heap)as Q;change(Y3z u frames=Y3z a frames)in Q;change(Y3z u frames<=N);rewrite Q;exact Oa.
- rewrite(YJC u _ _ _ _ _ _ C(conj Ev(conj Cur(spill_child u child fresh ev rec kind m _ NZ Link Sp)))).
destruct Start as[Same|(c2&Act&Em)].
{ exfalso;unfold YE in Same,Ev;rewrite Ev in Same;injection Same as ->;lia. }
unfold YE in Act,Ev;rewrite Ev in Act;injection Act as<-.
destruct Em as(tab&keys&ord&_&T&S8&S24&K&Od&P&Ak&Ao).
assert(Zero:YHR u child=0)by(unfold YHR;rewrite T,S24;reflexivity).
pose proof(YlN0 a u root stack ev rec tail l Nest Xa Band High Heap)as Q;change(Y3z u frames=Y3z a frames)in Q;change(YHR u child+Y3z u frames<=N);rewrite Zero,Q;exact Oa.
Qed.
End QdeI.
Module QdeJ.
Import Qxx Qtk QjO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import Qeb BBCopy BBPc Qlt Qat Qdw Qd5 Qan QaF Qcn FrameIterationWork Qa5 QbU Qam QbR Qbr QaR QaI QbF Qai QaA Qb9 QJ Qab Qaj QiH QhE Qd7 QcUa Qpg Qgw QcUe QqO Qjp QcS5 QaQ QN QG Qap Qay Qcu.
Import QcVU Q6n Qji Qqe QdU QjP QqM QcVW Qqv QcR2 QfL QcSB Qj1 QcVp QcW1 QcW8 Qht.
Import Qkf.
Import Parameters.
Import SourceSemantics.
Import Qlt QdU Qat Qd5 Qan QaF QbR QbF Qai QJ Qab QjP Qjp Qj1 QN QG QoW Qccw QcS5 QwJ Qpg Ql6 Qd1w Qd1x Qxf Qd20 Q6n QhE Qcu QcLJ QcPG QcPI QcPO QcPR QcPQ QcPN QcPM QTt QcPU QaQ Qaa Qaj.
Import HostMemory.
Import Qeb Qg8 BBCopy QaF Qcn FrameIterationWork Qa5 QbU QbR Qbr QaR QaI QbF Qai QaA QJ Qab Qna QjP QcKJ Qd7 QcPs QcPo QcPq Qjp Qj1 QcPp QcPu QG Qap.
Import Qht QcPU Qdw QdU QcKC QcQ0 QoW QcNk QcNb Qji QcPr QcPw Qan Qay QjO QqA Qa3 Qgi Qvv QyQ Qb9 QgG.
Import QN QT Qam Qa6 QlW Qbb QqB Qaa QaP.
Import alignment.
Import list.
Import QaP Qcqx Qd0x QcKa Qd21 Qd22 Qao Qcr5.
Import words alignment.
Import panSem.
Import QaQ Qau Qa7 QaT Qd24 Qd28 Qd0x QAk Qd5 QbF QcKa.
Import pan_commonProps.
Import Qau QaQ.
Import Qeb BBCopy Qd5 QaF QbR QbF QJ Qab Qaj QN QG.
Import Qat Qan QcRv QaI Qd28 Qd29 Qd1y Qd2A Qgi Qd2B Qd2C Qxf QcUe Ql6 QcUa Qlt QwJ.
Import Qd2D Qd2E QcKa QcTv Qgw Q6n QfJ BBPc Qcn QbU QjO.
Import Parameters SourceSemantics.
Import Qd2G QcPr Qg8 Qna Qd7 QgA Qjw BBPc.
Import QbxR Q8Z Qam QaA QJ Qap QaT QT QD2 Qaa Qao Qab QN Qd9u Qaj Q4Y Qd9v QdA0 Qd2D Qd2E Qd2H Qd9z QdA1 QdA2.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdA3 QdeI.
Local Opaque evaluate Yi guestAst.
    Theorem YlN3 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall x,Live x ->YZ x bs tx msg fence first owns) ->Ym4 start lower ->Yrk start lower ->YkM head lower Live ->forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->lower+1<=clock x ->source_work YF YR(dec_clock x)=Some j ->live_history Live head x ->Live x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in ~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc -> (List.In(w2n op)YoZ ->Ye5 a op) ->(w2n op=255 ->Ye5 a op) ->Yfk a u bs tx msg fence first ->Yaw a ->forall N,tally x N ->tally y N.
Proof.
intros D start At U P Bound Geo Front Query Tables Warm Sites Meter x y j Past On Run Next Cut Tx W Hist Lx Head Store pc u op a NC Pc Here Fetch Call End Launch Des Move Links N O.
pose proof Head as((Bank&_) & (Full&_&Owned&_) &_).
pose proof Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_).
pose proof(proj1 L)as(E&Cur&_).
assert(Cx:YaI x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cx)as((l&X) &_).
assert(Entry:Yl a=Yl x)by reflexivity.
pose proof(Ygw x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
assert(Ca:YaI a ev rec tail)by exact(Yjf3 a x ev rec tail Entry Cx).
pose proof(YBY x a bs tx msg fence first Entry Owned)as Oa.
destruct(Yjfe input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns Live D At U P Bound Geo Front Query Tables Warm Sites Meter x y j Past On Run Next Cut Tx W Hist Lx Head Store pc u op ev rec tail NC Pc Here Fetch Call End Cx Launch)as(Obs&Cells).
destruct(Yjqk input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns Live D At U P Bound Geo Front Query Tables Warm Sites Meter x y j Past On Run Next Cut Tx W Hist Lx Head Store pc u op ev rec tail NC Pc Here Fetch Call End Cx Launch Move Links)as(Ex&Heap0);pose proof(Heap0 Des)as Heap;clear Heap0.
apply(YlMy u y);[rewrite End;reflexivity|].
refine(YlMz a u root stack ev rec tail N Nest Ca Ex Obs _(YlMy x a N eq_refl O)).
intros p r c[I|I]Oc.
- injection I as<- <-.
destruct(Yjqa a root stack ev rec tail l c Nest Xa Oc)as[B|(b&len&R&C)];[|exact(Heap ev rec b len c(or_introl eq_refl)R C Oc)].
refine(Cells Des c B _);intros _ l0 d n0 L0 D0 D16 Small Up Low.
exact(Yjqn a root stack ev rec tail l bs tx msg fence first c l0 d n0 Nest Xa Ca Oa L0 D0 D16 Small Up Low Oc).
- destruct(Yjqc a root stack ev rec tail l p r c Nest Xa I Oc)as[B|(b&len&R&C)];[|exact(Heap p r b len c(or_intror I)R C Oc)].
apply Obs;split;[now right|].
destruct(YaM _ _ _ Nest)as((_&Gap&_) &_).
intros ->;rewrite Yo in B by(pose proof(w2n_lt ev);lia);lia.
Qed.
End QdeJ.
Module QdeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbxR QZ QT Q8Z Qao QfI QJ Q4Y QlS QN QaT Qae Qad.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QN QT QZ Qa6 QlW Qae Qad Qbb QqB Qaa QaP.
Import list.
Import QaP Qcqx QZ QT QD2 Qaa Qao Qab QlS QN QCC Qae Qad QbAT QfI QaS Qd9u Q4Y Qar QDs Qd9z Qd9v QdA0.
Import panSem.
Import Qxx Qtk.
Import SourceSemantics Parameters.
Import asm.
Import extra.
Import BBCopy BBPc Qat Qd5 FrameIterationWork Qa5 QbR Qbr QaR QaI QbF QJ Qab QiH QhE QcUa Qpg Qgw QcUe QqO QcS5 QN.
Import QcVU Q6n Qji Qqe QdU QjP QqM QcVW Qqv QcR2 QfL QcSB Qj1 QcVp QcW1 QcW8 Qht.
Import Qkf.
Import SourceSemantics.
Import QdU Qat Qd5 QbR QbF QJ Qab QjP Qj1 QN QoW Qccw QcS5 Qar QwJ Qpg Ql6 Qd1w Qd1x Qxf Qd20 QlS Q6n QhE QcLJ QcPG QcPI QcPO QcPR QcPQ QcPN QcPM QTt QcPU Qaa Qad.
Import HostMemory.
Import BBCopy QZ QbZ FrameIterationWork Qa5 QbR Qbr QaR QaI QbF QJ Qab QjP QcKJ QcPs QcPo QcPq Qj1 QcPp QcPu QN.
Import Qht QcPU QdU QcKC QcQ0 QoW QcNk QcNb Qji QcPr QcPw QqA Qa3 Qgi Qvv QyQ QT Qd0x QcKa Qar Qd21 Qd22 Qao Qcr5.
Import words alignment.
Import Qau Qar Qa7 Qae Qad QaT Qd24 Qd28 Qd0x QlS QfI QAk Qd5 QCC QbF QcKa.
Import pan_commonProps.
Import Qau.
Import BBCopy QZ Qd5 QbR QbF QJ Qab QlS QN Qae.
Import Qat QcRv QnS QaI Qar Qd28 Qd29 Qd1y Qd2A Qgi Qd2B Qd2C Qxf QcUe Ql6 QcUa QwJ.
Import Qd2D Qd2E QcKa QcTv Qgw Q6n QfJ BBPc.
Import Parameters SourceSemantics.
Import Qad.
Import Qd2G QcPr QgA Qjw BBPc.
Import Qd2D Qd2E Qd2H Qd9z QdA1 QdA2 QdA3 QbAT QD2 QH4.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdA3 QdAP QdeI.
Local Opaque evaluate Yi guestAst.
  Theorem YlN4(s t:S)root stack ev rec tail l tab Cell:nested_frames root stack((ev,rec)::tail) ->YaI s ev rec tail ->xinv ev rec tail l s ->YaB t ev rec ->Yd9 s t ev rec ->Yj s ev 136=panSem.Word tab -> (forall c,YRF s ev c ->Cell c) -> (forall p r b len c,List.In(p,r)tail ->YeP s p b len ->YA b len c ->YRF s p c ->Cell c) -> (forall c,YSc s tab c ->Cell c) ->Yjsk s t ev tab Cell ->forall N,tally s N ->tally t(N+1).
Proof.
intros Nest Cs Xs Ex Obs T Rows Older Live[Keep|(y&z&key&value&ret&My&Range&Dom&Mono0&Ty&Ky&Vy&Run&Sy&Zt)]N O.
{ refine(YlMx t N _ _(YlMz s t root stack ev rec tail N Nest Cs Ex Obs _ O));[lia|].
intros p r c[I|I]A;[injection I as<- <-;exact(Keep c(Rows c A))|].
destruct(Yjqc s root stack ev rec tail l p r c Nest Xs I A)as[B|(b&len&Seg&In)];[|exact(Keep c(Older p r b len c I Seg In A))].
apply Obs;split;[now right|];destruct(YaM _ _ _ Nest)as((_&Gap&_) &_).
intros ->;rewrite Yo in B by(pose proof(w2n_lt ev);lia);lia. }
pose proof(O ev rec tail Cs)as Os.
intros e r0 t0 C;pose proof(YiMq s t ev rec tail root stack Cs Nest(proj1 Ex)Obs)as Ct.
rewrite(YJC t _ _ _ _ _ _ C Ct);clear C e r0 t0.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Xs as(_& (Pk&Tail&Sep) &_).
pose proof Pk as(tab0&okeys&onodes&oord&ocap&size&stride&T0&Ready&Order&_).
rewrite T in T0;injection T0 as<-.
pose proof Order as Order0;unfold YsN in Order0;destruct Order0 as(O1&O2&O3&O4&O5).
change scratchStart with 2952790016 in*.
assert(P136:w2n(ev+n2w 136)%w=w2n ev+136)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(P104:w2n(ev+n2w 104)%w=w2n ev+104)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct Range as(hy&Hy&Hy1&Hy2&Hy3).
assert(Mono:forall low,YaK low(globals s) ->YaK low(globals y)).
{ intros low(h&Hh&L1&L2);destruct(Mono0 h Hh)as(stop&Hs&L3).
exists stop;split;[exact Hs|]. unfold Yn in Hs;rewrite Hy in Hs;injection Hs as<-;split;[lia|exact Hy2]. }
assert(Ry:YnC y tab okeys onodes oord ocap size stride)by exact(YWn s y tab okeys onodes oord ocap size stride Ready Dom Mono(fun c B=>Sy c(Live c B))).
assert(Hdr:forall i,i<88 ->Yj y tab i=Yj s tab i).
{ intros i I;apply Sy,Live;left;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Old:YHR y ev=YHR s ev)by(apply YlMv;intros c A;exact(Sy c(Rows c A))).
assert(Ey:Yj y ev 136=panSem.Word tab).
{ rewrite<-T;exact(Sy _(Rows _(or_introl eq_refl))). }
assert(Ez:Yj z ev 136=panSem.Word tab).
{ rewrite<-Ey;refine(Yf5T y z tab okeys onodes oord key(ev+n2w 136)%w ocap size stride value ret Ry My Ty Ky Vy Run _ _).
- change(w2n Yy)with 2952790016;lia.
- unfold YGh,YtY;rewrite P136;lia. }
pose proof(YlN1 y z tab okeys onodes oord key ocap size stride value ret ltac:(lia)Ry My Ty Ky Vy Run)as(p1&q1&P1&Q1&Add).
assert(New:YHR t ev<=YHR s ev+1).
{ rewrite<-Old,(YlMu z t ev).
- unfold YHR;rewrite Ey,Ez,P1,Q1;exact Add.
- apply Zt;intro E;apply(f_equal(@w2n 64))in E;rewrite P104,P136 in E;lia.
- intros t1 T1;rewrite Ez in T1;injection T1 as<-.
apply Zt;intro E;apply(f_equal(@w2n 64))in E;rewrite P104,Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(YHR s ev+Y3z s tail<=N)in Os;change(YHR t ev+Y3z t tail<=N+1).
rewrite(YlMw s t tail);[lia|].
intros p r I;apply YlMv;intros c A.
{
destruct(Yjqc s root stack ev rec tail l p r c Nest Xs I A)as[B|(b&len&Seg&In)].
+apply Obs;split;[now right|].
intros ->;rewrite Yo in B by(change(dimword 64)with 18446744073709551616;lia);lia.
+destruct Ready as(? & ? & ? & ? & ? & ? & ? & ? & (_&Head&_) &_&_&_&_&_&_&_&Sb&_&_&_&_& (h&Hh&_&Max) &_).
pose proof(Yjqh s p r b len h(Tail p r I)Hh Seg)as Low.
assert(Cc:w2n c+8<=w2n h)by(unfold YA in In;lia).
rewrite Zt.
2:{ intros ->;rewrite P104 in Cc;change(w2n Yy)with 2952790016 in Max;lia. }
rewrite(Yf75 y z tab okeys onodes oord key c ocap size stride value ret Ry My Ty Ky Vy Run).
*exact(Sy c(Older p r b len c I Seg In A)).
*apply Mono;exists h;exact(conj Hh(conj Cc Max)).
*apply(Yf84 s y tab stride c Hdr).
exact(Sep tab stride T(proj2(Head 8 _(or_intror(or_intror(or_intror eq_refl)))))Sb p r b len I Seg c In). }
Qed.
End QdeK.
Module QdeL.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import lemmas.
Import extra.
Import alignment.
Import list.
Import words alignment.
Import panSem.
Import pan_commonProps.
Import alist.
Import Ast.
Import SourceSemantics Parameters.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qxx Qtk.
Import BBPc QiH QcUa Qgw QcUe QqO.
Import QcVU Qqe QqM QcVW Qqv QcR2 QfL QcSB QcVp QcW1 QcW8.
Import Qkf Qat Qccw QcS5 QwJ Qpg Ql6 Qd1w Qd1x Qd20 Q6n QhE QcLJ QcPG QcPI QcPO.
Import QcPR QcPQ QcPN QcPM QTt.
Import BBCopy FrameIterationWork Qa5 Qbr QaR QaI QbF QJ Qab QjP QcKJ QcPs QcPo QcPq Qj1 QcPp QcPu.
Import Qht QcPU QdU QcKC QcQ0 QoW QcNk QcNb Qji QcPr QcPw QqA Qa3 Qgi Qvv QyQ.
Import QN QT Qa6 QlW Qbb QqB QaP Qcqx Qd0x QcKa Qd21 Qd22 Qao Qcr5.
Import Qa7 QaT Qd24.
Import BBCopy.
Import QcRv QaI Qd1y Qd2A Qd2B QcUe Ql6 QcUa.
Import Qd2E QcTv QfJ BBPc.
Import Qd20 QdU QxE QtP Qau.
Import FrameIterationWork Qji Q0J QmM QqM.
Import QbDe QeN.
Import QiQ.
Import QbWi Qbes Qbs.
Import Qbex QbnC.
Import QUQ QbBs.
Import SiteTracker.
Import Qc2F Qd29 Qbez QDI QxH Qbeu QFp Qbew QT QcK Qjd Qjt QjS QJ Qud Qat QvH Qpv QlU Qgw QwJ QbWc Qgi Qao QbF QAk Qab QcKa Q6n QN Qa3 Qd2D Qd2C Qd28 Qd0x QdAG QdAH QcVV QcRt QcR1 Qkf QfL QqA.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qcfr Qd28 Qd2C QdAI QdAJ Qrc QcVW Qqv Qkf QfL QcR1 QcR2 QdAP QdAQ QdU QdA2 Qd2H.
Import Qd2G Qd28 Qd1e Qd1r QdAM QdA3 QdAN QdA1.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Import QdAR QdeI QdeK.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  End QdeL.
Module QdeM.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import lemmas.
Import extra.
Import alignment.
Import list.
Import words alignment.
Import panSem.
Import pan_commonProps.
Import alist.
Import Ast.
Import SourceSemantics Parameters.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qxx Qtk.
Import BBPc QiH QcUa Qgw QcUe QqO.
Import QcVU Qqe QqM QcVW Qqv QcR2 QfL QcSB QcVp QcOU QcW1 QcW8 QdY.
Import Qkf Qlt Qat QbI QvL Qccw QcS5 QwJ Qpg Ql6 Qd1w Qd1x Qd20 Q6n QhE Qcu QcLJ QcPG QcPI QcPO.
Import QcPR QcPQ QcPN QcPM QlX QsC QTt Qb3 Qac QaQ.
Import Qeb BBCopy Qaw QbZ QaF Qcn FrameIterationWork Qa5 QbU QaG Qah Qcs Qbr QaR QaI QbF Qai Qcj QaA QJ Qab QjP QcKJ Qd7 Qk0 QcPs QcPo QcPq Qjp Qj1 QcPp QcPu QY QG Qap Qas.
Import Qht QcPU Qdw QaL QdU QcKC QcQ0 QoW QcNk QcNb Qhr Qji QcPr QcPw Qe5 Qan Qay QjO QqA Qa3 Qgi Qvv QyQ Qb9 QgG.
Import QN QT Qam QZ Qa6 QlW QQ Qbb QqB QaP Qcqx Qd0x QcKa Qar Qd21 Qd22 Qao Qcr5.
Import Qa7 QaT Qd24.
Import Qeb BBCopy.
Import Qja QcRv QaI QaL Qd1y Qd2A Qd2B QcUe Ql6 QcUa.
Import Qd2E QcTv QfJ Qe5 BBPc Qcn QjO.
Import Qd20 Qhr QdU Qcq QxE QtP Qls Qri Qau.
Import QsC QaF FrameIterationWork QbU QbI Qji Q0J QeG QmM QqM QvL QdY QlX Qas.
Import QbDe QeN Qam Q4Y.
Import QiQ.
Import QbWi Qbes Qb3 Qai Qbs.
Import Qbex QbnC.
Import QZ QUQ QbBs.
Import SiteTracker.
Import Qc2F Qd29 Qbez Qaw Qan QDI QxH Qbeu QFp Qbew QT QcK Qjd Qjt Qah QQ Qac QjS QJ Qud QY QG Qat QvH QaQ Qar Qpv QlU Qgw QwJ Qlt QbWc Qgi Qao QaG QbF QAk Qab QcKa Q6n QN Qa3 Qd2D Qd2C Qd28 Qd0x QdAG QdAH QcVV QcRt QcR1 Qkf QfL QqA.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qcfr Qd28 Qd2C QdAI QdAJ Qrc QcVW Qqv Qkf QfL QcR1 QcR2.
Import Qla Qls Qd2G Qd28 Qcp2 Qd1e Qd1r QdAB QdAM QdA3 QdAN.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Import QdAO QdeI.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YlN5 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall x,reached driver head Yb7 x ->YbC x log) -> (forall x,Live x ->YZ x bs tx msg fence first owns/\ Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) ->Yrk start(lower+1) ->Y1s start(lower+1) ->YjdU start(lower+1) ->forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower+1<=clock y ->source_work YF YR(dec_clock x)=Some j ->Live x ->Live y ->YrW start bs pl rows n bo arr tx log buf msg fence first x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in ~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc -> ~Ye5 a op ->reached driver head Yz a ->List.In(w2n op)YfP ->Yfk a u bs tx msg fence first -> ((w2n op=60 \/List.In(w2n op)YnS) ->Yem a) ->List.In(w2n op)YoZ ->forall N,tally x N ->tally y N.
Proof.
intros D start At U P Bound Geo Front Query Journal Tables Light LaunchReady CellsReady x y j Past On Run Next Ly W Lx Lvy Prot Head pc u op a NC Pc Site Fetch Call EndClock No Here Writer Move Copy Byte Orders.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(End:Yl y=Yl u)by(rewrite EndClock;reflexivity).
assert(TimeU:lower+1<=clock u)by(rewrite EndClock in Ly;exact Ly).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Entry:Yl a=Yl x)by reflexivity.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Yma start x Yb7(lower+1)M(Yab _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena0.
assert(Arena:Y7 a)by exact Arena0.
destruct(YjfY start x a bs pl rows n bo arr tx log buf msg fence first Entry Prot)as(root&stack&ev&rec&tail&l& [Nest Cx Xa Ca Ra Sa]).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
pose proof Prot as(Full&Old&Owned&Order&Store).
destruct(LaunchReady head bs pl rows n bo arr tx log buf msg fence first Live At(fun z L=>ex_intro _ owns(conj(proj1(Tables z L))Query)))as(Selected&Cr&WarmHead&Launches&Quiet&Paid&Create).
pose proof(proj1(proj1 Head))as Bank.
pose proof Bank as(ev0&rec0&tail0&rt0&st0&Exec0&_&_&_&_&Buf0&_).
assert(Bufx:Yad x ev).
{ pose proof(proj1(proj1 Exec0))as E0;pose proof(proj1 Cx)as E1;unfold YE in E0,E1;rewrite E1 in E0;injection E0 as<-;exact Buf0. }
assert(Buffer:Yad a ev)by exact(Yed x a ev eq_refl Bufx).
assert(Xe:YaB x ev rec)by exact(Yey a x ev rec eq_refl(proj1 Xa)).
assert(Lh:Live x/\YhO start head bs pl rows n bo arr tx log buf msg fence first Live x)by exact(conj Lx Head).
assert(Aux:You bs tx msg fence first x/\Ypo head bs msg x)by exact(conj(proj2(proj1 Head))(proj1(proj1(proj2(proj2 Head))))).
assert(Handlers:Y97(w2n op)Yz a a ev rec tail).
{ destruct(classic(w2n op=244 \/w2n op=250))as[Kind|NQ].
{ exact(Quiet x y j Past On Run Next Ly Lh Bank W pc u op Pc Site Fetch Call NC EndClock No Writer Kind Arena ev rec tail root stack l Xa Nest Bufx Ra). }
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|NP].
{ exact(Paid x y j Past On Run Next Ly Lh Aux Bank W pc u op Pc Site Fetch Call NC EndClock No Writer Kind Arena ev rec tail root stack l Cx Xa Nest Bufx Ra). }
assert(Kind:w2n op=240 \/w2n op=245)by(clear -Byte NQ NP;cbn[YoZ List.In]in Byte;intuition congruence).
exact(Create x y j Past On Run Next Ly Lh Aux Bank W pc u op Pc Site Fetch Call NC EndClock No Writer Kind Arena ev rec tail root stack l Cx Xa Nest Bufx Ra). }
destruct(Launches x y j Past On Run Next Ly Bank W pc u op Pc Site Fetch Call NC EndClock No Writer Byte Arena ev rec tail root stack Cx Xe Nest Bufx)as(_&Route).
pose proof(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime&_&Before&After&Warm&Core&Links&Names).
pose proof(proj1 Names)as Jname.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
pose proof(Yo5 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a(dec_clock x)eq_refl Warm)as Ax.
destruct(YXS x pc ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Ax(proj1 Xa))as(_&Child&W1&W2).
pose proof Runtime as(_&_&_&_&_&_&_&Fit&Rt1&Rt2&_&_&Bs&Ts&_).
pose proof(YwU input ctxt s0 k a bs tx log D M Site Bs Ts Jname Fit)as KeyGap.
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail Cx(proj2(proj1 Head))Saved).
- exact(YuT head x bs tx msg fence first ev owns Query(proj1(Tables x Lx)) (YuU head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))Cx Missing)). }
pose proof(YfD bs tx msg fence first x a ev eq_refl Target)as Ta.
  destruct(Yim input ctxt s0 k a D Site)as(block&kb&_&_&_&Key&_).
destruct(YkC input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Sa)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
assert(Bundle:Yjh a bs pl rows n bo arr tx log buf msg fence first ws kb(Yoa a((ev,rec)::tail))).
{ refine(YEb a bs pl rows n bo arr tx log buf msg fence first _ ws item kb Sa _ Ra ltac:(lia)Cache).
destruct(YBY x a bs tx msg fence first eq_refl Owned)as(sel&Rt&All).
exists sel;split;[exact Rt|].
intros p r J b len Item;exact(conj(All ev rec tail Ca p r J b len Item) (Yzm x a msg eq_refl Old ev rec tail Ca p r J b len Item)). }
destruct(YYB bs pl rows n bo arr tx log buf msg fence first ws kb _ a Bundle)as(stamp&Pinned).
pose proof(Ya3 x a bs tx msg fence first eq_refl owns(proj1(Tables x Lx)))as Rx.
assert(Word:forall sel b len q,YZ a bs tx msg fence first sel ->sel b len ->YA b len q ->w2n msg+176<=w2n b ->memory u q=memory a q).
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
intros sel b len q Rs O C Lb.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|NQ].
{ refine(Qcfr.history_quiet_dispatch q input ctxt s0 k(lower+1)a u(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site Call TimeU Kind Fetch Fe Gap(proj1 Xa)Buffer Arena Runtime Layout Child W1 W2 _ _).
- unfold YA in C;lia.
- split;[reflexivity|exists sel;split;[exact Rs|split;[unfold YA in C;lia|exists b,len;exact(conj O C)]]]. }
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|NP].
{ refine(Yjs3 sel b len q input ctxt s0 k(lower+1)a u(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site Call TimeU Kind Fetch Fe Gap(proj1 Xa)Arena Layout Child W1 W2 Buffer Runtime Ta Jname _ Rs O C After KeyGap Lb).
pose proof(YCu(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Selected head x y j At Past On Run Next Ly Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch Kind ev rec(proj1 Xa)Fe Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
intros h AtH En pre Prefix Time.
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buffer Arena h pre AtH En Prefix Time))). }
assert(Kind:w2n op=240 \/w2n op=245)by(clear -Byte NQ NP;cbn[YoZ List.In]in Byte;intuition congruence).
pose proof(YCu(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(YiD5 input ctxt s0 k(lower+1)D U P WarmHead Cr head x y j At Past On Run Next Ly Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch Kind Arena ev rec(proj1 Xa)Fe Gap Buffer)as Ready.
assert(Ctx:forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->YJH d e ev rec)by(intros d e Kd Hit Eq;exact(proj1(proj2(Ready d e Kd Hit(reached_trans _ _ _ _ _ _ Site Hit)Eq)))).
destruct(Links bs tx Bs Ts)as(FieldsR&RowsR&_).
assert(Init:Yj a ev 168=Yj a msg 152)by(rewrite !Ybs;exact(f_equal panSem.Word(proj1 Child))).
assert(Link:Ykv a msg 152).
{ destruct Ax as(c&cr&r&t&_&_&_&_&_& (flr&Access) &L&H0).
intros h Ptr.
destruct(YyA a bs tx h msg fence first owns c flr r t Rx Ptr(Qxm.YiU(dec_clock x)a flr c r t eq_refl Access)L H0)as(A&_&_&_&Raa&_).
change(memory(dec_clock x))with(memory a)in L;exists r;split;[rewrite A,L;apply Ybs|exact Raa]. }
exact(Yjs7 sel b len q root stack tail l input ctxt s0 k(lower+1)a u ev rec bs pl rows n bo arr tx log msg fence first buf(w2n op)D Rs O C Lb Fetch U P Site Kind Call TimeU Nest Xa Arena Buffer Layout Ta Ra Ctx Init Link Jname FieldsR RowsR). }
assert(Started:YE u ev \/(exists child,YE u child/\YjrU u child)).
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|NQ].
{ exact(Yjsf input ctxt s0 k(lower+1)a u(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site Call TimeU Kind Fetch Fe Gap(proj1 Xa)Buffer Arena Runtime Layout Child W1 W2). }
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|NP].
{ refine(Yjse stamp ws kb _ root stack tail l input ctxt s0 k(lower+1)a u(w2n op)ev rec bs pl rows n bo arr tx log buf msg fence first D Work KeyGap(proj1 Work)Before After Pinned Ca Nest Xa U P Site Call TimeU Kind Fetch Fe Gap(proj1 Xa)Arena Layout Child W1 W2 Buffer Runtime Ta Jname _(ex_intro _ owns Rx)).
pose proof(YCu(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Selected head x y j At Past On Run Next Ly Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch Kind ev rec(proj1 Xa)Fe Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
intros h AtH En pre Prefix Time.
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Buffer Arena h pre AtH En Prefix Time))). }
assert(Kind:w2n op=240 \/w2n op=245)by(clear -Byte NQ NP;cbn[YoZ List.In]in Byte;intuition congruence).
pose proof(YCu(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(YiD5 input ctxt s0 k(lower+1)D U P WarmHead Cr head x y j At Past On Run Next Ly Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch Kind Arena ev rec(proj1 Xa)Fe Gap Buffer)as Ready.
assert(Ctx:forall d e,w2n op=(if d:bool then 245 else 240) ->reached Yz a(YfF d)e ->Yl e=Yl a ->YJH d e ev rec)by(intros d e Kd Hit Eq;exact(proj1(proj2(Ready d e Kd Hit(reached_trans _ _ _ _ _ _ Site Hit)Eq)))).
destruct(Links bs tx Bs Ts)as(FieldsR&RowsR&_).
assert(Init:Yj a ev 168=Yj a msg 152)by(rewrite !Ybs;exact(f_equal panSem.Word(proj1 Child))).
assert(Link:Ykv a msg 152).
{ destruct Ax as(c&cr&r&t&_&_&_&_&_& (flr&Access) &L&H0).
intros h Ptr.
destruct(YyA a bs tx h msg fence first owns c flr r t Rx Ptr(Qxm.YiU(dec_clock x)a flr c r t eq_refl Access)L H0)as(A&_&_&_&Raa&_).
change(memory(dec_clock x))with(memory a)in L;exists r;split;[rewrite A,L;apply Ybs|exact Raa]. }
exact(Yjsh stamp ws kb _ root stack tail l input ctxt s0 k(lower+1)a u ev rec bs pl rows n bo arr tx log msg fence first buf(w2n op)D Work KeyGap(proj1 Work)Before After Pinned(ex_intro _ owns Rx)Fetch U P Site Kind Call TimeU Nest Xa Arena Buffer Layout Ta Ra Ctx Init Link Jname FieldsR RowsR). }
refine(YlN2 start x a u y root stack ev rec tail l(lower+1)bs tx msg fence first Entry End Nest Cx Xa Route Started _(YBY x a bs tx msg fence first eq_refl Owned)Old Word Orders).
assert(Iter:Yj3l start(lower+1)head x y j ev rec tail root stack).
{ unfold Yj3l;split;[exact At|]. split;[exact Past|]. split;[exact On|]. split;[exact Run|]. split;[exact Ly|].
split;[exact W|]. split;[exact(Yjf3(dec_clock x)x ev rec tail eq_refl Cx)|exact Nest]. }
intros q Q.
exact(YjdW start head(lower+1)bs pl rows n bo arr tx log buf msg fence first Live CellsReady At(fun z L=>ex_intro _ owns(conj(proj1(Tables z L))Query))x y j ev rec tail root stack Iter Next Lx Head pc u op Pc Site Fetch Call NC EndClock No Writer Byte Arena q(frame_launch_cell a ev rec tail l q Fe Gap Xa Q)).
Qed.
End QdeM.
Module QdeN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qlg QaD QbxR QaMf QZ QsH QT Qag Q8Z Qcl Ql8 Qao QfI Qam QaG QdM QQ Qac QaA Qaf QJ Qbv Q4Y QlS QmX QN Qap QaT QiN Qae Qaz Qad.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QN QT QU Qam QZ QmX Qa6 QlW QQ Qae Qad Qbb QqB Qaa Qaz QaP.
Import list.
Import QaD Qd1u QBW QaP Qcqx Qd1v QmX QaG Qag Qcl QdM QZ QT QU QD2 Qaa Qao QQ Qac Qab QlS QN QCC QbAE Qae Qad QfI Qbzx QbDp QBl QaS Qd9u Qaj QbDo Q4Y Qbn QY Qba Qar QPp Qd9z Qd9v QdA0.
Import panSem.
Import QJN QdA1 QbAX QbAE.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdeI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque evaluate Yi guestAst.
  Definition union_site:=match Yvg with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
Definition YlN6:=match union_site with Call _ _ es=>es|_=>[]end.
Lemma YlN7(x:S)p ls rt child src:code x=Yi ->Ya x(strlit "child")child ->Yj x child 136=panSem.Word src ->QJ.entry_call x(strlit "htab_union_into")YlN6 p ls rt ->FLOOKUP ls(strlit "src")=Some(ValWord src).
Proof.
intros C Ch Cell(vs&A&L&_).
change YlN6 with[List.nth 0 YlN6(Const(n2w 0));panLang.Load One(QU.increment(strlit "child")(n2w 136))]in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval x(List.nth 0 YlN6(Const(n2w 0))))as[v0|];[|discriminate A].
destruct(eval x(panLang.Load One(QU.increment(strlit "child")(n2w 136))))as[v1|]eqn:E1;[|discriminate A].
pose proof(QmX.YtG _ _ _ _ _ _ Ch Cell E1)as ->.
cbn[option.OPTION_BIND]in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as _<- _|discriminate L].
cbn[ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YlN8(start s t:S)parent prec hp rv child ct count:mapped start ->YH parent ->YE start parent ->Yn start hp ->reached Ydl start YWi s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YcC s parent prec -> (forall l data cap,Yj s parent 88=panSem.Word l ->Yj s l 0=panSem.Word data ->Yj s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->YDH hp data cap) ->w2n prec+104<=w2n parent ->YjqT s parent ->w2n child+280<=w2n prec ->Ya s(strlit "child")child ->Yj s child 136=panSem.Word ct ->scratchStart<=w2n ct ->w2n ct+88<=w2n child ->Yj s ct 24=panSem.Word count ->w2n count<=Q0M.YkhN ->evaluate(YWi,s)=(Some(panSem.Return rv),t) ->YHR t parent<=YHR s parent+w2n count.
Proof.
intros M Fr Ev H0 At H Al Lim Pk Free0 RecGap OrdS Gc Cw Ct Lct Hct Cc Few Run.
pose proof YAs as BW;pose proof Yjdh as BL.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Check:keeps_key(strlit "ev")Ynd Ydl=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check At))Ev)as Evs.
destruct(Yjq2 _ _ _ _ _ _ _ _ _ At Run)as(x1&u1&E1&A1&B1&Me1).
destruct(Yjq2 _ _ _ _ _ _ _ _ _ A1 B1)as(x2&u2&E2&A2&B2&Me2).
destruct(Yjq2 _ _ _ _ _ _ _ _ _ A2 B2)as(x3&u3&E3&A3&B3&Me3).
destruct(Yjq2 _ _ _ _ _ _ _ _ _ A3 B3)as(x4&u4&E4&A4&B4&Me4).
lazymatch type of B4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq Yo0 Yvg,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Ydl start(Seq Yo0 Yvg)entry)in A4.
destruct(YdE Yo0 Yvg _ _ _ ltac:(intros a b v E;exact(YfQ Yo0 eq_refl a b _ E))B4)as(mid&Loop&Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
assert(Men:mapped entry)by exact Ms.
assert(Pke:YcC entry parent prec)by(refine(Yoi s entry parent prec Pk eq_refl _ _);intros;assumption||reflexivity).
pose proof(YhKb start entry mid parent prec hp M Fr Ev H0 Lim ALoop Pke Loop)as Pkm.
pose proof Pk as Pk0.
destruct Pk as(tab&keys&nodes&ord&tc&size&stride&T136&Ready&Order&Own&RecOrd&TabL&Clear).
destruct Own as(l&data&m&cap&LSlot& (D0&D8&D16) &Hi&Roof&Pos&Fit&End&Disj).
assert(Cs:cap<dimword 64)by(pose proof(w2n_lt l);lia).
pose proof(Free0 l data cap LSlot D0 D16 Cs)as Free.
pose proof Order as Order0;unfold YsN in Order0;destruct Order0 as(O1&O2&O3&O4&O5).
pose proof(TabL l LSlot)as TL.
pose proof Fr as(Pf&Rf&_);change(w2n parent+280<=2965299200)in Rf;change(scratchStart<=w2n parent)in Pf.
change(w2n Yy)with scratchStart in*.
set(P:=YRF s parent).
assert(Band:forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a A;destruct(YjqY s parent prec a Pk0 Fr RecGap A)as[->|[(_&Q&_)|(b&len&Seg&In)]];[right;rewrite Yo by lia;lia|now right|left].
pose proof(Yjqh s parent prec b len hp Pk0 H Seg)as Low;unfold YA in In;lia. }
assert(Sep:Yiy P(YOj l data cap)).
{ intros a A V;exact(Yjqi s parent prec a l data cap hp Pk0 Fr RecGap H LSlot D0 D16 Cs ltac:(change(w2n Yy)with scratchStart in*;exact Hi)ltac:(lia)ltac:(lia)Free A V). }
set(R:=fun a:word 64=>P a \/a=(parent+n2w 88)%w \/a=(parent+n2w 136)%w \/ (exists i,List.In i[32;40;48;80] /\a=(tab+n2w i)%w) \/a=(child+n2w 136)%w \/a=(ct+n2w 24)%w).
assert(C136:w2n(child+n2w 136)%w=w2n child+136)by(apply Yo;lia).
assert(C24:w2n(ct+n2w 24)%w=w2n ct+24)by(apply Yo;lia).
assert(P136:w2n(parent+n2w 136)%w=w2n parent+136)by(apply Yo;lia).
assert(P88:w2n(parent+n2w 88)%w=w2n parent+88)by(apply Yo;lia).
assert(TabI:forall i,List.In i[32;40;48;80] ->w2n(tab+n2w i)%w=w2n tab+i)by(intros i I;apply Yo;cbn in I;intuition lia).
assert(BandR:forall a,R a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a[A|[->|[->|[(i&I& ->)|[->| ->]]]]].
- exact(Band a A).
- right;rewrite P88;lia.
- right;lia.
- rewrite(TabI i I);right;lia.
- rewrite C136;right;lia.
- rewrite C24;right;lia. }
assert(DataHigh:scratchStart<=w2n data ->w2n tab+88<=w2n data).
{ intro Hd;exact(proj1(Clear l data cap LSlot D0 D16 ltac:(lia))Hd). }
assert(SepR:Yiy R(YOj l data cap)).
{ intros a[A|[->|[->|[(i&I& ->)|New]]]]V.
- exact(Sep a A V).
- destruct V as[(j&J&E)|(V1&V2)];[apply(f_equal(@w2n 64))in E;rewrite P88,Yo in E by(cbn in J;intuition lia);cbn in J;intuition lia|lia].
- destruct V as[(j&J&E)|(V1&V2)];[apply(f_equal(@w2n 64))in E;rewrite P136,Yo in E by(cbn in J;intuition lia);cbn in J;intuition lia|lia].
- destruct V as[(j&J&E)|(V1&V2)].
+apply(f_equal(@w2n 64))in E;rewrite(TabI i I),Yo in E by(cbn in J;intuition lia);cbn in I,J;intuition lia.
+rewrite(TabI i I)in V1,V2;destruct Free as[Free|Free];cbn in I;[|specialize(DataHigh Free)];intuition lia.
- assert(Low:w2n a<w2n child+280/\scratchStart<=w2n a)by(destruct New as[->| ->];[rewrite C136|rewrite C24];lia).
destruct V as[(j&J&E)|(V1&V2)].
+apply(f_equal(@w2n 64))in E;rewrite Yo in E by(cbn in J;intuition lia);cbn in J;intuition lia.
+destruct Free as[Free|Free];[|specialize(DataHigh Free)];lia. }
assert(OwnE:Yje entry parent R).
{ exists l,data,m,cap;exact(conj LSlot(conj(conj D0(conj D8 D16))(conj Hi(conj Roof(conj Pos(conj Fit(conj End SepR))))))). }
pose proof(proj2(Yf7f start entry mid parent hp R M Fr Ev H0 Lim BandR(or_intror(or_introl eq_refl))ALoop OwnE Loop))as KeepR.
destruct(Yf65 Yo0 entry mid hp None ltac:(vm_compute;reflexivity)Men H Al Lim Loop Logic.I)as(cur&Hm&Am&Rm).
destruct(YcY _ _ _ _ _ _ Tail)as(b&Store&Next).
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(YaL7 _ _ _ _ _ _(YdJ mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaE union_site(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Next)as(z&Call&Fin).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply YpX in Fin;subst u4.
destruct(YaD YF union_site b)as(j&Wk).
destruct(YCQ _ _ _ _ _ Call Wk)as(vs&fn&ls&sh&val&fin&wk&Args&Look&Body&_& -> &_).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YJ _ _(proj1 M)_ _ AU)Enter)as(-> &dst&src&D&_).
set(en:=set_locals ls(dec_clock b))in*.
assert(AUbody:reached Ydl start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M AUbody)as Mn.
assert(Ge:globals en=globals mid)by exact(proj1(store_keeps _ _ _ _ Store)).
assert(De:memaddrs en=memaddrs mid)by exact(proj1(evaluate_invariants _ _ _ _ Store)).
destruct(Yf7Y start en parent dst(proj1 M)Ev AUbody D)as(caller&_&Mem&_&Eq).
assert(Target:Yj en parent 136=panSem.Word dst).
{ unfold Yj;rewrite Eq,Mem;apply Qbv.loaded_word. } clear Eq Mem.
assert(P96:w2n(parent+n2w 96)%w=w2n parent+96)by(apply Yo;lia).
assert(Kn:forall a,w2n a<>w2n parent+96 ->memory en a=memory mid a).
{ intros a A;apply(Cell a);intros ->;exact(A P96). }
assert(Pkn:YcC en parent prec).
{ refine(Yoi mid en parent prec Pkm De _ _).
- intros low Lw;unfold YaK in*;rewrite Ge;exact Lw.
- intros a A;apply Kn;destruct(YfQF mid parent prec cur a(Yfg _ _ _ Pkm)Fr Hm A)as[->|[->|Lo]];lia. }
assert(Hn:Yn en cur)by(unfold Yn;rewrite Ge;exact Hm).
destruct Pkn as(tab' &keys' &nodes' &ord' &tc' &size' &stride' &T' &Ready' &Order' &_&_&_&Clear').
rewrite Target in T';injection T' as<-.
assert(dst=tab).
{ assert(Q:Yj en parent 136=Yj entry parent 136).
{ unfold Yj;rewrite Kn by lia;apply KeepR;right;right;now left. }
rewrite Target in Q;change(Yj entry parent 136)with(Yj s parent 136)in Q;rewrite T136 in Q;now injection Q. }
subst dst.
assert(TabS:forall i,List.In i[32;40;48;80] ->Yj en tab i=Yj s tab i).
{ intros i I;unfold Yj;rewrite Kn by(rewrite(TabI i I);cbn in I;intuition lia).
apply(KeepR _(or_intror(or_intror(or_intror(or_introl(ex_intro _ i(conj I eq_refl))))))). }
assert(SegS:forall bb len,YeP en parent bb len ->YeP s parent bb len).
{ intros bb len Seg;exact(Yjq3 s en parent tab bb len Target T136(TabS 32 ltac:(cbn;tauto))(TabS 40 ltac:(cbn;tauto))(TabS 48 ltac:(cbn;tauto))(TabS 80 ltac:(cbn;tauto))Seg). }
assert(OrdEn:YjqT en parent).
{ refine(YjqW s en parent OrdS _);intros a A.
rewrite Kn;[exact(KeepR a(or_introl A))|].
destruct(YjqY s parent prec a Pk0 Fr RecGap A)as[->|[(_&_&t0&_&U1&U2&_)|(b0&len&Seg&In)]];[rewrite Yo by lia;lia|lia|].
pose proof(Yjqh s parent prec b0 len hp Pk0 H Seg)as Low;unfold YA in In;lia. }
destruct OrdEn as(tab1&T1&S8&OT).
rewrite Target in T1;injection T1 as<-.
assert(Cb:Ya b(strlit "child")child).
{ unfold Ya;match type of Store with evaluate(?q,_)=_=>rewrite(QaO.Ybf(strlit "child")q ltac:(vm_compute;reflexivity)_ _ _ Store Logic.I)end.
rewrite(QaO.Ybf(strlit "child")Yo0 ltac:(vm_compute;reflexivity)_ _ _ Loop Logic.I).
unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cw. }
assert(Kc:Yj en child 136=panSem.Word ct).
{ unfold Yj;rewrite Kn by(rewrite C136;lia);rewrite(KeepR _(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))));exact Ct. }
assert(Kt:Yj en ct 24=panSem.Word count).
{ unfold Yj;rewrite Kn by(rewrite C24;lia);rewrite(KeepR _(or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact Cc. }
pose proof(YlN7 b _ _ _ child ct(YJ _ _(proj1 M)_ _ AU)Cb Kc Enter)as Src.
assert(Small:tc'<4194304)by(unfold YsN in Order';lia).
destruct(QdeH.YlMt en fin tab keys' nodes' ord' tc' size' stride' ct count val Mn D Small Ready' Src Kt Few Body)as(p0&q0&P0&Q0&Add).
assert(KeepT:Yj fin parent 136=panSem.Word tab).
{ unfold Yj;rewrite(Yjq0 en fin parent tab keys' nodes' ord' tc' size' stride' cur _(parent+n2w 136)%w Mn Fr D Ready' Order' Target Hn Am(proj2 Rm)Body);[exact Target|left;rewrite P136;lia]. }
pose proof(eq_trans Me1(eq_trans Me2(eq_trans Me3 Me4)))as Mt.
change(Yx(set_locals(locals b)fin))with(Yx fin)in Mt.
assert(Mem':memory t=memory fin)by exact(f_equal fst Mt).
rewrite(YlMv fin t parent(fun a _=>f_equal(fun h=>h a)Mem')).
rewrite<-(YlMv s en parent).
- unfold YHR;rewrite Target,KeepT,P0,Q0;exact Add.
- intros a A;rewrite Kn;[exact(KeepR a(or_introl A))|].
destruct(YjqY s parent prec a Pk0 Fr RecGap A)as[->|[(_&_&t0&_&U1&U2&_)|(b0&len&Seg&In)]];[rewrite Yo by lia;lia|lia|].
pose proof(Yjqh s parent prec b0 len hp Pk0 H Seg)as Low;unfold YA in In;lia.
Qed.
Theorem YlN9(s t:S)parent prec child hp bs tx msg fence first ct count:mapped s ->YH parent ->w2n child+280<=w2n parent ->YE s parent ->Ya s(strlit "child")child ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YcC s parent prec ->Ykp s bs tx msg fence first parent ->w2n prec+104<=w2n parent ->YjqT s parent ->w2n child+280<=w2n prec ->Yj s child 136=panSem.Word ct ->scratchStart<=w2n ct ->w2n ct+88<=w2n child ->Yj s ct 24=panSem.Word count ->w2n count<=Q0M.YkhN ->evaluate(Ydl,s)=(None,t) ->YHR t parent<=YHR s parent+w2n count.
Proof.
intros Ms Fr Gap Ev Ch H0 Al0 Lim0 Pk Res RecGap OrdS Gc Ct Lct Hct Cc Few Run.
pose proof YAs as BW;pose proof Yjdh as BL.
pose proof(YbNa Ydl s s t child None(proj1 Ms)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaD YF Ydl s)as(k&W).
destruct(YCQ _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&Lk&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Ms),Fn in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=Yawz s child)in*;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof(path_mapped _ _ _ _ Ms Visit)as Me.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
assert(Sep0:YaLH parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by lia;lia. }
assert(Evc:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by exact Ev.
assert(Chc:Ya en(strlit "child")child)by(unfold Ya,en,Yawz;cbn[set_locals locals set_var];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfQI en z parent child rv(proj1 Me)Evc Chc Sep0)as(u&last&Cut&Mz&Gz&Dz&Bz&Cu&_&At&_).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by lia;lia.
- intros i I;apply(Ycm en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(reached_trans _ _ _ _ _ _ Visit At)as Au.
destruct(YfQA s u parent child YWi(proj1 Ms)Ev Ch Sep0 Au ltac:(vm_compute;reflexivity))as(Keep&G&Lc&_).
pose proof(YbJ _ _ _ _ Au)as Dom.
assert(Offp:forall j,j<=232 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;apply Yo;lia).
assert(Num:forall a,(w2n a<w2n parent \/w2n parent+280<=w2n a) ->memory u a=memory s a).
{ intros a A;apply Keep;intros i I E;subst a;rewrite Offp in A by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H136:memory u(parent+n2w 136)%w=memory s(parent+n2w 136)%w).
{ apply Keep;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H88:memory u(parent+n2w 88)%w=memory s(parent+n2w 88)%w).
{ apply Keep;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Mono:forall low,YaK low(globals s) ->YaK low(globals u))by(intros low Lw;unfold YaK in*;rewrite G;exact Lw).
assert(Pku:YcC u parent prec).
{ refine(Yoi s u parent prec Pk Dom Mono _).
intros a A;destruct(YfQF s parent prec hp a(Yfg _ _ _ Pk)Fr H0 A)as[->|[->|Lo]];[exact H88|exact H136|apply Num;now left]. }
assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact H0).
change(w2n Yy)with scratchStart in*.
pose proof Pk as Pk0.
destruct Pk as(tab&keys&nodes&ord&tc&size&stride&T136&Ready&Order&Own&RecOrd&TabL&Clear).
unfold YsN in Order;destruct Order as(O1&O2&O3&O4&O5).
assert(Tl:w2n tab+88<=w2n parent)by lia.
destruct Own as(l&data&m&cap&LS& (V0&V8&V16) &Lh&Lp&_&_&Le&_).
assert(Th:scratchStart<=w2n tab)by lia.
assert(TabS:forall i,i<=80 ->Yj u tab i=Yj s tab i).
{ intros i I;unfold Yj;apply Num;left;rewrite Yo by lia;lia. }
pose proof(YlN8 s u last parent prec hp rv child ct count Ms Fr Ev H0 Au Hu Al0 Lim0 Pku)as Rows.
assert(Cu0:forall a,YRF s parent a ->memory u a=memory s a).
{ intros a A.
destruct(YjqY s parent prec a Pk0 Fr RecGap A)as[->|[(_&_&t0&_&U1&U2&_)|(b0&len&Seg&In)]];[exact H136|apply Num;left;lia|apply Num;left].
pose proof(Yjqh s parent prec b0 len hp Pk0 H0 Seg)as Low;unfold YA in In;lia. }
assert(Post:YHR last parent<=YHR u parent+w2n count).
{ apply Rows;clear Rows.
- intros l1 d1 c1 L1 D1 E1 B1.
unfold Yj in L1;rewrite H88 in L1;unfold Yj in LS;rewrite LS in L1;injection L1 as<-.
assert(Li:forall i,i<=16 ->memory u(l+n2w i)%w=memory s(l+n2w i)%w)by(intros i I;apply Num;left;rewrite Yo by lia;lia).
unfold Yj in D1,E1;rewrite Li in D1,E1 by lia.
unfold YDH;change(w2n Yy)with scratchStart.
destruct(N.lt_ge_cases(w2n d1)scratchStart)as[Sm|Hd0];[left|now right].
destruct(Res l d1 c1 LS D1 E1 B1 Sm)as(_&owns&Rt&O).
pose proof Rt as(h&_&_&_&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bnd).
assert(h=hp)by(unfold Yn in H0,Hh;rewrite Hh in H0;now injection H0);subst h.
exact(proj2(proj2(Bnd d1(8*c1)O))).
- exact RecGap.
- exact(YjqW s u parent OrdS Cu0).
- exact Gc.
- exact Lc.
- unfold Yj in*;rewrite Num;[exact Ct|left;rewrite Yo by lia;lia].
- exact Lct.
- exact Hct.
- unfold Yj in*;rewrite Num;[exact Cc|left;rewrite Yo by lia;lia].
- exact Few.
- exact Cut. }
rewrite(YlMv s u parent Cu0)in Post.
rewrite(YlMv last _ parent);[exact Post|intros a _;cbn[set_locals memory];now rewrite Mz].
Qed.
End QdeN.
Module QdeO.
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
Import asm.
Import alignment.
Import SourceAllocation.
Import extra.
Import alist.
Import SourceSemantics Parameters.
Import Parameters.
Import SourceSemantics.
Import Qjx QcQy QcP9 Qbxb Qbvr Qaw Qhv Qah QcQ4 QiA Qup Qum Qeu QaP Qcs Qbr QaI Qai QY QG.
Import QcQH QcQI.
Import SiteTracker.
Import QcQb Qar QcQf QiV QP5.
Import Qr6 Qzs QcQo QfR QjZ QjP Qaa Qan QcQx QcQg Qhr Qay QJx Qbzu Qbzv Qto Qt4.
Import Qve QcM Qat QZ Qdw Qgi Qcw Qcn FrameIterationWork Qa5 Qao QfI QbR QaX QaR QQ QbF Qac QCZ Qcp QJ Qab QlL QcQe QcQp QlS QN Qa3 Qru Qcu.
Import QcQm QcQq QcR0 QcQk Qbgb QcQA QcQ8 QbAE QUA QkI Qbzk Qov Qd9z QdA1 QdA3 QdAU Qd0x QdAT QdAV.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QdAW QdeI QdeN.
Local Opaque evaluate Yi guestAst.
  Theorem YlNA(x y:S)child rec parent prev rest root stack bs tx msg fence first:nested_frames root stack((child,rec)::(parent,prev)::rest) ->scratchStart<=w2n prev -> (forall p r,List.In(p,r)((parent,prev)::rest) ->YcC x p r) ->YGM x parent prev ->Ya6 y parent prev ->Yd9 x y parent prev ->Yjt0 x y parent -> (forall p r,List.In(p,r)rest ->YhK8 x y p) ->Yjt2 x y child rec parent prev bs tx msg fence first(YRF x parent) ->YjqU x((parent,prev)::rest) ->YcC x child rec ->Y3z y((parent,prev)::rest)<=Y3z x((child,rec)::(parent,prev)::rest).
Proof.
intros N Low Packets Log St Obs Bank Park Kept Os PkC.
destruct(Ymt _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaM _ _ _ Sub)as((_&Gap&_) &_).
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Older:Y3z y rest=Y3z x rest).
{ apply YlMw;intros p r I;apply YlMv;intros a A.
destruct(Ymt _ _ _ _ _ Sub p r I)as(Ab&Frp).
assert(Gp:w2n r+104<=w2n p)by exact(proj1(proj2(Yjqb _ _ _ _ _ _ _ Sub I))).
assert(High:w2n parent+280<=w2n a ->memory y a=memory x a).
{ intro H;apply Obs;split;[now right|intros ->].
rewrite Yo in H by(pose proof(w2n_lt parent);lia);lia. }
destruct(YjqY x p r a(Packets p r(or_intror I))Frp Gp A)as[E|[(Lo&_)|(b&len&Seg&C)]].
- apply High;rewrite E,(frame_offset p 136 Frp)by lia;lia.
- apply High;lia.
- exact(Park p r I b len Seg a C). }
change(YHR y parent+Y3z y rest<=YHR x child+(YHR x parent+Y3z x rest));rewrite Older.
enough(YHR y parent<=YHR x parent+YHR x child)by lia.
pose proof(Os parent prev(or_introl eq_refl))as Ox.
destruct Kept as[(W&_)|(u&z&pl&rows&n&bo&arr&log&builder&M&Ch&I&Fu&Lu&E& (W&Wc) &B1&B2& (Fz&Lz) &Suf&_)].
{ rewrite(YlMv x y parent W);lia. }
pose proof(YjqW x u parent Ox W)as Ou.
pose proof(proj1(proj1 I))as Au.
destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_).
pose proof PkC as(ct&keys&nodes&ord&tcap&size&stride&P136&Ready&Order&_&RecOrd&_).
pose proof(proj1(proj2 Fc))as RoofC;change scratchEnd with 2965299200 in RoofC.
destruct(Q0M.YkhO x child ct keys nodes ord tcap size stride Ready Order ltac:(lia))as(count&Cell&Few).
pose proof Order as Order0;unfold QCC.YsN in Order0;destruct Order0 as(O1&O2&O3&O4&O5).
change scratchStart with 2952790016 in*.
assert(Uc:Yj u child 136=panSem.Word ct).
{ unfold Yj;rewrite Wc;[exact P136| |].
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i J Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Ut:Yj u ct 24=panSem.Word count).
{ unfold Yj;rewrite Wc;[exact Cell| |].
- rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i J Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);cbn in J;intuition lia. }
pose proof(YlN9 u z parent prev child hp bs tx msg fence first ct count M Fr ltac:(lia)Au Ch Ptr Al Limit Fu Lu Gap Ou ltac:(lia)Uc ltac:(change scratchStart with 2952790016;lia)ltac:(lia)Ut Few E)as Oz.
rewrite(YlMv x u parent W)in Oz.
assert(Kc:YHR x child=w2n count)by(unfold YHR;rewrite P136,Cell;reflexivity).
rewrite Kc.
destruct(Yf66 u z hp M Ptr Al Limit E)as(stop&Hz&_&_&Lz2).
rewrite(YlMv z y parent);[exact Oz|intros a A;apply Suf].
destruct(YjtL z parent prev Fz Fr Low Gap Lz)with(a:=a)as[(b&len&Seg&C)|Sc];[|exact A| |now right].
- intros base cap Hb Hc.
destruct St as(_&_&_&b0&sp&c0&fp&top&Pb&_&Pc&_&_&_&Top&_).
assert(Same:forall i,List.In i[8;232] ->Yj z parent i=Yj y parent i).
{ intros i J;rewrite(B2 i J),(B1 i J);symmetry;exact(Bank i J). }
rewrite(Same 8 ltac:(cbn;tauto)),Pb in Hb;rewrite(Same 232 ltac:(cbn;tauto)),Pc in Hc.
injection Hb as<-;injection Hc as<-;exact Top.
- left;destruct(Yjqh z parent prev b len stop Fz Hz Seg)as(Roofz&Lim).
exists stop;split;[exact Hz|split;[exact Lim|unfold YA in C;lia]].
Qed.
Theorem YlNB input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->reached QG.entry_call start driver head ->w2n YG<=w2n bs ->w2n(YD bs)+59<=w2n tx ->YbV bs tx log bo arr floor ->forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut+1<=clock y ->YbX start x ->YbE(dec_clock x)y j ->Yvh start x ->Ys2 x msg ->YsS x bs tx msg fence first ->YuH x ->YbC x log ->YmJ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x ->Yaw x ->You bs tx msg fence first x ->YiJV x y bs pl rows n bo arr tx log buf msg fence first ->Y5M x ->forall N,tally x N ->tally y N.
Proof.
intros D start Layout U P Res H Low Addr Geo x y j Pre On Run Ony Time Bx Step Full Floor Own Order Jx Warm Links Keys Sites Os N0 Few0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Qaw.Yab _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H(Yck head x Pre)))as Mx.
destruct(Res head x y j H Pre On Run Ony Step Time Bx)as(SO&SM&CB).
pose proof(YiJN input ctxt s0 k cut head x y j D Layout U P Res H Pre On Run Ony Time Bx Step)as Support.
pose proof(YiIW input ctxt s0 k(cut+1) (clock y)D U P Time)as Get.
pose proof(YiIS input ctxt s0 k D)as Clear.
destruct(YiEb input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Time Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yd9 x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaI x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
destruct(Ymt _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
pose proof N as Nn.
inversion Nn as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaM _ _ _ Sub)as((_&Gap&_) &_).
assert(LowPrev:scratchStart<=w2n prev)by(pose proof(proj1 Fc);lia).
assert(St:Ya6 y parent prev)by exact(conj R5(conj R6(conj E R8))).
assert(Bank:Yjt0 x y parent).
{ intros i I;unfold Yj;apply W;right;exists i;split;[cbn in I|-*;tauto|reflexivity]. }
destruct(proj2 Full _ _ _ C)as((_&_& (PkC&Packets&_) &_) & (l&Place&Slot) &_).
pose proof(Packets parent prev(or_introl eq_refl))as Before.
assert(Log:YGM x parent prev)by exact(ex_intro _ l(conj Slot Place)).
  assert(Park:forall p r,List.In(p,r)rest ->YhK8 x y p).
{ destruct(YiJW start x y j bs pl rows n bo arr tx log buf msg fence first floor M Base Low Jx Mx Bx Full Own Floor Warm Addr Links Geo Run Ony Step Keys Sites Get Clear SO Support child rec parent prev rest C Fr ltac:(lia)St Obs Before)as(_&Paths).
assert(Eff:YiHZ x y bs tx msg fence first parent prev rest).
{ destruct Paths as[(Span&Pass)|(u&z&pl1&rows1&n1&bo1&arr1&log1&builder&M1&Ch1&I&Call&Prefix&Suffix&Pass&End)].
- exact(YiHe x y parent prev rest bs tx msg fence first Fr Before Span Pass).
- exact(YiHf x u z y child rec parent prev rest bs pl1 rows1 n1 bo1 arr1 tx log1 builder msg fence first C Floor Own Order Fr ltac:(lia)Before M1 Ch1 I Call Prefix Suffix Pass End). }
exact(proj1(proj2 Eff)). }
assert(Kept:Yjt2 x y child rec parent prev bs tx msg fence first(YRF x parent)).
{ refine(YjtK start x y j bs pl rows n bo arr tx log buf msg fence first floor M Base Low Jx Mx Bx Full Own Floor Warm Addr Links Geo Run Ony Step Keys Sites Get Clear SO Support child rec parent prev rest(YeP x parent)(YRF x parent)C Fr ltac:(lia)St Obs Before _ _ _ _).
- destruct Own as(owns&Rt&Seg);exists owns;split;[exact Rt|].
intros b len I;exact(Seg child rec _ C parent prev(or_intror(or_introl eq_refl))b len(or_introl I)).
- intros a A;refine(YjtL x parent prev Before Fr LowPrev Gap Log _ a A).
intros base cap Hb Hc.
destruct St as(_&_&_&b0&sp&c0&fp0&top&Pb&_&Pc&_&_&_&Top&_).
rewrite(Bank 8 ltac:(cbn;tauto)),Hb in Pb;rewrite(Bank 232 ltac:(cbn;tauto)),Hc in Pc.
injection Pb as<-;injection Pc as<-;exact Top.
- intros count Nm Pos b len I.
exact(proj2(Sites child rec parent prev rest C Fr ltac:(lia)St Obs Before count Nm Pos)parent prev(or_introl eq_refl)b len I).
- intros b len I;exact(Floor child rec _ C parent prev(or_intror(or_introl eq_refl))b len(or_introl I)). }
pose proof(YlNA x y child rec parent prev rest root _ bs tx msg fence first N LowPrev Packets Log St Obs Bank Park Kept(fun p r I=>Os child rec _ C p r(or_intror I))PkC)as Oy.
assert(Ct:YaI y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl&T0);injection T0 as<- <- <-.
exact(Yqp x y parent prev _ _ More(proj1(YqF _ _ _ _ _ Sub))Obs). }
intros e r tl Cy;rewrite<-(YJC y _ _ _ _ _ _ Ct Cy);exact(N.le_trans _ _ _ Oy(Few0 child rec _ C)).
Qed.
End QdeO.
Module QdeP.
Import Q8b QcXu QBi QA8 Qqx Qm9.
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
Import Qat QT Qkh Qbr QaR QaI QJ QcYl QcX7 Qqv QiH QhE Qrc QcTv QqO Qfp QN Qab QlO Qr5 Ql6 Qpr Qgw QrH QcY9 QcYm Q75 QcPq Qa5 QcRz QcS0 QcSB QcUi QcUh QjP Qpg Q6n QqM Qj1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import QiH QN Qht QrV Qat Qbr Qab QcSN QaR Qa5 QcU Qqv Qau.
Import QT SiteTracker.
Import QcQ1 QcQ3 Qji Qqe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy QdU Qa5 Qbr QaR QaI QbF QJ Qab QjP QhE Qpg QcKE QqM Qj1 QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi Qkh FrameIterationWork Qa5 Qbr QaR QaI QbF QJ Qab QhE QcKa QN Qa3.
Import BBCopy.
Import BBPc.
Import QjP Qat QcRg Q8r QcR2 QcR1 QcRt QbWc QcRv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qgi FrameIterationWork Qa5 Qbr QaR QaI QbF QJ Qab QhE Q6n QcRw QN.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import QbmO FrameIterationWork Qa5 Qc4 Qbr QaR QaI QJ QcX4 Qfp QN Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qgi QbF QAk QcKa QN Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbxb Qbvr Qbzk Qgi FrameIterationWork Qa5 Qao Qbr QaR QaI QbF QJ QcQ4 QN.
Import SiteTracker QiV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi Qcw FrameIterationWork Qa5 Qao QaP QaX Qbr QaR QaI QJ Qab QcQe QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi Qkh FrameIterationWork Qa5 Qbr QaR QaI QbF QJ Qab QhE QcKa QN Qa3.
Import BBCopy.
Import BBPc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi QbF Qab QcKa Q6n QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QbWc Qgi Qao QqA QbF QAk Qab QcKa Q6n QN Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qgi QbF QJ Qab QcKa Q6n QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QblJ QbF Qab QcKa Q6n QN Qau.
Import QT SiteTracker.
Import QcQ1 QcQ3 Qji Qqe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy QdU Qa5 Qbr QaR QaI QbF QJ Qab QjP QhE QcKE QqM Qj1 QN.
Import QcQ4 QcRw QcRt QcRv QcQ1 Qpr QcKa Qgw Qqv Qrc Q6n Qpg QcRz QdA8 QdA9 QuC QcTw QcTH.
Import FrameIterationWork Qer Qd1r QdA3 QdAO QdAR QdAW.
Open Scope N_scope.
Import QdAX QdeI QdeJ QdeL QdeM QdeO.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  End QdeP.
Module QdeQ.
Import Q8b QcXu QBi QA8 Qqx Qm9.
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
Import Qat QT Qkh Qbr QaR QaI QJ QcYl QcX7 Qqv QiH QhE Qrc QcTv QqO Qfp QN Qcu Qab QlO Qr5 Ql6 Qpr Qgw QrH QcY9 QcYm Q75 QcPq Qa5 QcRz QcS0 QcSB QcUi QcUh QjP Qpg Q6n QqM Qj1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import QiH QN Q17 Qht QrV Qat Qbr Qab QcSN QaR Qa5 QcU Qqv Qau.
Import QT SiteTracker.
Import QcQ1 QcQ3 Qji Qqe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy QdU Qa5 Qbr QaR QaI QbF QJ Qab QjP QhE Qpg QcKE QqM Qj1 QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi Qkh FrameIterationWork Qa5 Qbr QaR QaI QbF Qb9 QJ Qab QhE QcKa QN Qa3.
Import BBCopy.
Import BBPc.
Import QjP Qat Qcu QcRg Q8r QcR2 QcR1 QcRt QbWc QcRv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qgi FrameIterationWork Qa5 Qbr QaR QaI QbF Qb9 QJ Qab QhE Q6n QcRw QN.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import QbmO FrameIterationWork Qa5 Qc4 Qbr QaR QaI QJ QcX4 Qfp QN Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qgi QbF QAk QcKa QN Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbxb Qbvr Qbzk Qgi FrameIterationWork Qa5 Qao Qbr QaR QaI QbF QJ QcQ4 QN.
Import SiteTracker QiV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi Qcw FrameIterationWork Qa5 Qao QaP QaX Qbr QaR QaI QJ Qab QcQe QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi Qkh FrameIterationWork Qa5 Qbr QaR QaI QbF Qb9 QJ Qab QhE QcKa QN Qa3.
Import BBCopy.
Import BBPc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi QbF Qab QcKa Q6n QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QbWc Qgi Qao QqA QbF QAk Qab QcKa Q6n QN Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qgi QbF QJ Qab QcKa Q6n QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QblJ QbF Qab QcKa Q6n QN Qau.
Import QT SiteTracker.
Import QcQ1 QcQ3 Qji Qqe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy QdU Qa5 Qbr QaR QaI QbF QJ Qab QjP QhE QcKE QqM Qj1 QN.
Import QcQ4 QcRw QcRt QcRv QcQ1 Qpr QcKa Qgw Qqv Qrc Q6n Qpg QcRz QdA8 QdA9 Ql6 Qpp QcbB QcbC Qjg QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qat FrameIterationWork Qa5 QaR QaI Qb9 QJ QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qh0 Qbr QT QoM Qpn QpN QsI QjP QuC QcTw QcTH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrq Qcd7 Qwg Qjg.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QceZ QcgA QrX QrO QrM QrN Q17 QdA8 QdA9 QdAA.
Import HostMemory.
Import ListNotations.
Import QdeI QdeP.
Import HostMemory.
Local Opaque evaluate Yi guestAst.
Section Head.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw x) /\Ycp x.
  End Head.
End QdeQ.
Module QdeR.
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
Import SourceSemantics Parameters.
Import Qat FrameIterationWork Qa5 QaR QaI QJ Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QcF QN Qa3.
Import Qrc QcU Qgw Qpe Qh0 Qbr QT QsI Qjg.
Import ffi.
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
Import Qao.
Import SiteTracker.
Import QbF QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qat.
Import FrameIterationWork.
Import Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0.
Import QT Qjd Qjt QoS Qng Qo6 QbO QaI QnL QjS Qob QJ Qab Qoj QN.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq.
Import panSem.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qwq.
Local Opaque evaluate Yi guestAst.
  End QdeR.
Module QdeS.
Import QcTF Qi6 QcTI QcTK QcTH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qoj Qaa QaG SiteTracker QbO QY QwG.
Import Qxp QUQ QPW Qag Qcl QhK QT Qao Qai Qob Qaf QJ Qab Qcf QN QG Qb4 Qjd Qjt Qfg QQ Qah Qac Qng QjS.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT Qah QQ QbO Qac Qai Qaf QJ QY QN QG Qao QaG QjS QcK.
Import Parameters.
Import extra.
Import Qfg Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qai Qcf Qb4 Qab QbO.
Import Qjd SiteTracker.
Import Qjt Qaa QjS QaG QQ Qdu QG QJ Qaf QN QT QY QUQ Qao Qag Qcl Q9b QnL QbQi QPW.
Import list.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qcl Qag Qao QG QJ Qaf QN QT QY Qj6 QaP Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qaa Qob Qoj Qo6 QoS QjS Qjt.
Import QdAB QdAD QcTN Qwk QbK QaI Qa3 Qlp.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qux.
Local Opaque evaluate Yi guestAst.
Import QdAE QdeI.
Local Opaque evaluate Yi guestAst.
  Theorem YlNC input ctxt s0 k lower head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YhY start lower ->Yib start(lower+1) ->reached QG.entry_call start driver head ->lower+1<=clock head ->Yn2 head ->tally head 0.
Proof.
intros D start U P Setters Rows Sites At Time Root ev rec tail(Ev&Cur&Spill).
destruct Root as(p0&r0&E0&R0&Tag);change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Ev in E0;injection E0 as<-;rewrite Cur in R0;injection R0 as<-.
pose proof(Ymq head ev rec _ Spill _(spill_root head ev rec Tag))as Eq0;injection Eq0 as ->.
change(YE head ev)in Ev.
pose proof(proj1(YmU start lower(lower+1)ltac:(lia)Rows))as Auth.
pose proof(YiPf input ctxt s0 k lower D U P(proj2 Rows))as Auth136.
pose proof(YiPe input ctxt s0 k lower D U P(proj2 Rows))as Fields.
pose proof(YiPb input ctxt s0 k lower D U P Setters(YiPd input ctxt s0 k lower _(fun ev a H=>or_introl H)D Fields))as OpF.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ _ _ _ D)]).
destruct(YcMG _ _ C At)as(x&y&Cl&Cy&Xt&Call&End).
assert(Cx:=YJ _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold YE in Ev;rewrite Eq in Ev,Cur.
rewrite(Yap _ _(proj1 active_writer_table)(Qcf.start_call,x)Cx eq_refl _ _ Call)in Ev.
rewrite(Yap _ _(proj2 active_writer_table)(Qcf.start_call,x)Cx eq_refl _ _ Call)in Cur.
destruct(YiPj input ctxt s0 k x lower D U P Setters Auth136(proj2 Rows)OpF ltac:(lia)Xt)as(ev' &rec' &l&Evx&Curx&Fr&Rlow&Gap&Px&Where&Pl&L88).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Evx in Ev;injection Ev as ->.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Curx in Cur;injection Cur as ->.
pose proof(YeQ input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Scr:forall a,Yep x ev a ->scratchStart<=w2n a)by(intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(Out:forall a,Yep x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a)by(intros a A;destruct(Where a A)as[E|[E|(_&Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
assert(Bound:forall a,Yep x ev a ->w2n rec<=w2n a)by(intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
pose proof(YI _ _ _ _ Call Mx)as My.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Keep:YjrT x y ev).
{ refine(Yjrm input ctxt s0 k x y ev rec D M Xt Call Empty Evx Curx Fr Gap Rlow Px Scr Out _).
intros entry en MG Act2 Here FrameX Frame r z Run Good Z a A.
refine(YiPl input ctxt s0 k(lower+1)x en r z ev rec D U P(Yiv _ _ Setters)Auth Sites _ Xt Evx Curx(reached_trans _ _ _ _ _ _ Act2 Here) (eq_trans Frame FrameX)Run Good _ a _);[lia|lia|].
destruct A as[Own|[-> | ->]];[exact(Bound a Own)|rewrite Off by lia;lia|rewrite Off by lia;lia]. }
destruct(Yjri input ctxt s0 k x lower D U P Setters Auth136(proj2 Rows)ltac:(lia)Xt)as(e&E&O).
rewrite Evx in E;injection E as<-.
destruct(YjrW x y ev Keep O)as(tab&keys&ord&_&T&_&Z&_).
change(YHR head ev+0<=0).
rewrite(YlMv y head ev(fun a _=>f_equal(fun m=>m a)(f_equal fst End:memory head=memory y))).
unfold YHR;rewrite T,Z;change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End QdeS.
Module QdeT.
Import QiV QZ Qgi Qcw QAm Qao QaG QaX Qbr QbF Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qe7 QfA Qwh Qzn Qxd QeI.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 Qer Qa5 QaP QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA Qh3 Qht Qet QEb.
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
Import QAv QCf Qg1 Qfg QcU QoW Qsd QzS QN QFG QF7 QH0 QaI.
Import QJ FrameIterationWork.
Import QIQ QaR Qy7 Qgr Qa3 QG8 QIE QKb Qdu QcL QJ1 QLh Qsk Qtw.
Import Qsk Qtw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qn9 QdUG QdUH QdUI QdUJ QdUM QdUR QdUS QdZi QdZm Qdb0.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao QaG Qa3 Qbs Qt4 Qlf QvH QHn Qab QZ QT QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQQ QN QaT.
Import words alignment.
Import QcQP QZ QT Qcw Qao QaG QJ QcQZ QN Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qbvc QdU QbO Qbb Qiq QN QT QJ QaN Qc4 QaX QgU QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT QZ.
Import panSem.
Import Qat QT QJ Qab QN QaT QnN Qao Qa7 Qau QbaB.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Q8M Qat QZ QT Q73 Qcw Qao QaG QJ Qab QcWs QcWu QcWq Q7d QcWt QcQr QcQv QN Qa3 Qbs QjZ Qcou Qcos.
Import QjP SiteTracker QbRE Qxk.
Import Qcos QaP Qao QRs QE7 QeN Qr6 QaG Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr QwA QcQb.
Import QdKs QuL QEb QN QT QJ QZ QbJ Qfg QuC SiteTracker FrameIterationWork.
Import QeI Qcow QtJ Qgr.
Import QJ1 Qtw QKb QIE QdeI QdeP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition key_budget:N:=YCx+196.
Definition YlND:N:=Eval vm_compute in key_budget/98.
Definition counted(s:state 64 HostMemory.HostMemory):=exists N n l b,tally s N/\YeY s n/\frames s l/\(b=98 \/b=0/\cold s) /\98*N+n+98*N.of_nat l+b<=key_budget.
Lemma YlNE(s t:state 64 HostMemory.HostMemory)fr:memory t=memory s ->Y3z t fr=Y3z s fr.
Proof. intro Me;induction fr as[|(p,r)fr IH];[reflexivity|change(YHR t p+Y3z t fr=YHR s p+Y3z s fr);rewrite IH;unfold YHR,Yj;rewrite Me;reflexivity]. Qed.
Lemma YlNF(s t:state 64 HostMemory.HostMemory)N:memory t=memory s ->globals t=globals s ->tally s N ->tally t N.
Proof.
intros Me G T ev rec tail(E&R&C);rewrite(YlNE s t _ Me);apply T.
split;[unfold YE in*;rewrite<-G;exact E|split;[rewrite<-G;exact R|exact(Qh3.YhJ t s ev rec _(eq_sym Me)C)]].
Qed.
  End QdeT.
Module QdeU.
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
Import QaR Qe3 QU QbY QT QN QaO QdW Qfc Qo8 QJs QHK Qii QJi QcZ QQ Qf5 Qc6 QcL Qwz QJ.
Import alist.
Import QiX.
Import words.
Import QT QN QU QmX QQ QaDs QdB QaO Qeg.
Import Parameters.
Import Qnr Qau Qc6 QcL QbY QJ QcZ Qde7.
Import alignment.
Import Qau Qa7 QQ QJ QU QT QN QEc Qnr Qao Qeg Qab QD2 Qde7 QdeC QdeE Qkr QdeF.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import QdeG QdeT.
  Definition YlNG(r n:N):N:=16157*r+89*(n*r+r*r).
Lemma YlNH r n m p:YlMX n m p ->80+p+YlNG r m<=YlNG(r+1)n.
Proof.
unfold YlNG,YlMX,YlMW;intros[(C& [->|[->|(-> & ->)]])|(C& ->)];rewrite ?N.mul_add_distr_l,?N.mul_add_distr_r,?N.mul_1_r,?N.mul_1_l;lia.
Qed.
Definition YlNI:N:=Eval vm_compute in 16157*YlND+89*(YlND*(YlND+1)).
Section Loop.
Context {F:Type} (start:state 64 F) (tab ks ns os:word 64) (c size stride rate:N).
Local Abbreviation root:=(Yh guestFn_htab_union_into).
Hypothesis Code:code start=Yi.
Hypothesis Dst:Ya start(strlit "dst")tab.
Hypothesis Origin:c<4194304.
Hypothesis Rate:96<=rate.
Local Abbreviation ready:=(fun(s:state 64 F)n=>QdeE.holds tab ks ns os c size stride s n).
Theorem YlNJ s count n:reached root start union_scan s ->mapped s ->has_heap s ->ready s n ->Ya s(strlit "cap")count ->Ya s(strlit "i")(n2w 0) ->YcR rate s union_scan(4+YlNG(YGz count)n).
Proof.
intros A M H Hs Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=YCU).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
set(Inv:=fun(st:state 64 F)v=>(reached root start union_scan st/\mapped st/\has_heap st) /\Ya st bound count/\exists i m,Ya st index_key i/\ready st m/\v=YlNG(Ye6 count-Ye6 i)m).
refine(alive_potential rate Inv scan_guard body eq_refl _ _ _ _ s _(N.le_refl _)_).
- intros st v flag u k((R&Ms&Hp) &Nval&i&m&Ival&Hm& ->)G NZ Live B Work.
change(eval st(Cmp Less(Var Local index_key) (Var Local bound))=Some(ValWord flag))in G.
pose proof G as Gd;cbn[eval]in G;rewrite Ival,Nval in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G.
destruct(Z.ltb_spec(Zs i) (Zs count));[|injection G as<-;contradiction].
assert(Lt:Ye6 i<Ye6 count)by(pose proof(signed_index_Z i);pose proof(signed_index_Z count);lia).
pose proof(YhZ index_key body 1 Stride(dec_clock st)i Ival)as Next;rewrite B in Next.
pose proof(YQT i 1(Ye6 count)Lt ltac:(rewrite N.add_0_r;unfold Ye6;apply N.mod_lt;discriminate))as Step.
pose proof(YlMo tab ks ns os c size stride ltac:(first[exact Origin|lia])_ _ Hm)as(Z&Lm).
destruct(YlMk start tab ks ns os c size stride rate Code Dst ltac:(first[exact Origin|lia])Rate(dec_clock st)u k m Z Hm(reached_child _ _ _ _ _ _ R(while_body_run scan_guard body st flag Gd NZ ltac:(lia)))Ms B Work)as(m' &p&Hu&Cost&Paid).
pose proof(YlMo tab ks ns os c size stride ltac:(first[exact Origin|lia])_ _ Hu)as(_&Lu).
change(room(dec_clock st))with(room st)in Paid.
pose proof(YlNH(Ye6 count-Ye6(i+n2w 1)%w)m m' p Cost)as Drop.
replace(Ye6 count-Ye6(i+n2w 1)%w+1)with(Ye6 count-Ye6 i)in Drop by lia.
exists(YlNG(Ye6 count-Ye6(i+n2w 1)%w)m');split.
+split;[split;[exact(reached_child _ _ _ _ _ _ R(while_next_run _ _ _ _ _ _ Gd NZ ltac:(lia)B(or_introl eq_refl)))|split;[exact(YI _ _ _ _ B Ms)|exact(proj2(YeC body(dec_clock st)u _ ltac:(vm_compute;reflexivity)Ms Hp B eq_refl))]]|].
split;[unfold Ya;rewrite(Ybf bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists(i+n2w 1)%w,m';auto.
+change(4+k+rate*room u+YlNG(Ye6 count-Ye6(i+n2w 1)%w)m'<=YlNG(Ye6 count-Ye6 i)m+rate*room st);lia.
- intros st v r u((_&Ms&_) &_)B Al;exact(row_alive_none(dec_clock st)u r Ms B Al).
- intros st v((_&_&Hp) &_);exact Hp.
- split;[auto|split;[exact Count|exists(n2w 0),n;auto]].
Qed.
End Loop.
Print YlNI.
End QdeU.
Module QdeV.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import QZ QT QU Qcl Qaa Qao QaG QQ QJ Qab QN Qbf QgP QBG Qih QaH Qcd QAJ QpX QbO Qac QdH Qaq Qaj QlN QfU Qak QbYT Qbi9 Qbi2 QbZ3 QbYL QbiF QbiB QbiD QbiI QdU QbiK Qat QbF QG QbZ1 QIh QaN QbYJ QbZ4 QbvX Qbva QbsG Qbvf Qbvd QbZi Qbl7 Qbn Qc2 QbZR QbZ0 QbYK QbZg QA3 QbZh QcLA QbiE QvH Qbm QGO QjZ QCy SiteTracker QDn QbiG QbZ7 Qd1t Qag.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QBG Qih QT QU QCy Qaa QqW QQ QdP QbF Qac Qkz QeN Qaq QJ Qab Qaj Qbl QjZ QN SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Import ListNotations.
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
Import Qbf QgP QBG QbIA Qih QZ QT Qcl QDr Qaa Qao QaH Qcd QaG Qhq Qbm QAJ QpX QQ QbO Qac QdH Qaq QJ Qab Qaj QlN QfU QN SiteTracker Qa3 QfS Qak.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import SiteTracker QbsF QbYT Qbf QDr Qhq QZ QaG Qam.
Import panSem.
  Lemma YlNK {F}(root:prog 64)(h x z:state 64 F)ev q r watch:code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->YN6 q=true ->lreach root h q x ->evaluate(q,x)=(r,z) ->YaZ r ->watch<>(ev+n2w 104)%w ->memory z watch=memory x watch.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ymo(fun _=>false)q=true).
{ destruct q;cbn[Yp5]in Check;try discriminate Check;cbn[Qaj.Ymo Qab.Ymo];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Ygj _ NoCalls q Read x z r(Yda _ _ _ _ C At)Run)as Eq.
unfold spendable,Ybk,Yj;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with Ywc _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBr _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbS _ _ _ _ _ _ A V Run))).
destruct In as[<-|[]];exact Away.
Qed.
Theorem YlNL {F}(root:prog 64)(h t:state 64 F)ev r lower:Qdu.Ye9 YN6 YCg root=true ->Qag.keeps_key(strlit "ev")Ynd root=true ->mapped h ->YE h ev ->YH ev -> (forall site f args x body ls rt v z,List.In f YN7 ->lreach root h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall i,i=64 \/i=192 ->Yj z ev i=Yj x ev i) ->evaluate(root,h)=(r,t) ->YaZ r ->lower<=clock t ->spendable t ev<=spendable h ev.
Proof.
intros Checked Act M Ev Fr Write Run Good Time.
assert(Active:forall q x,lreach root h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Act L))Ev). }
refine(YET root h(fun u=>spendable u ev<=spendable h ev)YN6 YCg M _ _ _ Checked r t(N.le_refl _)Run _).
- intros x y _ Eq _ _;unfold spendable,Ybk,Yj;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(proj1 M)as C.
specialize(Active q x L).
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj x ev i).
{ intros i I;apply(YlNK root h x z ev q o _ C Active Fr Check L Body Flow).
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->| ->];discriminate. }
rewrite(YOH x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YCg in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb2 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
unfold spendable,Ybk,Yj;rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+exact(frame_credit x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow).
+apply bool_decide_spec in Mask;subst f.
destruct En as(vs&_&Look&_);set(en:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(YnQ 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs body ls rt Look en z ex(proj1 Mx)Body). }
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj en ev i).
{ intros i I;unfold Yj;apply(proj2(Yxb en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));rewrite Yo by lia;lia. }
rewrite(YOH en z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
+apply YmZ in W.
pose proof((proj1(List.forallb_forall _ _))YgPK f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeS _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
pose proof(Write site f args x body ls rt v z W L Here En Body ltac:(lia))as Keep.
rewrite(YOH x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- exact Good.
Qed.
Lemma YlNM {F} f args v(x y:state 64 F):evaluate(panLang.Call(Some(None,None))f args,x)=(Some(panSem.Return v),y) ->False.
Proof.
intro Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|];[|discriminate Run].
destruct(clock x=?0);[discriminate Run|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(p,_))as[o u].
destruct o as[[| | | |w|tag ex|evt]|];try discriminate Run.
destruct(negb _)in Run;discriminate Run.
Qed.
Lemma YlNN {F} k sh f args p out(x t:state 64 F):evaluate(DecCall k sh f args p,x)=(Some(panSem.Return out),t) ->exists b ls rt val z u,QJ.entry_call x f args b ls rt/\evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ lchild(DecCall k sh f args p)x p(set_var k val(set_locals(locals x)z)) /\ evaluate(p,set_var k val(set_locals(locals x)z))=(Some(panSem.Return out),u) /\memory t=memory u/\clock t=clock u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock x=?0)eqn:C;[discriminate|];apply N.eqb_neq in C;rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(p,_))as[r u]eqn:U;intros[= -> <-].
assert(En:QJ.entry_call x f args b ls rt)by(exists vs;auto).
exists b,ls,rt,v,z,u;split;[exact En|split;[exact B|split;[|split;[exact U|split;reflexivity]]]].
eapply l_cont;[exact En|exact B|congruence|congruence].
Qed.
Lemma YlNO {F} k sh e p out(x t:state 64 F):evaluate(Dec k sh e p,x)=(Some(panSem.Return out),t) ->exists v u,eval x e=Some v/\lchild(Dec k sh e p)x p(set_var k v x) /\evaluate(p,set_var k v x)=(Some(panSem.Return out),u) /\memory t=memory u/\clock t=clock u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval x e)as[v|]eqn:Read;[|discriminate].
destruct(bool_decide _)eqn:Sh;[|discriminate];apply bool_decide_spec in Sh.
destruct(evaluate(p,_))as[r u]eqn:Run;intros[= -> <-].
exists v,u;split;[reflexivity|split;[exact(l_dec _ _ _ _ _ _ Read Sh)|split;[exact Run|split;reflexivity]]].
Qed.
Lemma YlNP {F}(m d:state 64 F)ev c:mapped m ->YE m ev ->YH ev ->Ya m(strlit "gas_cost")c ->evaluate(panLang.Call(Some(None,None))(strlit "charge_gas")[Var Local(strlit "gas_cost")],m)=(None,d) ->spendable d ev+w2n c<=spendable m ev.
Proof.
intros M A Fr G Pay.
pose proof(YgPu m d ev _ M A Pay)as Keep.
destruct(Ydi m d None _ _ Pay)as(p&ls&rt&v&z&En&Run&Eq&_).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QDr.charge_lookup)as ->.
destruct En as(vs&V&L&_);cbn[extra.OPT_MMAP eval]in V;unfold Ya in G;rewrite G in V;injection V as<-.
rewrite(proj1 M)in L;unfold lookup_code in L;rewrite QDr.charge_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YDF en ev 64 M Fr A ltac:(lia)eq_refl)as(before&Before).
destruct(YZe en z ev before c v A eq_refl Before Run)as(after&After&Sum).
assert(C64:Yj m ev 64=panSem.Word before).
{ pose proof(Ye1 en ev 64)as Fsr.
assert(Cell:exists w,Yj en ev 64=panSem.Word w)by(destruct(Yj en ev 64)as[w];eauto).
destruct Cell as(w&Cw).
pose proof(Fsr w A(Ycm en ev 64 M Fr ltac:(lia)eq_refl)Cw)as R.
change(eval en(Ybb(strlit "ev")64)=Some(ValWord w))in R;rewrite Before in R;injection R as ->;exact Cw. }
assert(D64:Yj d ev 64=panSem.Word after)by(unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory d=memory z);exact After).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(D192:Yj d ev 192=Yj m ev 192).
{ unfold Yj;apply Keep;intro E;apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia. }
unfold spendable,Ybk;rewrite C64,D64,D192;lia.
Qed.
Theorem YlNQ {F}(h t:state 64 F)ev v lower:mapped h ->YE h ev ->YH ev -> (forall site f args x body ls rt v z,List.In f YN7 ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall i,i=64 \/i=192 ->Yj z ev i=Yj x ev i) ->evaluate(opcode,h)=(Some(panSem.Return v),t) ->lower<=clock t ->spendable t ev+5000<=spendable h ev.
Proof.
intros M Ev Fr Write Run Time.
assert(Active:forall q x,lreach opcode h q x ->YE x ev).
{ intros q x L;exact(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Ywi L))Ev). }
assert(Mapped:forall q x,lreach opcode h q x ->mapped x)by(intros q x L;exact(path_mapped _ _ _ _ M(Yaa _ _ _ _ L))).
assert(Same:forall x y:state 64 F,memory y=memory x ->spendable y ev=spendable x ev)by(intros x y E;unfold spendable,Ybk,Yj;now rewrite E).
pose proof(lr0 opcode h)as L0.
destruct(QDn.seq_split _ _ _ _ _ Run)as[(s&Stat&Pop)|(_&Bad)];[|destruct(YlNM _ _ _ _ _ Bad)].
pose proof(lrs _ _ _ _ _ _ L0(l_seqr _ _ _ _ Stat))as L1.
assert(P1:spendable s ev<=spendable h ev).
{ refine(YlNL _ h s ev None 0 _ _ M Ev Fr _ Stat Logic.I(N.le_0_l _));[vm_compute;reflexivity|vm_compute;reflexivity|].
intros site f args x body ls rt v0 z I L Here;exfalso.
refine(YkS _ _ _ _ _ _ _ L Here);cbn in I;repeat destruct I as[<-|I];try contradiction;vm_compute;reflexivity. }
destruct(YlNN _ _ _ _ _ _ _ _ Pop)as(b2&ls2&rt2&v2&z2&t2&En2&Go2&Ch2&Run2&Me2&Ck2).
pose proof(lrs _ _ _ _ _ _ L1 Ch2)as L2.
pose proof(frame_credit s z2 ev(strlit "stack_pop")_ _ _ _ _(Mapped _ _ L1)Fr(Active _ _ L1)ltac:(vm_compute;reflexivity)En2 Go2 Logic.I)as P2.
lazymatch type of L2 with lreach _ _ _ ?u=>set(u2:=u)in*end.
change(spendable z2 ev)with(spendable u2 ev)in P2.
destruct(YlNN _ _ _ _ _ _ _ _ Run2)as(b3&ls3&rt3&v3&z3&t3&En3&Go3&Ch3&Run3&Me3&Ck3).
pose proof(lrs _ _ _ _ _ _ L2 Ch3)as L3.
assert(P3:spendable z3 ev=spendable u2 ev).
{ destruct En3 as(vs&_&Look&_);set(en:=set_locals ls3(dec_clock u2))in*.
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1(Mapped _ _ L2))D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall i,i=64 \/i=192 ->Yj z3 ev i=Yj en ev i).
{ intros i I;unfold Yj;apply(proj2(Yxb en z3 ev v3(proj1(Mapped _ _ L2))(Active _ _ L2)ltac:(lia)Go3));rewrite Yo by lia;lia. }
exact(YOH en z3 ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto))). }
lazymatch type of L3 with lreach _ _ _ ?u=>set(u3:=u)in*end.
change(spendable z3 ev)with(spendable u3 ev)in P3.
destruct(YlNN _ _ _ _ _ _ _ _ Run3)as(b4&ls4&rt4&v4&z4&t4&En4&Go4&Ch4&Run4&Me4&Ck4).
pose proof(lrs _ _ _ _ _ _ L3 Ch4)as L4.
assert(P4:spendable z4 ev=spendable u3 ev).
{ destruct En4 as(vs&_&Lk&_);rewrite(proj1(Mapped _ _ L3))in Lk.
pose proof(Yb2 8(strlit "is_warm_address")ltac:(vm_compute;reflexivity)vs _ _ _ Lk(set_locals ls4(dec_clock u3))z4 _(proj1(Mapped _ _ L3))Go4)as Eq.
exact(Same(set_locals ls4(dec_clock u3))z4(f_equal fst Eq)). }
lazymatch type of L4 with lreach _ _ _ ?u=>set(u4:=u)in*end.
change(spendable z4 ev)with(spendable u4 ev)in P4.
destruct(YlNO _ _ _ _ _ _ _ Run4)as(v5&t5&Rd5&Ch5&Run5&Me5&Ck5).
cbn[eval]in Rd5;injection Rd5 as<-.
pose proof(lrs _ _ _ _ _ _ L4 Ch5)as L5.
lazymatch type of L5 with lreach _ _ _ ?u=>set(u5:=u)in*end.
assert(G5:Ya u5(strlit "gas_cost")(n2w 5000)).
{ unfold u5,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(QDn.seq_split _ _ _ _ _ Run5)as[(m&Adj&Pay)|(_&Bad)].
2:{ exfalso;rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad.
destruct(eval _ _)as[[[w]| |]|]in Bad;try discriminate Bad.
destruct(negb _)in Bad;rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;[|discriminate Bad].
destruct(eval _ _)in Bad;[|discriminate Bad];destruct(is_valid_value _ _ _ _)in Bad;discriminate Bad. }
pose proof(lrs _ _ _ _ _ _ L5(l_seqr _ _ _ _ Adj))as L6.
assert(Cost:memory m=memory u5/\exists c,Ya m(strlit "gas_cost")c/\5000<=w2n c).
{ rewrite evaluate_eqn in Adj;cbn[evaluate_body]in Adj.
destruct(eval _ _)as[[[w]| |]|]in Adj;try discriminate Adj.
destruct(negb _)in Adj;rewrite evaluate_eqn in Adj;cbn[evaluate_body]in Adj.
- destruct(eval _ _)as[w1|]eqn:Sum in Adj;[|discriminate Adj].
cbn[eval extra.OPT_MMAP]in Sum;unfold Ya in G5;rewrite G5 in Sum;cbn in Sum;injection Sum as<-.
destruct(is_valid_value _ _ _ _)in Adj;[|discriminate Adj];injection Adj as<-;split;[reflexivity|].
eexists;split;[unfold Ya;cbn[set_var set_locals locals set_kvar];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]|vm_compute;discriminate].
- injection Adj as<-;split;[reflexivity|exists(n2w 5000);split;[exact G5|vm_compute;discriminate]]. }
destruct Cost as(Mm&c&Gm&Big).
destruct(QDn.seq_split _ _ _ _ _ Pay)as[(d&Debit&Rest)|(_&Bad)];[|destruct(YlNM _ _ _ _ _ Bad)].
pose proof(lrs _ _ _ _ _ _ L6(l_seqr _ _ _ _ Debit))as L7.
pose proof(YlNP m d ev c(Mapped _ _ L6)(Active _ _ L6)Fr Gm Debit)as P7.
pose proof(Same u5 m Mm)as P6;change(spendable u5 ev)with(spendable u4 ev)in P6.
assert(P8:spendable t5 ev<=spendable d ev).
{ refine(YlNL _ d t5 ev _ lower _ _(Mapped _ _ L7)(Active _ _ L7)Fr _ Rest Logic.I ltac:(lia));[vm_compute;reflexivity|vm_compute;reflexivity|].
intros site f args x body ls rt v0 z I L;exact(Write site f args x body ls rt v0 z I(Qd26.lreach_compose _ _ _ _ _ _ L7 L)). }
assert(E:spendable t ev=spendable t5 ev)by(apply Same;congruence).
lia.
Qed.
End QdeV.
Module QdeW.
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
Import Qjr QbZ7 QbsG QBG QbsF QbZi QbZ3 QbYL QbiB QbiD QdU QJN QbiG QZ QT Qgi Qan QaF QfI QaG QcLA QQ Qa9 QbF Qac Qai Qaq QJ Qab QY QN Qdm SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
  Theorem YlNR input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ykp s bs tx msg fence first ev ->forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f YN7 ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
refine(Yh6H input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcC s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YKY input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGV s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgSt input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yi2s input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y12 input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgRu s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
Qed.
End QdeW.
Module QdeX.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import QZ QT QU QSw QfX Qd3 Qcl QaF Qaa QbL Qao QaG QaU QQ Qbd QaA QJ Qab QgM QN QJV QbFZ Qap Qf0 QBG QbZf QpX QbO Qac QaW Qjr QbYT Qbi9 Qbi2 QbZ3 QbYL QbiF QbiB QbiD QbiI QdU QJN QbiK Qat Qan Qa9 QbF Qai Qdm QG QbZ1 QIh QaN QbYJ QbZ4 QbvX Qbva QbsG Qbvf Qbvd QbZi Qbl7 QbZR QbZ0 QbYK QbZg QbWm QA3 QbZh QcLA QbiE QvH QjZ QCy SiteTracker QbiG QbZ7 Qbi5 Qd1t Qag.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import QD2.
Import panSem.
Import QdAQ QdeV QdeW Qa3 QfS QaW.
Import panSem.
  Section Destruct.
Context(input:Basic.InputBlob)(ctxt:list(decname*struct_info))(initial:S)(k:N)(s:S)(root:word 64)(stack:list(word 64))(ev rec:word 64) (tail:list(word 64*word 64))(l bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first:word 64)(a b:Qau.table_instance) (lower:N)(tab:word 64).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial.
Local Abbreviation boot:=(set_clock k initial).
Hypothesis U:YC QG.entry_call boot lower.
Hypothesis P:YB QG.entry_call boot lower.
Hypothesis Sys:reached QG.entry_call boot Yz s.
Hypothesis Map:mapped s.
Hypothesis Fetch:eval s Yar=Some(ValWord(n2w 255)).
Hypothesis Bo:Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s.
Hypothesis Loc:YcD bs tx msg fence first s ev.
Hypothesis Floor:w2n YG<=w2n bs.
Hypothesis Order:Yal bs tx.
Hypothesis Time:lower<=clock(snd(evaluate(Yz,s))).
Hypothesis Io:Ybw s bs pl rows n bo arr tx log builder msg fence first.
Hypothesis Journal:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Hypothesis Log:Ykp s bs tx msg fence first ev.
Hypothesis Pub:Yj s ev 136=panSem.Word tab.
Local Abbreviation Cells:=(Yjso s ev rec bs tx msg fence first).
Local Abbreviation Keeps:=(fun u v:S=>forall p,Cells p ->memory v p=memory u p).
Local Abbreviation Path:=(reached_root Yz s).
Local Abbreviation One0:=(Yjsp initial k s ev rec bs tx msg fence first tab).
Theorem YlNS out:evaluate(Yz,s)=(None,out) ->Keeps s out \/(One0 out/\spendable out ev+5000<=spendable s ev).
Proof.
intros Call.
destruct(YaM _ _ _(proj1 Bo))as((Fe&Gap&_) &_).
pose proof(proj1(proj1(proj1(proj1(proj2 Bo)))))as Live.
set(op:=255)in Fetch.
assert(Kind:List.In op YfYp)by(right;now left).
set(Q:=fun(r:option(panSem.result 64))(y:S)=>(Keeps s y \/((One0 y/\spendable y ev+5000<=spendable s ev) /\exists v,r=Some(panSem.Return v))) /\YE y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=YaY s(n2w op)).
pose proof(Yix Yz s s out _(proj1 Map)Path Fetch Call)as Dispatch.
assert(Pcl:forall r r1 x y,Yl y=Yl x ->(forall v,r=Some(panSem.Return v) ->exists v1,r1=Some(panSem.Return v1)) ->Q r x ->Q r1 y).
{ intros r r1 x y SF Rr(W&St).
split.
{ destruct W as[K|(One&v& ->)];[left;intros p C;rewrite(f_equal(@memory 64 _)SF:memory y=memory x);exact(K p C)|right].
split;[|exact(Rr v eq_refl)].
destruct One as((y0&z0&key&value&ret&A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11) &Py).
split;[|unfold spendable,Ybk,Yj in*;rewrite(f_equal(@memory 64 _)SF:memory y=memory x);exact Py].
exists y0,z0,key,value,ret.
refine(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9(conj A10 _)))))))))).
intros q Nq;rewrite(f_equal(@memory 64 _)SF:memory y=memory x);exact(A11 q Nq). }
unfold YE,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached Yz s(Yh(Yvm op))h ->Yl h=Yl s ->evaluate(Yh(Yvm op),h)=(r,y) ->Yah r ->Q r y).
{ intros h y r Visit Eq Eval Good.
split.
{ destruct(ProofBatch0150.QdAQ.Body_outcome input ctxt initial k s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower tab D U P Sys Map Fetch Bo Loc Floor Order Time Io Journal Log Pub h y r Visit Eq Eval Good)as[K|(One&v& ->)];[left;exact K|right].
split;[split;[exact One|]|exists v;reflexivity].
pose proof(path_mapped _ _ _ _ Map Visit)as Mh.
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj2(proj2 Bo)))))).
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Visit))as End;rewrite Eval in End.
change(spendable y ev+5000<=spendable(Yl s)ev);rewrite<-Eq.
refine(YlNQ h y ev v lower Mh Eh Fe _ Eval End).
intros site f args x body ls rt v0 z I At Here En Cal2 L i J.
refine(YlNR input ctxt initial k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Path Fetch Bo Loc Order Floor Time Io Journal Log h site f args x body ls rt v0 z Visit Eq I At Here En Cal2 L _ _).
destruct Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 Map)).
unfold YE in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Yvm op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yap _ _ Table(Yh(Yvm op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q r z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG Yz s en z op _ _ ret(YVZ op Kind) (YVY op Kind)(proj1 Map)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl _ _ y z Fin(fun v E=>ex_intro _ _ eq_refl)(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF Yz s en z op _ _ exn(YVZ op Kind) (YVY op Kind)(proj1 Map)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
refine(Pcl _ _ y z Fin _(Post h y _ Visit Eq Eval eq_refl));intros v E;discriminate E. }
destruct(YaD YF Yz s)as(kw&W).
destruct(YgS s out _ kw(proj1 Map)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(proj1(Pcl _(Some(panSem.Return rv))z(set_locals(locals s)z)eq_refl(fun v E=>ex_intro _ _ eq_refl) (Act z _ Run Logic.I)))as[K|(One&_)];[now left|now right].
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run Map)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoS entry u ev rec err v[strlit "ev"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(_&Words).
destruct Qz as[Kz|(_&v0&Bad)];[|discriminate Bad].
left;intros p C;refine(eq_trans _(Kz p C)).
rewrite(f_equal(@memory 64 _)End:memory out=memory u);assert(Pl:Ye3 ev rec p/\YL3 ev p/\w2n p+8<=w2n ev+240)by(eapply ProofBatch0150.QdAQ.Place;eassumption).
exact(Words p(proj1 Pl)).
Qed.
End Destruct.
End QdeX.
Module QdeY.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import lemmas.
Import extra.
Import alignment.
Import list.
Import words alignment.
Import panSem.
Import pan_commonProps.
Import alist.
Import Ast.
Import SourceSemantics Parameters.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qxx Qtk.
Import BBPc QiH QcUa Qgw QcUe QqO.
Import QcVU Qov Qrp Qqe QqM QcVW Qqv QcR2 QfL QcSB QcVp QcW1 QcW8.
Import Qkf Qlt Qat Qd5 Qccw QcS5 QwJ Qpg Ql6 Qd1w Qd1x Qd20 QlL QlS QeK Q6n QhE Qcu QcLJ QcPG QcPI QcPO.
Import QcPR QcPQ QcPN QcPM QlX QsC QTt Qb3 Qac QaQ Qaj.
Import Qeb Qg8 BBCopy QbZ QaF Qcn FrameIterationWork Qa5 QbU QbR QaG Qah Qbr QaR QaI QbF Qai QaA QJ Qab Qna QjP QcKJ Qd7 Qk0 QcPs QcPo QcPq Qjp Qj1 QcPp QcPu QY QG Qap.
Import Qht QcPU Qdw QdU QcKC QcQ0 QoW QcNk QcNb Qhr Qji QcPr QcPw Qe5 Qan Qay QjO QqA Qa3 QiA Qhv Qgi Qvv QyQ QaZ Qb9 QgG.
Import QN QT Qam QZ Qa6 QlW QQ Qad Qbb QqB Qaa QPp QaP Qcqx Qd0x QcKa Qar Qd21 Qd22 Qao Qcr5.
Import Qa7 QaT Qd24.
Import Qeb BBCopy Qrp QlS.
Import QcRv QaI Qd1y Qd2A Qd2B QcUe Ql6 QcUa.
Import Qd2E QUt QcTv QfJ Qe5 BBPc Qcn QjO.
Import QGI Qd20 Qhr QdU QxE QtP Qau.
Import QsC QaF FrameIterationWork QbU Qji Q0J QmM QqM QlX.
Import QbDe QeN Qam Q4Y.
Import QiQ.
Import QbWi Qbes Qb3 Qai Qbs.
Import Qbex QbnC.
Import QZ QfI QUQ QbBs.
Import SiteTracker.
Import QPp Qc2F QeK Qd29 Qbez Qan QDI QxH Qbeu QFp Qbew QT QcK Qjd Qjt Qah QQ Qac QjS QJ Qaj Qud QY Qdm QG Qat QvH QaQ Qar Qad Qpv QlU Qgw QwJ Qlt QbWc Qgi Qhv Qd5 Qaa Qao QbR QaG QbF Qwk QAk Qab QcKa Q6n QlL QN Qa3 QiA Qd2D Qd2C Qd28 Qd0x QdAG QdAH QcVV QcRt QcR1 Qkf QfL QqA Qov.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qcfr Qd28 Qd2C QdAI QdAJ Qrc QcVW Qqv Qkf QfL QcR1 QcR2 QdAP QdAQ QlL QH4 QGI QdU QdA2 Qd2H Qjr.
Import Qd2G Qd28 Qd1e Qd1r Qd9z QdAM QdA3 QdAN Qhy QdA1.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Open Scope N_scope.
Import ListNotations.
Import QdAR QdeI QdeK.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qaa QZ QaG Qer QaI QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qad QY.
Import Qam QZ Qaa Qac QaF QaA Qap Qaj Qcn QbU Qa6 QDw Qhv QtQ QbZ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qai Qbr QG QaR Qah Qa5.
Import SourceSemantics.
Import Qj5 Qa5 QbR Qer QfS Qjb Qot QiA QdeX Qa3.
Import panSem.
  Definition YlNT(x y:S):Prop:=(forall N,tally x N ->tally y N) \/ ((forall N,tally x N ->tally y(N+1)) /\forall n m,YeY x n ->YeY y m ->m+4999<=n).
Theorem paid_potential {F}(s t:state 64 F)ev rec tail origin stack n m:nested_frames origin stack((ev,rec)::tail) ->YaI s ev rec tail ->YE t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yd9 s t ev rec ->spendable t ev+5000<=spendable s ev ->YeY s n ->YeY t m ->m+4999<=n.
Proof.
intros Nest(Es&Rs&Spill)Et Rt Obs Drop Input Out.
destruct(YaM _ _ _ Nest)as((_&Gap&_) &_).
assert(High:YWv tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaM _ _ _ Old)as(G&_);exact(YbTz parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:YgY t tail=YgY s tail).
{ apply(Y6z s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yo in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Yqp s t ev rec _ _ Spill(proj1(YqF _ _ _ _ _ Nest))Obs)as End.
assert(N:n=YgY s((ev,rec)::tail)).
{ apply(YEp s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(P:YeY t(YgY t((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
rewrite(YEp t _ _ Out P),N.
change(spendable t ev+1+Ygn t ev rec+YgY t tail+4999<=spendable s ev+1+Ygn s ev rec+YgY s tail).
assert(Bit:Ygn t ev rec<=1)by(unfold Ygn;destruct(_&&_)%bool;lia).
lia.
Qed.
Theorem YlNU(s t:S)root stack ev rec tail l tab Cell:nested_frames root stack((ev,rec)::tail) ->YaI s ev rec tail ->xinv ev rec tail l s ->YaB t ev rec ->Yd9 s t ev rec ->Yj s ev 136=panSem.Word tab -> (forall c,YRF s ev c ->Cell c) -> (forall p r b len c,List.In(p,r)tail ->YeP s p b len ->YA b len c ->YRF s p c ->Cell c) -> (forall c,YSc s tab c ->Cell c) -> (forall c,Cell c ->memory t c=memory s c) ->forall N,tally s N ->tally t N.
Proof.
intros Nest Cs Xs Ex Obs T Rows Older Live Keep N O.
refine(YlMz s t root stack ev rec tail N Nest Cs Ex Obs _ O).
intros p r c[I|I]A;[injection I as<- <-;exact(Keep c(Rows c A))|].
destruct(Yjqc s root stack ev rec tail l p r c Nest Xs I A)as[B|(b&len&Seg&In)];[|exact(Keep c(Older p r b len c I Seg In A))].
apply Obs;split;[now right|];destruct(YaM _ _ _ Nest)as((_&Gap&_) &_).
intros ->;rewrite Yo in B by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem YlNV input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall x,Live x ->YZ x bs tx msg fence first owns) ->Ym4 start lower ->Yrk start lower ->YkM head lower Live ->forall x y j,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->lower+1<=clock x ->source_work YF YR(dec_clock x)=Some j ->live_history Live head x ->Live x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in ~YbE(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->y=Ykr(dec_clock x)u pc -> ~Ye5 a op ->w2n op=255 ->Yfk a u bs tx msg fence first ->Yaw a ->YlNT x y.
Proof.
intros D start At U P Bound Geo Front Query Tables Aw Light Meter x y j Past On Run Next Cut Tx W Hist Lx Head Store pc u op a NC Pc Here Fetch Call EndClock No Byte Move CLinks.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At Here)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(End:Yl y=Yl u)by(rewrite EndClock;reflexivity).
assert(TimeU:lower<=clock u)by(rewrite EndClock in Cut;exact Cut).
pose proof Head as((Bank&_) & (Full&Floor&Owned&Orders) &_).
pose proof Bank as(ev&rec&tail&root&stack&L0&Nest&Spill&_).
pose proof(proj1 L0)as(E&Cur&_).
assert(Cx:YaI x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cx)as((l&X) &_).
assert(Entry:Yl a=Yl x)by reflexivity.
pose proof(Ygw x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
assert(Ca:YaI a ev rec tail)by exact(Yjf3 a x ev rec tail Entry Cx).
pose proof(YBY x a bs tx msg fence first Entry Owned)as Oa.
assert(NoLaunch:List.In(w2n op)YoZ ->Ye5 a op)by(rewrite Byte;intros Bad;cbn in Bad;intuition discriminate).
destruct(Yjfe input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns Live D At U P Bound Geo Front Query Tables Aw Light Meter x y j Past On Run Next Cut Tx W Hist Lx Head Store pc u op ev rec tail NC Pc Here Fetch Call EndClock Cx NoLaunch)as(Obs&_).
destruct(Yjqk input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns Live D At U P Bound Geo Front Query Tables Aw Light Meter x y j Past On Run Next Cut Tx W Hist Lx Head Store pc u op ev rec tail NC Pc Here Fetch Call EndClock Cx NoLaunch Move CLinks)as(Ex&_).
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
  pose proof(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime&_&Before&After&Warm&Core&Links&Names).
pose proof(proj1 Names)as Jname.
pose proof(YjQ input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as(Sponge&Order&Handles).
pose proof(Yo5 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a(dec_clock x)eq_refl Warm)as Ax.
destruct(YXS x pc ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Ax(proj1 Xa))as(_&Child&W1&W2).
pose proof(Ya3 x a bs tx msg fence first eq_refl owns(Tables x Lx))as Rx.
assert(Target:YjH bs tx msg fence first x ev).
{ destruct(classic(YtK x ev rec tail))as[Saved|Missing].
- exact(YuJ x bs tx msg fence first ev rec tail Cx(proj2(proj1 Head))Saved).
- exact(YuT head x bs tx msg fence first ev owns Query(Tables x Lx) (YuU head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))Cx Missing)). }
pose proof(YfD bs tx msg fence first x a ev eq_refl Target)as Ta.
destruct(Yho start x bs tx msg fence first Full Floor Owned)as(Resx&Logs).
assert(Res:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Resx ev rec tail Cx)as(o1&R1&Chn);exists o1;exact(conj(Ya3 x a bs tx msg fence first eq_refl o1 R1)Chn). }
pose proof(Ys3 x a bs tx msg fence first ev eq_refl(Logs ev rec tail Cx ev rec(or_introl eq_refl)))as Log.
assert(Fields:Yva a ev rec).
{ pose proof(proj1(proj2(proj2 Light)))as Ready.
assert(Writer:List.In(w2n op)YfP)by(rewrite Byte;cbn[YfP List.In];do 19 right;left;reflexivity).
pose proof(YCu(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yyj _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
exact(Ready head x y j At Past On Run Next Cut Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch Byte ev rec(proj1 Xa)Fe Gap). }
destruct Fields as(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&ra&rb& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&FieldsA&Linked) &_).
pose proof Runtime as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(B:Ycj a root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ra rb a).
{ exact(conj Nest(conj(conj Xa(conj Res(fun _ _=>eq_refl)))(conj(conj Startup(conj Runtime(conj Access Child)))Handles))). }
assert(Init:Ybw a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj FieldsA Linked))).
assert(CutS:lower<=clock(snd(evaluate(Yz,a))))by(rewrite Call;exact TimeU).
pose proof Xa as(_& (Pk&TailF&_) &_).
pose proof Pk as(tab&okeys&onodes&oord&ocap&size&stride&Pub&Ready&Ord& (lg1&data&cnt&cap&LS& (D0&D8&D16) &Hs&Le&Pos&Fit&Roof&Disj) &_&Above&_).
assert(Fetch':eval a Yar=Some(ValWord(n2w 255))).
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch;exact Fetch. }
pose proof(proj1(proj2 Fe))as RoofE;change scratchEnd with 2965299200 in RoofE.
assert(CapS:cap<dimword 64)by(pose proof(w2n_lt lg1);lia).
  assert(Out:forall c,(~YOj lg1 data cap c) ->Yjsn a ev c).
{ intros c Not l1 d1 c1 L1 E0 E16 Sm V;apply Not.
rewrite LS in L1;injection L1 as<-;rewrite D0 in E0;injection E0 as<-;rewrite D16 in E16.
assert(c1=cap).
{ injection E16 as Eq;rewrite !N.mod_small in Eq by assumption;now symmetry. }
subst c1;exact V. }
pose(Cell:=Yjso a ev rec bs tx msg fence first).
assert(Heap:forall p r b len c,List.In(p,r)((ev,rec)::tail) ->YeP a p b len ->YA b len c ->Yjsm a bs tx msg fence first c).
{ intros p r b len c I Seg C;destruct Oa as(sel&Rs&All);exists sel,b,len.
exact(conj Rs(conj(All ev rec tail Ca p r I b len(or_introl Seg))(conj(Yzm x a msg eq_refl Floor ev rec tail Ca p r I b len(or_introl Seg))C))). }
assert(Rows:forall c,YRF a ev c ->Cell c).
{ intros c Oc;split.
+destruct(Yjqa a root stack ev rec tail l c Nest Xa Oc)as[(B1&_&B3)|(b&len&R&C)].
*left;split;[exact B1|exact B3].
*right;exact(Heap ev rec b len c(or_introl eq_refl)R C).
+apply Out;exact(Yjqn a root stack ev rec tail l bs tx msg fence first c lg1 data cap Nest Xa Ca Oa LS D0 D16 CapS Le Roof Oc). }
assert(Older:forall p r b len c,List.In(p,r)tail ->YeP a p b len ->YA b len c ->YRF a p c ->Cell c).
{ intros p r b len c I Seg C Oc;split;[right;exact(Heap p r b len c(or_intror I)Seg C)|].
apply Out;intro V.
destruct(Yi1E a ev rec tail l(YEW x a eq_refl Orders)Ca Xa)as(Apart&_).
pose proof Oa as(sel& (hp&_&_&_&Hp&_&Hi&_) &_).
pose proof(Yjqh a p r b len hp(TailF p r I)Hp Seg)as Lo.
change(w2n Yy)with scratchStart in Hi;unfold YA in C.
destruct V as[(i&J& ->)|(V1&V2)].
{ rewrite Yo in C by(change(dimword 64)with 18446744073709551616;cbn in J;intuition(subst;lia));lia. }
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Sm|Bg];[|lia].
specialize(Apart lg1 data cap LS D0 D16 CapS Sm p r b len I Seg);unfold YU in Apart;lia. }
assert(Live0:forall c,YSc a tab c ->Cell c).
{ intros c Bc;split.
+pose proof Oa as(sel& (hp&_&_&_&Hp&_&Hi&_) &_).
change(w2n Yy)with scratchStart in Hi.
assert(Own:Yep a ev c)by(left;exists tab;exact(conj Pub(or_intror(or_intror Bc)))).
specialize(Above lg1 LS).
destruct(Yzx a ev rec hp c(Yfg a ev rec Pk)Fe Hp Own)as[Old|[Band|[->| ->]]].
*destruct(YKS a ev rec hp c(Yfg a ev rec Pk)Fe Hp Own Old)as(b&len&Seg&C).
right;exact(Heap ev rec b len c(or_introl eq_refl)Seg C).
*destruct(Y7j a ev hp tab okeys onodes oord ocap size stride Hp Ready Ord c Bc)as[Low|(_&Tp)];[lia|].
left;split;[lia|left;lia].
*left;split;[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|right;exists 88;split;[cbn;tauto|reflexivity]].
*left;split;[rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|right;exists 136;split;[cbn;tauto|reflexivity]].
+apply Out;intro V;exact(Disj c(or_intror(or_intror Bc))V). }
assert(To:forall N,tally u N ->tally y N)by(intros N;apply(YlMy u y);rewrite EndClock;reflexivity).
assert(Of:forall N,tally x N ->tally a N)by(intros N;exact(YlMy x a N eq_refl)).
destruct(YlNS input ctxt s0 k a root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ra rb lower tab D U P Site Ma Fetch' B Ta Front Order CutS Init Jname Log Pub u Call)as[K|((y1&z&key&value&ret&_&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11) &Pay)].
- left;intros N O;exact(To N(YlNU a u root stack ev rec tail l tab Cell Nest Ca Xa Ex Obs Pub Rows Older Live0 K N(Of N O))).
- right;split.
+intros N O;refine(To(N+1) (YlN4 a u root stack ev rec tail l tab Cell Nest Ca Xa Ex Obs Pub Rows Older Live0 _ N(Of N O))).
right;exists y1,z,key,value,ret.
refine(conj A2(conj A3(conj A5(conj _(conj A6(conj A7(conj A8(conj A9(conj A10 A11))))))))).
intros q Q;destruct(A4 q Q)as(stop&R1&R2&_);exists stop;auto.
+intros n1 m1 P1 P2.
refine(paid_potential a u ev rec tail root stack n1 m1 Nest Ca(proj1(proj1 Ex)) (proj1(proj2(proj1 Ex)))Obs Pay(QFX.YKV x a n1 eq_refl eq_refl P1) (QFX.YKV y u m1 _ _ P2)).
1,2:rewrite EndClock;reflexivity.
Qed.
End QdeY.
Module QdeZ.
Import Q8b QcXu QBi QA8 Qqx Qm9.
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
Import Qb3 Qat QT Qkh Qan Qah Qbr QaR QQ QaI Qai QJ QcYl QcX7 Qqv QiH QhE Qd7 Qrc QcTv QqO Qjp Qfp QaL QaQ QN QG Qay Qcu Qeu Qo7 Qab QlO QaE Qr5 Ql6 Qpr Qgw QrH QcY9 QcYm Q75 QcPq Qac Qcj Qaw Qcs Qa5 QcRz QcS0 QcSB QcUi QcUh QjP Qpg Q6n QY QqM Qna Qdw Qj1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qai QiH QY QN QG Q17 QQ QfR Qah Qeu Qd7 Qht QrV Qat Qcs Qbr Qab QcSN QaR Qa5 QcU Qqv Qau.
Import QT SiteTracker.
Import QcQ1 QcQ3 Qji Qqe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy QdU Qb3 QaF Qa5 Qah Qbr QaR QQ QaI QbF Qac Qai QJ Qab QjP QhE Qd7 Qpg QcKE QqM Qjp Qj1 QaQ QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg6 Qaw Qgi Qkh QaF Qcn FrameIterationWork Qa5 QbU Qah Qcs Qbr QaR QaI QbF Qb8 Qai Qcj QaA Qb9 Qlk QJ Qab QhE QcKa QY QaQ QN QG Qap Qa3.
Import QgG.
Import Qe5 BBCopy.
Import QlL QcL9 Qlt.
Import Qk8 BBPc.
Import QjP Qan Qay Qat QcQJ QcR0 Qdw Qcu QcRg Qb3 Q8r QcR2 QcR1 Qac QcRt QbWc QcRv QQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb BBCopy Qlt QgG Qe5 Qg6 Qgi QaF Qcn FrameIterationWork Qa5 QbU Qbr QaR QaI QbF QaA Qb9 QJ Qab QhE Q6n QcRw QlL QN QG Qap.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import QbmO FrameIterationWork Qa5 Qc4 Qcs Qbr QaR QaI QJ QcX4 Qfp QY QN Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qgi QbF QAk QcKa QlL QaQ QN Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeu Qlt Qbxb Qbvr Qbzk Qaw Qgi Qcn FrameIterationWork Qa5 Qao Qah Qcs Qbr QaR QQ QaI QbF Qac Qai QJ QlL QcQ4 QY QN QG.
Import SiteTracker QiV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeu Qgi Qcw Qcn FrameIterationWork Qa5 Qao QaP Qcs QaX Qbr QaR QaI Qb8 Qai QJ Qab QlL QcQe QcQ8 QcQA QY QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qg6 Qb3 Qaw Qgi Qkh QaF Qcn FrameIterationWork Qa5 QbU Qah Qcs Qbr QaR QQ QaI QbF Qb8 Qac Qai Qcj QaA Qb9 Qlk QJ Qab QhE QcKa QY QaQ QN QG Qap Qa3.
Import QgG Qan.
Import Qe5 BBCopy.
Import QlL QcL9 Qlt.
Import Qk8 BBPc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlt Qgi QbF Qab QcKa Q6n QlL QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qlt QbWc Qgi Qao QqA QbF QAk Qab QcKa Q6n QlL QN Qa3 QaQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb BBCopy Qb3 Qgi QaF QQ QbF Qac QJ Qab QcKa Q6n QlL QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlt QblJ Qb3 QbF Qab QcKa Q6n QlL QaQ QN Qau.
Import QT SiteTracker.
Import QcQ1 QcQ3 Qji Qqe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy QdU Qb3 QaF Qa5 Qah Qbr QaR QQ QaI QbF Qac Qai QJ Qab QjP QhE Qd7 QcKE QqM Qjp Qj1 QaQ QN QG.
Import QcQ4 QcQ8 QcRw QcRt QcRv QcQ1 Qpr QlL QcKa Qpd Qgw Qqv Qna Qrc Q6n Qpg QcRz QdA8 QdA9 Qjx QuC QcTw QcTH.
Import FrameIterationWork Qer QcL9 Qd1r Qlk QdA3 QdAO QdAR QdAW.
Open Scope N_scope.
Import QdAX QdeI QdeJ QdeL QdeM QdeO QdeP QdeY.
Import panSem.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YlNW input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (lower<=clock head ->YrW start bs pl rows n bo arr tx log buf msg fence first(Yc8 head)) ->YkM head high Live ->owns(n2w 88:word 64)(w2n bs+80-88) ->Yjv head msg owns -> (forall x,reached driver head Yb7 x ->YbC x log) -> (forall x,Live x ->YZ x bs tx msg fence first owns/\ Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x) -> (forall x,live_history Live head x ->Yan Yaq x=true ->lower<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x) ->Yrk start lower ->Y1s start lower ->YiLH head lower bs tx msg fence first Live ->YgR start(high+1) ->YwB start high ->Yi2m start bs tx msg fence first Live ->Y5M head ->forall x y,live_history Live head x ->live_history Live head y ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Live x ->Live y ->YlNT x y.
Proof.
intros D start lower Site U P Front Before After Bound Geo Entry Fuel Owned88 Query Journal Tables Heads Light LaunchReady Regions Layout Clean Read Base.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Fuel1:YkM head lower Live)by(intros x Pr G T;exact(Fuel x Pr G ltac:(unfold lower in T;lia))).
destruct(YicU input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site U P Front Before After Bound Geo Fuel1 Query Journal Tables Heads Light LaunchReady Regions Layout Clean)as(Packets&_&_&_&Steps).
destruct(YiMw input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live D Site Before After Entry Packets Steps)as(Cases&_).
pose proof(fun x H O T=>YYE input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live D Site Before After Entry Packets Steps x H O T)as Every.
destruct(LaunchReady head bs pl rows n bo arr tx log buf msg fence first Live Site(fun x L=>ex_intro _ owns(conj(proj1(Tables x L))Query)))as(Targets&Creates&Warm&_).
pose proof(YjdV input ctxt s0 k lower D U P Warm Targets Creates)as CellsReady.
assert(Addr:w2n(YD bs)+59<=w2n tx)by(destruct Geo as(_&_&_&Limit&_);lia).
intros x y Past Hist Prefix On Run Next Low Lx Ly.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Qb8.Ye8 x On)as(w&Guard&NZ&Cl).
pose proof(QdAX.driver_orders input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site U P Front Before After Bound Geo Entry Fuel Owned88 Query Journal Tables Heads Light LaunchReady Regions Layout Clean Read Base x Past On ltac:(lia))as Ox.
pose proof(Heads x Past On ltac:(lia))as Hd.
pose proof(Every x Past On ltac:(lia))as St.
pose proof Hd as((Bank&Keys) & (Full&Floor&Owned&Order) &_&Root).
pose proof(Root Prefix Lx x eq_refl)as(Runtime&_&_&_&ActWarm&_).
pose proof(Yck head x Prefix)as Local.
pose proof(reached_trans _ _ _ _ _ _ Site Local)as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YaD YF YR(dec_clock x))as(j&W).
destruct(Tables x Lx)as(Rx&_&Links).
destruct(classic(YbE(dec_clock x)y j))as[Done|NC].
{ destruct(Yho start x bs tx msg fence first Full Floor Owned)as(Res&Logs).
left;intros N0 T0;refine(YlNB input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor D Layout U P Clean Site Front Addr Geo x y j Prefix On Run Next Low Bank Done Full Floor Owned Order(Journal x Local)ActWarm Links Keys(Cases x y j Prefix On Run Next Lx Past Ly Low W Bank Full Floor Owned Order Res Logs Done)Ox N0 T0). }
destruct(YlL _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&op&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(Yka _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Full0.
set(a:=Ybg(YaX(dec_clock x))pc)in*.
pose proof(reached_child _ _ _ _ _ _ Local(while_body_run _ _ _ w Guard NZ Cl))as InDriver.
destruct(Yg4P _ head(dec_clock x)y(proj1 Mi)InDriver Run)as[Fin|(q&result&Q&LocalSite&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(YaD YF Ybq mid)as(j' &J').
apply(YCe(dec_clock x)_ j(12+j')(proj1 Mi)Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
change(evaluate(Yz,a)=(None,result))in RunCall.
rewrite Call in RunCall;injection RunCall as<-.
assert(TimeU:lower<=clock u)by(rewrite EndClock in Low;exact Low).
assert(LinksA:Yaw a)by exact(Ycb x a eq_refl Links).
assert(Tx:lower+1<=clock x)by lia.
destruct(classic((((Yk0 op \/w2n op=64) \/w2n op=92) \/Ym8 a(w2n op)) \/Ye5 a op))as[Easy|Hard].
- assert(Move:Yfk a u bs tx msg fence first).
{ destruct(classic(Yk0 op \/w2n op=64 \/w2n op=92))as[Ar|NAr].
{ exact(Read x a u op Lx Ar eq_refl Full0 Fetch Call). }
pose proof Bank as(ev&rec&tail&root&stack&L&Nest&Spill&_&_&Buf&_).
pose proof(proj1 L)as(E&Cur&_).
destruct(proj2 Full ev rec tail(conj E(conj Cur Spill)))as((l&X) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
refine(Yi2j input ctxt s0 k a u ev rec op bs tx msg fence first owns D Full0 _ Front Buf _ Fetch(path_mapped _ _ _ _ M Full0)Fr Gap(proj1 X) (Ya3 x a bs tx msg fence first eq_refl owns Rx)Owned88 Call).
- destruct Easy as[[[[Bad|Bad]|Bad]|Mem]|Pr];[exfalso;tauto|exfalso;tauto|exfalso;tauto|right;exact Mem|left;exact Pr].
- exact(Yma start x Yb7 lower M(Yab _ _ _ D)U P eq_refl Visit ltac:(lia)). }
left;intros N0 T0;refine(YlN3 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site U P Bound Geo Front Query(fun z L=>proj1(Tables z L))Warm Light Fuel1 x y j Prefix On Run Next Low Tx W Past Lx Hd St pc u op NC Pc LocalSite Fetch Call EndClock _ _ Move LinksA N0 T0).
+intro B;destruct Easy as[Rd|Pr];[exfalso;exact(YjtO a op _ Rd eq_refl(or_intror B))|exact Pr].
+intro B;destruct Easy as[Rd|Pr];[exfalso;exact(YjtO a op _ Rd eq_refl(or_introl(eq_sym B)))|exact Pr].
- assert(OtherOp:~(((Yk0 op \/w2n op=64) \/w2n op=92) \/Ym8 a(w2n op)))by tauto.
assert(No:~Ye5 a op)by tauto.
assert(Writer:List.In(w2n op)YfP).
{ refine(Yi2q a op OtherOp No _);intro Range.
exact(YHi start a x(proj1 M)Full0 eq_refl(Fuel1 x Prefix On Tx Past a op eq_refl LocalSite Fetch(or_introl Range))). }
destruct(Regions x Prefix On Tx Lx Past a u op eq_refl LocalSite Fetch No Writer Call TimeU)as(Move&Copy).
destruct(classic(List.In(w2n op)YoZ))as[Launch|Quiet].
{ left;intros N0 T0;exact(YlN5 input ctxt s0 k head high bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site U P Bound Geo Front Query Journal Tables Light LaunchReady CellsReady x y j Prefix On Run Next Low W Lx Ly(conj Full(conj Floor(conj Owned(conj Order St))))Hd pc u op NC Pc Full0 Fetch Call EndClock No LocalSite Writer Move Copy Launch N0 T0). }
destruct(N.eq_dec(w2n op)255)as[Byte|N255].
{ exact(YlNV input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site U P Bound Geo Front Query(fun z L=>proj1(Tables z L))Warm Light Fuel1 x y j Prefix On Run Next Low Tx W Past Lx Hd St pc u op NC Pc LocalSite Fetch Call EndClock No Byte Move LinksA). }
left;intros N0 T0;exact(YlN3 input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site U P Bound Geo Front Query(fun z L=>proj1(Tables z L))Warm Light Fuel1 x y j Prefix On Run Next Low Tx W Past Lx Hd St pc u op NC Pc LocalSite Fetch Call EndClock(fun B=>False_ind _(Quiet B)) (fun B=>False_ind _(N255 B))Move LinksA N0 T0).
Qed.
End QdeZ.
Module Qdea.
Import Q8b QcXu QBi QA8 Qqx Qm9.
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
Import QaC Q8L Qat QT Qkh Qan Qah Qbr QaR QQ QaI Qai QJ QcYl QcX7 Qqv QiH QhE Qrc QcTv QqO Qjp Qfp Qb4 QaL QaQ QN QG Qay Qcu Qo7 QaG Qab QlO QaE Qr5 Ql6 Qpr Qgw QrH QcY9 QcYm Q75 QcPq Qac Qcs Qa5 QcRz QcS0 QcSB QcUi QcUh QjP Qpg Q6n QqM Qna Qdw Qj1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qai QiH QbV QN QG QkH Q17 QQ QjV QfR Qcp Qah Qht QrV Qat QeY Qcs Qbr Qab QcSN QaR Qa5 QcU Qqv QjQ Qau.
Import QT SiteTracker.
Import QcQ1 QcQ3 Qji Qqe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy QdU Qa5 QaG Qah Qbr QaR QQ QaI QbF Qac Qai QJ Qab QjP QhE Qpg QcKE QqM Qjp Qj1 QaQ QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi Qkh FrameIterationWork Qa5 Qah Qcs Qbr QaR QaI QbF Qb8 Qai Qb9 QJ Qab QhE QcKa QaQ QN QG Qa3.
Import QgG.
Import BBCopy.
Import BBPc.
Import QjP Qan Qay Qat QcQJ QcR0 Qdw Qcu QcRg Q8r QcR2 QcR1 Qac QcRt QaG QbWc QcRv QQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QgG Qgi FrameIterationWork Qa5 Qbr QaR QaI QbF Qb9 QJ Qab QhE Q6n QcRw QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import QbmO FrameIterationWork Qa5 Qc4 Qcs Qbr QaR QaI QJ QcX4 Qfp QN Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qgi QaG QbF QAk Qcp QcKa QaQ QN Qa3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbxb Qbvr Qbzk Qgi FrameIterationWork Qa5 Qao Qah Qcs Qbr QaR QQ QaI QbF Qac Qai Qcp QJ QcQ4 QN QG.
Import SiteTracker QiV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi Qcw FrameIterationWork Qa5 Qao QaG QaP Qcs QaX Qbr QaR QaI Qb8 Qai Qcp QJ Qab QcQe QcQ8 QcQA QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi Qkh FrameIterationWork Qa5 QaG Qah Qcs Qbr QaR QQ QaI QbF Qb8 Qac Qai Qb9 QJ Qab QhE QcKa QaQ QN QG Qa3.
Import QgG Qan.
Import BBCopy.
Import BBPc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi QbF Qab QcKa Q6n QN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QbWc Qgi Qao QaG QqA QbF QAk Qab QcKa Q6n QN Qa3 QaQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qgi QQ QbF Qac QJ Qab QcKa Q6n QN QG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QblJ QbF Qab QcKa Q6n QaQ QN QjQ Qau.
Import QT SiteTracker.
Import QcQ1 QcQ3 Qji Qqe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy QdU Qa5 QaG Qah Qbr QaR QQ QaI QbF Qac Qai QJ Qab QjP QhE QcKE QqM Qjp Qj1 QaQ QN QG.
Import QcQ4 QcQ8 QcRw QcRt QcRv QcQ1 Qpr QcKa Qgw Qqv Qna Qrc Q6n Qpg QcRz QdA8 QdA9 Qp4 Qk9 Ql6 Qpp QcbB QbS QaC QcbC Qjg QsD QpI Qsc Qpz QeY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qat Qb1 Qdw Qan FrameIterationWork Qa5 QaG QaR QQ QaI Qb8 Qai Qb9 QJ QrV Qo2 Qna QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qjp Qj1 QjK QcF QbV Qb4 QaQ QN QgC QG Qa3 Qay Qcu.
Import Qrc Qqv Qo7 QcU Qgw Qr5 Qpe Qah Qh0 Qbr Qac QT QaL QoM Qpn QaE QpN QsI Qcs QjP Qux QuC QcTw QcTH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qrq Qcd7 Qwg Qjg.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QceZ QcgA QrX QrO QrM QrN Qx1 Qd2 Q17 QdA8 QdA9 QdAA.
Import HostMemory.
Import ListNotations.
Import QdeI QdeP.
Import HostMemory.
Import QdeQ QdeY QdeZ.
Import panSem.
Local Opaque evaluate Yi guestAst.
Section Head.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first reservation stop:word 64)(owns sel:word 64->N->Prop).
Let bytes:=w2n stop-w2n reservation.
Let Live:=fun x:state 64 HostMemory.HostMemory=>(YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation bytes/\Yaw x) /\Ycp x.
Theorem run_paid input ctxt s0 k(head:state 64 HostMemory.HostMemory)high:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbO start high ->code start=Yi ->reached QG.entry_call start driver head ->Yh6 start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall x,reached driver head Yb7 x ->YbC x log) ->YZ head bs tx msg fence first owns ->Yjv head msg owns -> (Yn2(Yc8 head) ->Ypo head bs msg(Yc8 head)) -> (forall child,YE head child ->Ybi head child msg) -> (forall ev,YE head ev ->Ybk head ev 16=0) ->mapped head ->owns reservation bytes ->w2n msg+176<=w2n reservation ->Ynu owns head -> (YrW start bs pl rows n bo arr tx log buf msg fence first(Yc8 head)) ->YkM head high Live ->Ybc start pl ->YgM start driver head -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop b len ->owns b len) ->Live head ->Yfv dir(w2n arr+128) (w2n tx)sel head ->Yf2 sel head -> (forall p len,sel p len ->owns p len) -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->Yn2 head ->forall x y,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->high+1<=clock y ->YlNT x y.
Proof.
intros D start U P Seeds Cstart At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Root.
assert(Uy:YC QG.entry_call start(high))by(intros p0 s1 f args b ls sh A B C E T G;exact(U p0 s1 f args b ls sh A B C E ltac:(lia)G)).
assert(Py:YB QG.entry_call start(high))by(intros tag s1 sc fr A T B C;exact(P tag s1 sc fr A ltac:(lia)B C)).
assert(Balance:YAL bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns head(high)).
{ intros a u op Here Fetch Byte Own71 Rn Tm La.
exact(YQD input ctxt s0 k(high)bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns driver head a u op D Uy Py H1 Nib H2 H3 H4 H5 Under At Here H17 SubR H7 H8 Fetch Byte Own71 Rn Tm La). }
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _(conj Code(YQ _ _ _ D):mapped start)At)as Mapped0.
assert(Handlers:YLg bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)).
{ refine(YFi bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head(high)Mapped0(YFk bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D(conj Code(YQ _ _ _ D))At eq_refl SubR H17 H8 H9(YFj bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)D(conj Code(YQ _ _ _ D))At Uy Py(YFh bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns input ctxt s0 k head(high)stop D Under Uy Py Nib H2 H3 H8 eq_refl H17 SubR H11)))). }
destruct(Yine bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns sel input ctxt s0 k head(high)D Uy Py(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18(fun _=>H19)Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Handlers)as(Prior&Dispatch&Inputs&Restore).
  destruct(Ycn _ _ _ Uy Py)as(Uz&Pz).
assert(Keep:forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->high+1<=clock x ->live_history Live head x/\ (YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation(w2n stop-w2n reservation) /\Yaw x) /\Ycp x).
{ intros x0 Px Ox Tx.
refine((Yika bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation stop owns input ctxt s0 k head(high+1)D Uz Pz(fun h B=>Seeds h ltac:(lia))Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 _(fun _=>H19)_ _ Nib Under SubR Init _ _ x0 Px Ox Tx)).
- intros a u op Here Fetch Byte Own71 Rn Tm La;exact(Balance a u op Here Fetch Byte Own71 Rn ltac:(lia)La).
- intros z Pz0 Oz Tz;exact(Fuel z Pz0 Oz ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Tm O Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow EndTime.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)(Ymn _ _ _ _ O)Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr Tz Gn.
destruct(Inputs a b Hit Dn E ltac:(lia)(Ymn _ _ _ _ O)La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr ltac:(lia)Gn)as(Wr&St).
split;[|exact St].
intros site f args w body ls rt r0 z0 Al Rs Calls Ent call Evb Fr0 T0;exact(Wr site f args w body ls rt r0 z0 Al Rs Calls Ent Evb Fr0 ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Tep;exact(Restore a b Hit Dn E ltac:(lia)(Ymn _ _ _ _ O)La ep Epi ltac:(lia)). }
assert(M:mapped start)by exact(conj Code(YQ _ _ _ D)).
pose proof(YiMY bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(w2n stop-w2n reservation)owns start head high Code At H14 H15 H16 H17 H18 Balance Fuel(fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Ymn _ _ _ _ O)))as Pass.
destruct(Seeds high(N.le_refl _))as(Ready&Auth&Prologue&_&Light&LaunchReady&Layout&Clean).
assert(Heads:forall x,live_history Live head x ->Yan Yaq x=true ->high+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live x)by(intros x H O T;exact(proj1(Prior x H O T))).
assert(Tables:forall y,Live y ->YZ y bs tx msg fence first owns/\ Yam y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw y).
{ intros y((R&Link) &_);exact(conj(proj1 R)(conj(Yet y bs tx msg fence first _ owns(proj1 R)H6)Link)). }
assert(Regions:YiLH head(high+1)bs tx msg fence first Live).
{ intros x Past On Time X Hx a u op Same Path Fetch No W Call T.
exact(Pass x Past On ltac:(lia)X Hx a u op Same Path Fetch No W Call ltac:(lia)). }
assert(Front:w2n YG<=w2n bs)by lia.
pose proof H8 as(BsLog&LogBo&BoArr&ArrTx&_).
assert(LogTx:w2n log+YP<=w2n tx)by lia.
assert(Fuel1:YkM head(high+1)Live)by(intros x Pr G T;exact(Fuel x Pr G ltac:(lia))).
assert(Area88:owns(n2w 88:word 64)(w2n bs+80-88))by(apply H6;left;left;right;right;right;right;right;auto).
assert(Read:Yi2m start bs tx msg fence first Live).
{ intros y a u b((R&W) &ev&rec&Fr&Small&Gap&Stack)Op E Site Fetch Call.
refine(YiFr input ctxt s0 k a u b bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation bytes owns D M Site Fetch Call Op H1 H3 H4 H5 H6 H7 H8 _).
split;[split;[exact(Ygs y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|exact(Ycb y a E W)]|].
exists ev,rec;split;[exact Fr|split;[exact Small|split;[exact Gap|change(Ya6(Yl a)ev rec);now rewrite E]]]. }
intros x y Px Ox Run On Ty.
assert(Tx:high+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(Keep x Px Ox Tx)as(Hx&Lx).
destruct(Keep y(Qbr.prefix_next _ _ _ Px Ox Run)On Ty)as(Hy&Ly).
pose proof(QaJ.Yay _ _ _ _(Yck head x Px))as Th;change(clock x<=clock head)in Th.
refine(YlNW input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns Live D At Uz Pz Front BsLog LogTx H7 H8(fun _=>H19)Fuel Area88 H11 H9 Tables Heads Light LaunchReady Regions Layout Clean Read _ x y Hx Hy Px Ox Run On Ty Lx Ly).
exact(QdAE.Yjrn input ctxt s0 k high head D Uz Pz(Qfg.Yiv _ _ Ready)Auth(Y4A start high(high+1)ltac:(lia)Prologue)At ltac:(lia)Root).
Qed.
End Head.
End Qdea.
Module Qdeb.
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
Import SourceSemantics Parameters.
Import Qat FrameIterationWork Qa5 QaR QQ QaI Qai Qb9 QJ Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QcF Qb4 QN QG Qa3 Qcu.
Import Qrc QcU Qgw QjE Qpe Qah Qh0 Qe4 Qbr Qac QT QsI Qjg.
Import ffi.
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
Import Qao.
Import SiteTracker.
Import QbF QdP Qcw Qkm QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg QjE Qjg QrX QrO QrM QrN.
Import Qat.
Import FrameIterationWork.
Import Qa5 QkI QgA QfJ QmF Qa3 Qb9 Qbr QaR Qkn Qh0.
Import QT Qjd Qjt QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QJ Qab Qb4 Qoj Qah QQ Qai QN QG.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qkv QkJ Qrq Qe4.
Import panSem.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qwq.
Import QdeY Qdea.
Import panSem.
Local Opaque evaluate Yi guestAst.
Theorem YlNX input ctxt s0 k c(s:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start c ->YB QG.entry_call start c ->YbO start c ->Yq4 start c ->reached QG.entry_call start driver s ->c+1<=clock s ->~YmV s ->Yq6 s c ->Yn2 s ->forall x y,Qbr.driver_prefix s x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->c+1<=clock y ->YlNT x y.
Proof.
intros D start U P Seeds Heads At Low Open Meter Root.
destruct(Heads s At Low Open)as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&Facts).
cbv zeta in Facts.
destruct Facts as(H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&Nib&Under&SubR&Init& (sel&Cover&ClearSel&Incl&Sizes)).
pose proof(YVh s(c) (fun s:state 64 HostMemory.HostMemory=>(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw s) /\Ycp s)Meter)as Fuel.
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _(conj Code(YQ _ _ _ D):mapped start)At)as Mapped0.
exact(Qdea.run_paid bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns sel input ctxt s0 k s c D U P Seeds Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Root).
Qed.
Theorem YlNY input ctxt s0 k c:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start c ->YB QG.entry_call start c ->YbO start c ->Yq4 start c ->YqO start c ->forall s,reached QG.entry_call start driver s ->c+1<=clock s ->~YmV s ->Yn2 s ->forall x y,Qbr.driver_prefix s x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->c+1<=clock y ->YlNT x y.
Proof.
intros D start U P Seeds Heads Meter s At Low Open.
exact(YlNX input ctxt s0 k c s D U P Seeds Heads At Low Open(Y5J input ctxt s0 k c D U P Seeds Heads Meter s At Low Open)).
Qed.
End Qdeb.
Module Qdec.
Import QiV Qgi Qcw QAm Qao Qcs QaX Qbr QbF Qb8 Qab QJQ.
Import Qkc SiteTracker.
Import Basic.
Import Qaw Qe7 QfA Qwh Qzn Qxd.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QT Qj5 QvN Qer Qa5 QaP QAD QQ QdP QG5 QHb QJC QJD QIO QG0 QG6 QD7 QJE QJr QH6 QG7 QAZ QBo QgA Qac QyY Qht Qet QEb Qux.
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
Import QG QAv QCf Qg1 Qfg QcU Qb4 QoW Qsd QaJ QzS QY QN QFG QF7 QH0 Qhh QaI.
Import QJ FrameIterationWork QbV.
Import QIQ QaR Qy7 Qgr QcN QcO Qdq Qfe QFX Qb6 QcH Qa3 QG8 QIE QKb Qdu QcL QJ1 QLh Qsk Qtw.
Import Qsk Qtw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qn9 QdUH QdUI QdUJ QdUM QdUR QdUS QdZi QdZm Qdb0.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao Qa3 QY Qbs Qt4 Qlf QvH QHn Qab QT QQ Qac QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QN QG QaT.
Import words alignment.
Import QcQP Qac QT Qcw Qao QQ QJ QcQZ QY QN QG Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qbvc QdU QbO Qbb Qiq QN QT QJ QaN Qc4 QQ QY QaX QG Qaw QgU QaJ QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao Qac QaT.
Import panSem.
Import Qat QT QQ Qac QJ Qab QN QaT Qao QG Qa7 Qau QbaB QY Qaw.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Q8M Qat QT Q73 Qcw Qao QQ QJ Qab QcWs QcWu QcWq Q7d QcWt QcQr QcQv QN QG Qa3 Qbs QY Qac QjZ Qcou Qcos.
Import QjP SiteTracker QbRE Qxk.
Import Qcos Qac QaP Qao QRs QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr QwA QcQb.
Import QdKs QuL QEb QN QT QJ QQ Qcs QY QbJ Qaw Qfg QuC QbV SiteTracker FrameIterationWork Qb8.
Import Qb6 QcH Qcow Qb4 Qkm QtJ QcN QcO Qdq Qfe Qgr.
Import QJ1 Qtw QKb QIE QdeI QdeP.
Import QdeT QdeY.
Import panSem.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YlNZ:N:=Eval vm_compute in key_budget/4999.
Definition YlNa(s:state 64 HostMemory.HostMemory):=exists N n,tally s N/\YeY s n/\4999*N+n<=key_budget.
Lemma YlNb(s:state 64 HostMemory.HostMemory):YlNa s ->tally s YlNZ.
Proof.
intros(N&n&T&_&Le)ev rec tail C;specialize(T ev rec tail C).
change key_budget with 30000198 in Le;change YlNZ with 6001;lia.
Qed.
Theorem YlNc(start x y:state 64 HostMemory.HostMemory):mapped start ->YUF QG.entry_call start ->reached QG.entry_call start Yb7 x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->YlNT x y ->YlNa x ->YlNa y.
Proof.
intros M Pay At On Run On' Step(N&n&T&Pot&Le).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Ye8 x On)as(v&G&Nz&Tick).
destruct(Ye8 y On')as(v' &G' &Nz' &_).
destruct(Pay _ _ _ At Mx(ex_intro _ v(conj G Nz))Tick Pot Run(ex_intro _ v'(conj G' Nz')))as(m&Pm&Less).
destruct Step as[Same|(More&Drop)].
- exists N,m;split;[exact(Same N T)|split;[exact Pm|lia]].
- exists(N+1),m;split;[exact(More N T)|split;[exact Pm|pose proof(Drop n m Pot Pm);lia]].
Qed.
Theorem YlNd:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall head x,reached QG.entry_call start driver head ->~YmV head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->3<=clock x ->tally x YlNZ).
Proof.
refine(Ybn _ _ _(Yae _ _ Ygi(Yae _ _(Yae _ _ YcE YeR)YkgK))).
intros input ctxt s0 k(D& (Facts&Meter&_) &Fund);cbv zeta in Fund|-*;intros head x Hd Open Pre On Late.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_&_&Pay&_).
pose proof(YkfT input ctxt s0 k D Meter Sites)as Prem.
pose proof(Qaw.Yab _ _ _ D)as Bs.
destruct(Ygb(set_clock k s0)M Bs(Ygc _(proj1 M)Sites))as(U&P).
set(start:=set_clock k s0)in*.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Ycn _ _ _ U1 P1)as(U2&P2).
destruct Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as(((_&_&Later) &LateF) &_).
destruct(LateF(N.le_0_l _))as((Seeds&_) &Replay).
destruct Replay as(_&_&Heads&_).
change(0+1)with 1 in*.
pose proof(QaJ.Yay _ _ _ _(Qcs.Yck head x Pre))as Bd;change(clock x<=clock head)in Bd.
destruct(Seeds 1(N.le_refl _))as(Ready&Auth&Prologue&_).
assert(Root:Yn2 head).
{ exact(YHZ input ctxt s0 k 1 D(Qfg.Yiv _ _ Ready) (proj1 Auth) (Tr _ U1 P1)U1 P1 head ltac:(lia)Hd). }
apply YlNb.
induction Pre as[|x y Pre IH Ox Run].
- pose proof(path_mapped _ _ _ _ M Hd)as Mh.
destruct(Fund head Hd Mh)as(n&q&Pn&_& (m&l&Pm&Fs& ->) &Cap).
exists 0,m;split;[|split;[exact(YKV head(Yc8 head)m eq_refl eq_refl Pm)|unfold key_budget;lia]].
refine(YlNF head(Yc8 head)0 eq_refl eq_refl _).
exact(QdeS.YlNC input ctxt s0 k 1 head D U2 P2(Qfg.Yiv _ _ Ready)Auth(Y4A start 1(1+1)ltac:(lia)Prologue)Hd ltac:(lia)Root).
- pose proof(evaluate_clock _ _ _ _ Run)as Fall;change(clock y<=clock x-1)in Fall.
pose proof(QaJ.Yay _ _ _ _(Qcs.Yck head x Pre))as Bx;change(clock x<=clock head)in Bx.
pose proof(reached_trans _ _ _ _ _ _ Hd(Qcs.Yck head x Pre))as Atx.
refine(YlNc start x y M Pay Atx Ox Run On _(IH Ox ltac:(lia)Bx)).
exact(Qdeb.YlNY input ctxt s0 k 1 D U1 P1 Seeds Heads Later head Hd ltac:(lia)Open Root x y Pre Ox Run On ltac:(lia)).
Qed.
End Qdec.
Module Qded.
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
Import QaR Qe3 QU QbY QT QN Qbe QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 QcL Qwz QJ.
Import alist.
Import QiX.
Import words.
Import QT QN QU QZ QmX QQ Qeg.
Import Parameters.
Import Qnr Qau QcL QbY QJ Qbe QdJG QVM Qde7.
Import alignment.
Import Qau Qa7 QQ QJ QU QT QN Qnr Qao Qeg Qab QD2 Qde7 QdeC Qkr.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Import QdeU Qdec.
Import panSem.
  Definition paid_total:N:=Eval vm_compute in 16157*YlNZ+89*(YlNZ*(YlNZ+1)).
Lemma YlNe r n c:n<=2*c+1 ->r+c<=YlNZ ->YlNG r n<=paid_total.
Proof.
intros Ln Lr.
assert(A:n*r+r*r<=YlNZ*(YlNZ+1)).
{ rewrite<-N.mul_add_distr_r.
assert(n+r<=2*YlNZ+1-r)by lia.
transitivity((2*YlNZ+1-r)*r);[apply N.mul_le_mono_r;assumption|].
remember(YlNZ-r)as d eqn:E;assert(K:YlNZ=r+d)by lia;rewrite K;replace(2*(r+d)+1-r)with(r+2*d+1)by lia.
rewrite ?N.mul_add_distr_l,?N.mul_add_distr_r;lia. }
change paid_total with(16157*YlNZ+89*(YlNZ*(YlNZ+1)));unfold YlNG.
assert(16157*r<=16157*YlNZ)by lia;pose proof(N.mul_le_mono_l _ _ 89 A);lia.
Qed.
Definition YlNf:N:=14+paid_total.
Theorem YlNg {F} C(s:state 64 F)tab ks ns os c size stride src count pos:96<=C ->mapped s ->Ya s(strlit "dst")tab ->c<4194304 ->YnC s tab ks ns os c size stride ->Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->Yj s tab 24=panSem.Word pos ->w2n count+w2n pos<=YlNZ ->YcR C s Yzz YlNf.
Proof.
intros Rate M Dst Origin Rd Src Count Many Le.
assert(H:has_heap s).
{ destruct Rd as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&hpinfo&_).
destruct hpinfo as(hp&Hp&Bounds);exists 0,hp;split;[exact Hp|lia]. }
destruct(YlMb _ _ _ _ _ _ _ _ Rd ltac:(first[exact Origin|lia]))as(n&Sn&Bn).
destruct(QdeH.YlMr s tab ks ns os c size stride n Rd Sn)as(pos0&Pos0&Half);rewrite Many in Pos0;injection Pos0 as<-.
pose proof(N.div_mod n 2 ltac:(discriminate))as Dm;pose proof(N.mod_lt n 2 ltac:(discriminate))as Dl.
refine(YjG C s _(5+(2+(1+((4+paid_total)+2))))_ _ _);[|unfold YlNf;lia].
refine(YXI C s _ _ _ _(2+(1+((4+paid_total)+2)))_);intros cap A _.
pose proof(YtG _ _ _ _ _ _ Src Count A)as ->.
refine(YXI C _ _ _ _ _(1+((4+paid_total)+2))_);intros i Ei _;injection Ei as<-.
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
assert(At:reached Yzz s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One(Const(n2w 0))_ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
refine(Ykc C entry union_scan _ _ _ _ _).
- refine(YjG C _ _ _ _(YlNJ s tab ks ns os c size stride C(proj1 M)Dst ltac:(first[exact Origin|lia])Rate entry count n At M H(conj Rd Sn)_ _)_).
1,2:unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
pose proof(YlNe(YGz count)n(w2n pos)ltac:(lia)ltac:(pose proof(YkTN count(w2n count) (N.le_refl _)ltac:(change YlNZ with 6001 in Le;lia));lia));lia.
- intros u R Hu;pose proof(YI _ entry _ _ R M)as Mu;apply Yst;[reflexivity|exact Mu|exact Hu|].
intros r0 t0 k0 E0 N0 W0;exact(@YeF F _ YLu(panLang.Return(Const(n2w 0)))2 eq_refl u r0 t0 k0 Mu E0 N0 W0).
Qed.
Print paid_total.
Print YlNf.
End Qded.
Module Qdee.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf Qaq Qav QcB QaV QsH QU QbJ Qab Qbv.
Open Scope N_scope.
Import Qam Ql8 Qcl Qag QaG.
Local Abbreviation root:=Ydl.
Local Abbreviation union:= (Yh guestFn_htab_union_into).
Import Q8Z.
Local Opaque Yi evaluate.
Theorem destination_exists {F}(start en:state 64 F)parent:code start=Yi ->YE start parent ->reached root start union en ->exists dst,Ya en(strlit "dst")dst.
Proof.
intros Code Ev R. destruct deletion_checks as(Decl&Parents&Closed&Sites&Check&Fn).
destruct(Ygd union_header(fun _=>false)named_union Decl Parents root start en union Code eq_refl eq_refl R eq_refl)as(site&caller&At&Edge& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]).
{ discriminate Bad. }
unfold named_union in Name;apply bool_decide_spec in Name;subst f.
assert(Mark:Yf7V site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
pose proof(YaS _ _ Closed root start site caller Code eq_refl At)as No.
cbn beta in No;rewrite Mark in No;cbn in No;apply Bool.negb_false_iff in No.
pose proof(Yc3 _ _ _ _ _ Code At No)as Found.
rewrite Sites in Found;destruct Found as[<-|[]].
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _ Code Check At))Ev)as E.
destruct Here as[_ ArgsEq];subst args. destruct Enter as(vals&Args&Lookup&_).
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ybb(strlit "ev")136))as[tab|]eqn:T;[|discriminate].
destruct(eval caller(YlK 136))as[src|]eqn:S;[|discriminate].
injection Args as<-.
unfold Ybb in T;cbn[eval]in T;rewrite(YdJ caller _ parent 136 E)in T.
cbn[mem_load mem_load_f ValWord is_wf_shape]in T.
destruct(classical_dec _)as[Dom|];[|discriminate T].
rewrite(loaded_word(memory caller)(parent+n2w 136)%w)in T;injection T as<-.
unfold lookup_code in Lookup;rewrite(YJ _ _ Code _ _ At),Fn in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <-|discriminate].
exists(Y8(memory caller)parent 136);reflexivity.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QaG QJ Qaf QN QT Qao QQ ProtectedGlobal Qag QcK Qj6 Qcl SiteTracker Qaq QZ.
Import panSem.
Import Qj6 Qdu QpX.
Import QRT QQ3 QaG QU QN QT Qaf QQ QZ ProtectedGlobal Qaq Qat Qae Qab Qao.
Import Qb5f Q9O QaP Qbv Q9u Qb5g Qb5h Qam QaN Qav Qag QcK Q2i QJ.
Import SiteTracker Qr6 QCz.
Import lemmas.
Import QT QN QU Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QZ Qaq Qaf.
Import RunInvCont.
Import SiteEm QiY Qav PlacedSites Qro HandlerFam3 Qul Qag CoreSites2 SiteTracker Qam QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import alist.
Import QT QN QQ QZ Qfx QaG QaI QJ Qaf Qa5 QaR Qab QU.
Import Qao FrameIterationWork.
Import Qer Qam Qag Qcw Qkc QcF Qbs Qae Q2i QQ3 QcK Qaq.
Import extra.
Import QtQ.
Import QQ3.
Import QPR QTG SiteTracker QE7 QeN Qr6 Qzs Ql8 QZ QsH Qao QaG Qaq QQ Qae QN QT QJ QU Qbv Qab Qag.
Import Qj6 Qke Qav.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ Qag ProtectedGlobal Qae.
Import Qam Qaq Qaf.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl QaV QcB Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT Qcl QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qba Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg Qav.
Import Classical.
Import QbJ Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QCy QRp QRT QcK Qdu Qbs Qaf.
Import Qer QaI FrameIterationWork Qab.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg.
Import QPR Qr6 QU QsH QaG Qao QZ SiteTracker QbR1 QJ QQ QT QN Qbv Qzs ProtectedGlobal.
Import QaP Ql8 QRs QiV QcB QaV Qbr Qaq Qav QaX Qeg Qag Qcl Qba.
Import Qam Q73 Qae QbRb Qcw QbRT QH4 QD2 QbAG Q4Y Q8Z QOh QAZ QBo QgR.
Open Scope N_scope.
Theorem packet_destination {F}(u:state 64 F)child parent prev:mapped u ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YE u parent ->Ya u(strlit "child")child ->YCZ u parent prev ->forall en,reached root u union en ->exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst/\ cap<4194304/\ YnC en dst keys nodes ord cap size stride.
Proof.
intros Mu Fr Above Low Gap Act Ch(tab&keys&nodes&ord&cap&size&stride&Htab&R&Order&Own&Rb&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yj in Htab;now rewrite Htab).
destruct(ready_heap u tab keys nodes ord cap size stride R)as(hp&Ptr&Limit).
rewrite<-Etab in Own,R,Order.
intros en At;destruct(destination_exists u en parent(proj1 Mu)Act At)as(dst&D).
destruct(Yf7Y u en parent dst(proj1 Mu)Act At D)as(caller&Call&Mem2&Dom2& ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(YfQD u parent child Mu Act Ch Above Fr)Own keys nodes ord cap size stride R Order caller Call)as(Field&Keep).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Y8;now rewrite Field).
rewrite E in D;rewrite Etab in R,Order,Keep.
destruct(Yf6C u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop&Ptr' &Lo&Hi).
assert(Re:YnC en tab keys nodes ord cap size stride).
{ refine(YWn u en tab keys nodes ord cap size stride R(YbJ _ _ _ _ At)_ _).
- intros low(h&H&B&_);unfold Yn in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists tab,keys,nodes,ord,cap,size,stride;split;[exact D|split;[|exact Re]].
destruct Order as(Base&Orders&Nodes&Keys&Tab).
change(2952790016<=w2n ord)in Base;lia.
Qed.
End Qdee.
Module Qdef.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qaa Qao QaG Qa3 QbjT QY Qbs Qt4 Qlf QvH Qad QHn QU Qab QZ QT QQ Qac QJ QcQP QcQO QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QcQO QN QG QaT.
Import words alignment.
Import QcQP Qac QZ QT QU Qcw Qaa Qao QaG QQ QJ QcQZ QcQO QY QN QG Qbs Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq Qai QN QT QJ QaN Qc4 QQ QY QaX Qad Qah QG QU Qaa QgU QaJ Qby QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao Qac QaT QZ.
Import panSem.
Import Qat QT QU QQ QQb Qac QJ Qab QN QaT Qad QnN Qao QG Qai QcQ Qa7 Qaa Qau QbaB QY Qah.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QZ QT QU Q73 Qcw Qaa Qao QbR QaG QQ QJ Qab QcWu QcWq Q7d QcWt QcQr QcQv QN QG Qa3 Qbs Qad QY Qac QjZ Qjx Qcou Qcos.
Import SiteTracker QbRE Qxk QcQO.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qcos Qcow QbAW Q8Z Qac QaP Qao QQ QRs Q4Y QE7 QeN.
Import SiteTracker Qr6 QZ QT QU.
Import QaG Qab QJ.
Import QPR Ql8 QN QiV Qzs Qt4 Qad Qaa.
Import QuL Qjx Qgc QdKo QbF Qkm QfI Qcs Qa5 QaR QaI Qbr QwA Qwx QqS QyT Qvx QgZ Qfb Qjy Qai Qby FrameIterationWork QbR Qb8.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Import QdKs Qdee QdLX QcpA QfI QbO QD2.
Lemma exact_site {F}(iter site:state 64 F):follows_route YwW YR iter YmS site ->exists ep,site=set_var(strlit "err2")(ValWord(n2w 0))ep.
Proof.
intros(q1&s1& [= <-] &E1&q2&mid& [= <-] &E2&q3&s3& [= <-] &E3&q4&s4& [= <-] &E4&q5&ep& [= <-] &E5&q6&s6& [= <-] &E6&q7&last& [= <-] &E7&_& ->).
exists s6;inversion E7;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as<-;reflexivity end.
Qed.
Theorem finish_destination input ctxt s0 k(fin u en:T):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start 1 ->YkjN start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->Ykhd start ->Ykhe start ->reached QG.entry_call start Qcw.finish_body fin ->2<=clock fin ->reached Qcw.finish_body fin Ydl u ->reached Ydl u(Yh guestFn_htab_union_into)en ->exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst/\ cap<4194304/\ YnC en dst keys nodes ord cap size stride.
Proof.
intros D start Heads Price(r&z&Top&Ztime)U P Live Stop Fin Fclk Vu Ven.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdCd start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(Ye8 pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdG _ _ _ _ _ Route)Edge)as Visit.
assert(Late:2<=clock pre)by(pose proof(Yay _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)by(intros a A;exact(YiEP input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ydxt _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(Ydxe _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(YmV head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Yj2G input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YZZ start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yj in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yo by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
pose proof Bank as Bank0.
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcS _ _ _ Ex)as Rlo.
pose proof(proj1(YaM _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YE fin child)by(unfold YE;rewrite Ke;exact Ev).
destruct(YZZ start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yj pre rec 16=panSem.Word kd).
{ unfold Yj in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yo by lia;lia. }
assert(K:Yj pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg6i pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaI pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:Yj fin rec 0=panSem.Word parent).
{ unfold Yj in G0|-*;rewrite Hi;[exact G0|change(w2n Yy)with scratchStart;rewrite Yo by lia;lia]. }
pose proof(QAZ.YieL fin u _(proj1 Mf)Vu(proj1 QAZ.YieM))as Lu.
destruct(Ykha fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag&Kid&ActU&sn&m&v&ww&Psn&Fsn&Ks&Pre&Skip&Eq).
destruct(exact_site _ _ Route)as(ep0& ->).
destruct(evaluate(Qcw.finish_body,fin))as[rr zz]eqn:Run.
pose proof(Ya7 _ _ _ _ _ _ _ _ Fin Top Run)as End.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as Ready.
exact(packet_destination u child parent prev(path_mapped _ _ _ _ Mf Vu)Fp ltac:(lia)Sc Gp1 ActU Kid(Yfg _ _ _(Yj4e fin u parent prev Ready Lu))en Ven).
Qed.
End Qdef.
Module Qdeg.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao Qa3 QY Qbs Qt4 Qlf QvH QHn Qab QT QQ QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QN QG QaT.
Import words alignment.
Import QcQP QT Qcw Qao QQ QJ QY QN QG Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 QQ QY QaX QG QgU QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT.
Import panSem.
Import Qat QT QQ QJ Qab QN QaT Qao QG Qa7 Qau QbaB QY.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QQ QJ Qab QcWq QN QG Qa3 Qbs QY QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk.
Import Qcos QaP Qao QRs QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr.
Import QcN Qgr QN QT QJ QQ QY QbJ Qfg QuC SiteTracker FrameIterationWork.
Import QbO.
Import Qkr IRBackCapBuilderShift QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YlNh C(region p:prog 64)n:Prop:=covered_starts(fun _ _ s0 k=>forall s,reached QG.entry_call(set_clock k s0)region s ->forall x,reached region s p x ->mapped x ->has_heap x ->YcR C x p n).
Theorem YlNi C d region p n:covered_starts(fun _ _ s0 k=>YgB d s0 k ->forall s,reached QG.entry_call(set_clock k s0)region s ->forall x,reached region s p x ->mapped x ->has_heap x ->YcR C x p n) ->YlNh C region p n.
Proof.
intro A;refine(YWA d _ _ A _).
intros input ctxt s0 k Calm B s Hs x At M Hp r t w Run N W Al.
pose proof(YZc _ _ _ _ Calm(reached_trans _ _ _ _ _ _ Hs At))as Cs.
refine(B(raised d s)(YxH d _ _ _ _ Hs)(raised d x)(YxH d _ _ _ _ At)M Hp r(raised d t)w(YCv d _ _ _ _ Run N)N _ Al).
rewrite(Y1Z _ d p x Cs);exact W.
Qed.
End Qdeg.
Module Qdeh.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ QU QbJ Qab Qbv.
Open Scope N_scope.
Import Ql8 QaG.
Local Abbreviation root:=Ydl.
Local Abbreviation union:= (Yh guestFn_htab_union_into).
Import Q8Z.
Local Opaque Yi evaluate.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QaG QJ QN QT Qao Qaa QQ ProtectedGlobal QcK Qj6 SiteTracker QZ.
Import panSem.
Import Qj6 Qdu QpX.
Import QRT QQ3 QaG QU QN QT QQ QZ ProtectedGlobal Qat Qae Qab Qao.
Import Qb5f Q9O QaP Qbv Q9u Qb5g Qb5h QaN QcK Q2i QJ.
Import SiteTracker Qr6 QCz.
Import lemmas.
Import QT QN QU Qao QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QZ Qaa.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import alignment.
Import alist.
Import QT QN QQ QZ Qfx QaG QaI QJ Qa5 QaR Qab QU.
Import Qao Qaa FrameIterationWork.
Import Qer Qcw Qkc QcF Qbs Qae Q2i QQ3 QcK.
Import extra.
Import QtQ.
Import QQ3.
Import QPR QTG SiteTracker QE7 QeN Qr6 Qzs Ql8 QZ Qao QaG QQ Qae QN QT QJ QU Qbv Qab.
Import Qj6 Qke.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaP Qao.
Import Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qba Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QbJ Qkz Qom.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import Qau.
Import Qiq QSz QaT QjZ QCy QRp QRT QcK Qdu Qbs.
Import Qer QaI FrameIterationWork Qab.
Import QbY QuP QE7.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg.
Import QPR Qr6 QU QaG Qaa Qao QZ SiteTracker QbR1 QJ QQ QT QN Qbv Qzs ProtectedGlobal.
Import QaP Ql8 QRs QiV Qbr QaX Qeg Qba.
Import Q73 Qae QbRb Qcw QbRT QH4 QD2 QbAG Q4Y Q8Z QOh QAZ QBo QgR.
Open Scope N_scope.
Import Qdee.
Local Opaque evaluate Yi guestAst.
  Theorem YlNj {F}(u:state 64 F)child parent prev:mapped u ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YE u parent ->Ya u(strlit "child")child ->YCZ u parent prev ->forall en,reached root u union en ->exists dst keys nodes ord cap size stride,Ya en(strlit "dst")dst/\ cap<4194304/\ YnC en dst keys nodes ord cap size stride/\ Yj u parent 136=panSem.Word dst/\Yj en dst 24=Yj u dst 24.
Proof.
intros Mu Fr Above Low Gap Act Ch(tab&keys&nodes&ord&cap&size&stride&Htab&R&Order&Own&Rb&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yj in Htab;now rewrite Htab).
destruct(ready_heap u tab keys nodes ord cap size stride R)as(hp&Ptr&Limit).
rewrite<-Etab in Own,R,Order.
intros en At;destruct(destination_exists u en parent(proj1 Mu)Act At)as(dst&D).
destruct(Yf7Y u en parent dst(proj1 Mu)Act At D)as(caller&Call&Mem2&Dom2& ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(YfQD u parent child Mu Act Ch Above Fr)Own keys nodes ord cap size stride R Order caller Call)as(Field&Keep).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Y8;now rewrite Field).
rewrite E in D;rewrite Etab in R,Order,Keep.
destruct(Yf6C u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop&Ptr' &Lo&Hi).
assert(Re:YnC en tab keys nodes ord cap size stride).
{ refine(YWn u en tab keys nodes ord cap size stride R(YbJ _ _ _ _ At)_ _).
- intros low(h&H&B&_);unfold Yn in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists tab,keys,nodes,ord,cap,size,stride;split;[exact D|split;[|split;[exact Re|split;[exact Htab|]]]].
destruct Order as(Base&Orders&Nodes&Keys&Tab).
change(2952790016<=w2n ord)in Base;lia.
destruct Order as(_&_&_&_&Tab).
unfold Yj;rewrite Mem2;apply Keep;left;pose proof(w2n_lt parent)as Bp;rewrite Yo by lia;lia.
Qed.
End Qdeh.
Module Qdei.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qaa Qao QaG Qa3 QbjT QY Qbs Qt4 Qlf QvH Qad QHn QU Qab QZ QT QQ Qac QJ QcQP QcQO QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QcQO QN QG QaT.
Import words alignment.
Import QcQP Qac QZ QT QU Qcw Qaa Qao QaG QQ QJ QcQZ QcQO QY QN QG Qbs Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq Qai QN QT QJ QaN Qc4 QaS QQ QY QaX Qad Qah QG QU Qaa QgU QaJ Qby QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao Qac Qkd QaT QZ.
Import panSem.
Import Qat QT QU QQ QQb Qac QJ Qab QN QaT Qad QnN Qkd Qao QG Qai QcQ Qa7 Qaa Qau QbaB QY Qah.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QZ QT QU Q73 Qcw Qaa Qao QbR QaG QQ Qkd QJ Qab QcWu QcWq Q7d QcWt QcQr QcQv QN QG Qa3 Qbs Qad QY Qac QjZ Qjx Qcou Qcos.
Import SiteTracker QbRE Qxk QcQO.
Open Scope N_scope.
Import ListNotations.
Import Qcos Qcow QbAW Q8Z Qac QaP Qao QQ QRs Q4Y QBW QE7 QeN.
Import SiteTracker Qr6 QZ QT QU.
Import QaG Qab QJ.
Import QPR Ql8 QN QiV Qzs QgR QaS Qt4 Qad Qaa.
Import QuL QlG Qjx Qgc QdKo QdKp Q0M QbF Qkm QfI Qcs Qa5 QaR QaI Qbr QwD QwA Qwx QqS QyT Qvx QgZ Qfb Qjy Qmt QcKG QcQb Qkd Qai Qby FrameIterationWork QbR Qb8.
Open Scope N_scope.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QdKs Qdee QdLX QcpA QfI QbO QD2.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qaa Qao QaG Qa3 QbjT QY Qbs Qt4 Qlf QvH Qad QHn QU Qab QZ QT QQ Qac QJ QcQP QcQO QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QQ QJ QcQQ QcQO QN QG QaT.
Import words alignment.
Import QcQP Qac QZ QT QU Qcw Qaa Qao QaG QQ QJ QcQZ QcQO QY QN QG Qbs Qad.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq Qai QN QT QJ QaN Qc4 QaS QQ QY QaX Qad Qah QG QU Qaa QgU QaJ Qby QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao Qac Qkd QaT QZ.
Import panSem.
Import Qat QT QU QQ QQb Qac QJ Qab QN QaT Qad QnN Qkd Qao QG Qai QcQ Qa7 Qaa Qau QbaB QY Qah.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QZ QT QU Q73 Qcw Qaa Qao QbR QaG QQ Qkd QJ Qab QcWu QcWq Q7d QcWt QcQr QcQv QN QG Qa3 Qbs Qad QY Qac QjZ Qjx Qcou Qcos.
Import SiteTracker QbRE Qxk QcQO.
Open Scope N_scope.
Import ListNotations.
Import Qcos Qcow QbAW Q8Z Qac QaP Qao QQ QRs Q4Y QBW QE7 QeN.
Import SiteTracker Qr6 QZ QT QU.
Import QaG Qab QJ.
Import QPR Ql8 QN QiV Qzs QgR QaS Qt4 Qad Qaa.
Import QuL QlG Qjx Qgc QdKo QdKp Q0M QbF Qkm QfI Qcs Qa5 QaR QaI Qbr QwD QwA Qwx QqS QyT Qvx QgZ Qfb Qjy Qmt QcKG QcQb Qkd Qai Qby FrameIterationWork QbR Qb8.
Open Scope N_scope.
Import QdKs Qdef.
Local Opaque evaluate Yi guestAst.
  Theorem YlNk input ctxt s0 k(fin u en:T)few:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start 1 ->YkjN start 1 ->(exists r z,evaluate(QG.entry_call,start)=(r,z) /\ 2<=clock z) ->Yj3B start 0 ->Yf1q start 0 ->YC QG.entry_call start(0+1) ->YB QG.entry_call start(0+1) ->Ykhd start ->Ykhe start ->reached QG.entry_call start Qcw.finish_body fin ->2<=clock fin ->reached Qcw.finish_body fin Ydl u ->reached Ydl u(Yh guestFn_htab_union_into)en -> (forall head pre,reached QG.entry_call start driver head ->~YmV head ->Qbr.driver_prefix head pre ->Yan Yaq pre=true ->clock fin<clock pre ->QdeI.tally pre few) ->exists src count dst pos keys nodes ord cap size stride,Ya en(strlit "src")src/\Yj en src 24=panSem.Word count/\ Ya en(strlit "dst")dst/\cap<4194304/\YnC en dst keys nodes ord cap size stride/\Yj en dst 24=panSem.Word pos/\w2n count+w2n pos<=few.
Proof.
intros D start Heads Price(rtop&ztop&Top&Ztime)Facts Clean U P Live Stop Fin Fclk Vu Ven Few.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1 M)as C.
destruct(YdCd start fin C Fin)as(head&pre&site&Head&Prefix&On&Route&Edge&Fs).
pose proof(reached_trans _ _ _ _ _ _ Head(Yck head pre Prefix))as Loop.
destruct(Ye8 pre On)as(w&G&Nz&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock pre))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Nz Tick)).
pose proof(reached_child _ _ _ _ _ _(YdG _ _ _ _ _ Route)Edge)as Visit.
assert(Later:clock fin<clock pre)by(pose proof(Yay _ _ _ _ Visit)as Q;change(clock fin<=clock pre-1)in Q;lia).
assert(Late:2<=clock pre)by lia.
pose proof(path_mapped _ _ _ _ M Loop)as Mp.
assert(Ci:code(dec_clock pre)=Yi)by exact(proj1 Mp).
assert(Hi:forall a,w2n Yy<=w2n a ->memory fin a=memory pre a)by(intros a A;exact(YiEP input ctxt s0 k 1 head pre site fin a D Heads Late Head Prefix On Iter Route Edge A)).
pose proof(Ydxt _ _(strlit "cur_cont")ltac:(cbn;tauto)Ci Visit)as Kc;change(FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals pre)(strlit "cur_cont"))in Kc.
pose proof(Ydxe _ _(strlit "ev")ltac:(left;reflexivity)Ci Visit)as Ke;change(FLOOKUP(globals fin)(strlit "ev")=FLOOKUP(globals pre)(strlit "ev"))in Ke.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(classic(YmV head))as[Done|Open].
{ exfalso;destruct(Stop head pre Head Prefix On Late Done)as((ev0&rec0&_&Cur0&Tag) & ->).
assert(LowC:1<=clock head)by(change(2<=clock head)in Late;lia).
destruct(Yj2G input ctxt s0 k head(0+1)rec0 D U P Head LowC Cur0)as(Lo&Up).
destruct(YZZ start fin rec0 C Fin(eq_trans Kc Cur0))as(kd&Kd&Nk).
unfold Yj in Kd,Tag;rewrite Hi in Kd by(change(w2n Yy)with scratchStart;rewrite Yo by lia;lia).
change(memory head(rec0+n2w 16)%w=panSem.Word kd)in Kd;rewrite Tag in Kd;injection Kd as<-;apply Nk;reflexivity. }
destruct(Live head pre Head Prefix On Late Open)as(Bank& (_&Full)).
pose proof Bank as Bank0.
destruct Bank as(child&rec&tail&root&stack&Ex&N&Ch&Lc&Pk&PB&fp&Fm&Buf).
pose proof(proj1 Ex)as(Ev&Cur&_).
pose proof(YcS _ _ _ Ex)as Rlo.
pose proof(proj1(YaM _ _ _ N))as Geo.
pose proof(proj1 Geo)as Fc;pose proof(proj1(proj2 Geo))as Gap.
pose proof Fc as(FcLo&FcHi&_);change(w2n child+280<=2965299200)in FcHi.
assert(CurF:FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Kc;exact Cur).
assert(ActF:YE fin child)by(unfold YE;rewrite Ke;exact Ev).
destruct(YZZ start fin rec C Fin CurF)as(kd&Kd&Nk).
assert(KdP:Yj pre rec 16=panSem.Word kd).
{ unfold Yj in Kd|-*;rewrite<-Kd;symmetry;apply Hi;change(w2n Yy)with scratchStart;rewrite Yo by lia;lia. }
assert(K:Yj pre rec 16<>panSem.Word(n2w 0))by(rewrite KdP;intros Z;apply Nk;injection Z as Z;exact Z).
destruct(Yg6i pre child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &_&_&_&_&_&G0&_&Fp&Gp0&Gp1&Sc&_).
assert(Chain:YaI pre child rec((parent,prev)::rest))by exact(conj Ev(conj Cur Ch)).
destruct(Full _ _ _ Chain)as((l& (_& (PackC&Tail&_) &_)) &_).
pose proof(Tail parent prev(or_introl eq_refl))as PackP.
destruct PackC as(tab&keys&nodes&ord&tcap&size&stride&P136&Ready&Order&_&Rord&_).
destruct(YkhO pre child tab keys nodes ord tcap size stride Ready Order ltac:(lia))as(count&P24&Small).
assert(Tabs:scratchStart<=w2n tab/\w2n tab+88<=w2n child)by(destruct Order as(O1&O2&O3&O4&O5);lia).
destruct Tabs as(T0&T1).
assert(RecTab:w2n rec<=w2n tab)by(destruct Order as(O1&O2&O3&O4&O5);lia).
pose proof(YkhG pre parent prev child tab PackP Fp Fc Gp0 T0 T1)as OwnP.
pose proof(path_mapped _ _ _ _ M Fin)as Mf.
assert(Par:Yj fin rec 0=panSem.Word parent).
{ unfold Yj in G0|-*;rewrite Hi;[exact G0|change(w2n Yy)with scratchStart;rewrite Yo by lia;lia]. }
pose proof(QAZ.YieL fin u _(proj1 Mf)Vu(proj1 QAZ.YieM))as Lu.
destruct(Ykha fin u rec kd child parent Par CurF Kd ActF Lu)as(Flag&Kid&ActU&sn&m&v&ww&Psn&Fsn&Ks&Pre&Skip&Eq).
pose proof(f_equal(@memory 64 _)Eq)as Mu;change(memory u=memory m)in Mu.
pose proof(f_equal(@memory 64 _)Fsn)as Msn;change(memory sn=memory fin)in Msn.
pose proof(Yaa _ _ _ _ Psn)as Stage.
pose proof(path_mapped _ _ _ _ Mf Stage)as Mrs.
destruct(YgMb input ctxt s0 k 1 fin child D Heads Fin ltac:(lia)ActF)as(Rows&Data).
pose proof(YVv fin sn child(f_equal(@memory _ _)Fsn)(f_equal(@memaddrs _ _)Fsn)(f_equal(@be _ _)Fsn)Rows)as Seed.
assert(FlagS:Yj sn child 160=panSem.Word(n2w 0)).
{ destruct(classic(kd=n2w 2))as[Two|Other];[|rewrite<-(Skip Other);unfold Yj in Flag|-*;rewrite<-Mu;exact Flag].
destruct(classic(Yj sn child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact Z|exfalso].
assert(Kn:Ya sn(strlit "kind")(n2w 2)).
{ destruct(Yj fin rec 40)as[pm]eqn:P40;rewrite Two in Kd;exact(proj1(Yiej fin sn rec(n2w 2)pm CurF Kd P40 Psn)). }
apply NZ;unfold Yj in NZ,Flag|-*;rewrite Mu in Flag.
rewrite(proj2(YgMc fin sn m child Mrs Fsn Kn Ks NZ Seed Data Pre)(child+n2w 160)%w)in Flag;[exact Flag|].
change(w2n Yy)with scratchStart;rewrite Yo by lia;lia. }
destruct(YdCv _ site Ci Route)as(mid&ep&_&Mid&Epi&End).
assert(Same:Yl fin=Yl pre).
{ change(Yl mid=Yl pre)in Mid;rewrite Fs,End,<-Mid;apply(Yhzz mid ep child).
- change(code(Yl mid)=Yi);rewrite Mid;exact Ci.
- unfold YE;rewrite(f_equal(@globals 64 _)Mid:globals mid=globals pre);exact Ev.
- unfold Yj in FlagS|-*;rewrite(f_equal(@memory 64 _)Mid:memory mid=memory pre),<-Hi,<-Msn;[exact FlagS|].
change(w2n Yy)with scratchStart;rewrite Yo by lia;lia.
- exact Epi. }
pose proof(f_equal(@memory 64 _)Same)as Mfp;change(memory fin=memory pre)in Mfp.
pose proof(f_equal(@globals 64 _)Same)as Gfp;change(globals fin=globals pre)in Gfp.
  assert(Keep:(forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory m a=memory pre a) /\memory m(child+n2w 136)%w=memory pre(child+n2w 136)%w).
{ destruct(classic(kd=n2w 2))as[Two|Other].
2:{ rewrite(Skip Other),Msn,Mfp;split;reflexivity. }
assert(Kn:Ya sn(strlit "kind")(n2w 2)).
{ destruct(Yj fin rec 40)as[pm]eqn:P40;rewrite Two in Kd;exact(proj1(Yiej fin sn rec(n2w 2)pm CurF Kd P40 Psn)). }
rewrite<-Mfp,<-Msn;split.
- exact(proj1(proj2(Clean fin sn m child rec Fin ActF CurF Stage Fsn Ks Kn FlagS Seed Pre(N.le_0_l _)))).
- exact(YkhD input ctxt s0 k 0 136 eq_refl D U P Facts fin sn m child rec Fin ActF CurF Stage Fsn Ks Kn FlagS Seed Pre(N.le_0_l _)). }
destruct Keep as(Keep&Keep136).
destruct(YiIh fin sn m Mf Fsn Pre)as(_&Grow).
assert(Alloc:YaK sourceBase(globals u)).
{ apply(Yieh m u v ww _ Eq),Grow;rewrite Gfp;destruct Ready as(ks&ns&od&pos&next&rt&tg&c&_&_&_&_&_&_&_&_&_&_&_&_&_&A&_);exact A. }
destruct Alloc as(hp&Ptr&_&Lim).
pose proof Fp as(_&FpHi&_);change(w2n parent+280<=2965299200)in FpHi.
assert(OwnU:Yje u parent(YkhF parent child tab)).
{ apply(Ykhb pre u parent _);[| |exact FpHi|exact OwnP].
- intros a A0 A1(lg&Lg&La);rewrite Mu;apply Keep;[|right];destruct PackP as(tp&kp&np&op&cp&zp&dp&_&_&Op&_&Gpp&Low&_);pose proof(Low lg Lg);destruct Op as(Q1&Q2&Q3&Q4&Q5);lia.
- unfold Yj;rewrite Mu;apply Keep;rewrite Yo by lia;lia. }
pose proof(path_mapped _ _ _ _ Mf Vu)as Muu.
destruct(Ykhc u en parent child tab count hp Muu ActU Kid OwnU Ptr Lim Fp Fc ltac:(lia)T0 T1)as(Src&Cell).
- unfold Yj in P136|-*;rewrite Mu,Keep136;exact P136.
- unfold Yj in P24|-*;rewrite Mu,Keep;[exact P24|rewrite Yo by lia;lia|left;rewrite Yo by lia;lia].
- exact Ven.
- pose proof(Few head pre Head Open Prefix On Later child rec _ Chain)as Total.
change(QdeI.YHR pre child+(QdeI.YHR pre parent+QdeI.Y3z pre rest)<=few)in Total.
assert(Kchild:QdeI.YHR pre child=w2n count)by(unfold QdeI.YHR;rewrite P136,P24;reflexivity).
assert(PackU:YCZ u parent prev).
{ destruct(exact_site _ _ Route)as(ep0&Es);subst site.
destruct(evaluate(Qcw.finish_body,fin))as[rr zz]eqn:Run.
pose proof(Ya7 _ _ _ _ _ _ _ _ Fin Top Run)as Endc.
pose proof(proj2(Price head pre Head Prefix On Late Bank0)child rec parent prev rest Chain ep0 fin rr zz Route Edge Run ltac:(lia))as ReadyP.
exact(Yfg _ _ _(Yj4e fin u parent prev ReadyP Lu)). }
destruct(Qdeh.YlNj u child parent prev Muu Fp ltac:(lia)Sc Gp1 ActU Kid PackU en Ven)as(dst&k1&n1&o1&c1&z1&d1&Dst&Orig&Rd&Pd&Pc).
destruct PackP as(tp&kp&np&op&cp&zp&dp&Tp&_&Op&_&Gpp&_).
assert(TpLow:w2n prev<=w2n tp/\w2n tp+88<=w2n parent)by(destruct Op as(Q1&Q2&Q3&Q4&Q5);lia).
assert(Up:Yj u parent 136=Yj pre parent 136)by(unfold Yj;rewrite Mu;apply Keep;[rewrite Yo by lia;lia|right;rewrite Yo by lia;lia]).
rewrite Up,Tp in Pd;injection Pd as<-.
assert(Ut:Yj u tp 24=Yj pre tp 24)by(unfold Yj;rewrite Mu;apply Keep;[rewrite Yo by lia;lia|right;rewrite Yo by lia;lia]).
destruct(Yj en tp 24)as[pos]eqn:Pos.
assert(Kparent:QdeI.YHR pre parent=w2n pos)by(unfold QdeI.YHR;rewrite Tp,<-Ut,<-Pc;reflexivity).
exists tab,count,tp,pos,k1,n1,o1,c1,z1,d1.
refine(conj Src(conj Cell(conj Dst(conj Orig(conj Rd(conj Pos _))))));lia.
Qed.
End Qdei.
Module Qdej.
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
Import Qxk Qbgj Qzw QbjF Qat Qcw Qao Qa3 QY Qbs Qt4 Qlf QvH QHn Qab QT QJ QcQP QN.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import QT QJ QcQQ QN QaT.
Import words alignment.
Import QcQP QT Qcw Qao QJ QY QN Qbs.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import QdU QbO Qbb Qiq QN QT QJ QaN Qc4 QY QaX Qaw QgU QaJ QbX Qab Qau Qfq Qa7.
Import Qha ProtectedGlobal.
Import Qao QaT Qaf.
Import panSem.
Import Qat QT QQb QJ Qab QN QaT QnN Qao QcQ Qa7 Qau QbaB QY Qaw.
Import panProps.
Import QcQP QcQQ QbLn Qiq Qbgh QbXK Qbsc Qbgj Qt4 Qat QT Q73 Qcw Qao QJ Qab QcWq QN Qa3 Qbs QY QjZ Qcou Qcos.
Import SiteTracker QbRE Qxk.
Import Qcos QaP Qao QRs QE7 QeN Qr6 Qab.
Import QPR QiV Qzs Qt4 QdKo QbF Qa5 QaR QaI Qbr.
Import QdKs QcO Qdq Qfe Qgr QuL QN QT QJ Qcs Qaf QY QbJ QcH Qaw QdKq Qb6 Qfg Qi6 QuC QbV SiteTracker FrameIterationWork.
Import QtJ QdLZ QbO.
Import Qkr IRBackCapBuilderShift QcL.
Open Scope N_scope.
Import Qdeg Qdei Qdec Qded.
Import panSem.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem YlNl C:96<=C ->YlNh C YR(Yh guestFn_htab_union_into)YlNf.
Proof.
intro Rate;refine(YlNi C 3 _ _ _ _).
refine(Ybn _ _ _(Yae _ _ Ykjh(Yae _ _ Ygi(Yae _ _ YkhH(Yae _ _ YcE(Yae _ _ YeR YlNd)))))).
intros input ctxt s0 k(Price&D&Open&Facts& (Meter&_) &Tallies) (result&last&Top&_&Ztime)s At en Inside Men Hen.
unfold start_setup in D;unfold Ye7 in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M&Sites&_).
pose proof(Yab _ _ _ D)as Bs.
destruct(Ygb(set_clock k s0)M Bs(Ygc _(proj1 M)Sites))as(U&P).
set(start:=set_clock k s0)in*.
destruct(Ycn _ _ _ U P)as(U1&P1).
destruct(Ycn _ _ _ U1 P1)as(U2&P2).
pose proof Meter as(Tr&Hist).
destruct(Hist 0 U1 P1)as((_&Inn) &Above0).
destruct(Hist 1 U2 P2)as(_&Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_&Setters&Auth&_).
assert(Roots1:YQc start(0+1))by(intros q Late R;exact(YHZ input ctxt s0 k(0+1)D(Yiv _ _ Setters) (proj1(YmU start 0(0+1)ltac:(lia)Auth)) (Tr _ U1 P1)U1 P1 q ltac:(lia)R)).
assert(Roots2:YQc start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(Yj3O input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(Yj3F input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:Ykhd start).
{ intros head pre Hd Px On Late Op.
pose proof(Yay _ _ _ _(Qcs.Yck head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&Live&_&Keep&Active&_).
destruct(Keep pre Px On Late)as(His&_).
destruct(Active pre His On Late)as((Bank&_) & (Pack&_) &_);exact(conj Bank Pack). }
assert(St:Ykhe start).
{ intros head pre Hd Px On Late Dn;exact(Yj3M input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(Ykhu s en(YJ _ _(proj1 M:code(set_clock k s0)=Yi)_ _ At)Inside)as(fin&u&Fin&Vu&Ven).
pose proof(reached_trans _ _ _ _ _ _ At Fin)as LF.
destruct(evaluate(Qcw.finish_body,fin))as[rr zz]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(Yay _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
destruct(YlNk input ctxt s0 k fin u en YlNZ D Heads1(Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top(N.le_trans 2 3 _ ltac:(lia)Ztime))))Facts0 Clean0 U1 P1 Lv St LF Late Vu Ven)as(src&count&dst&pos&keys&nodes&ord&cap&size&stride&Src&Cell&Dst&Origin&Ready&Pos&Small).
{ intros head pre Hd Op Px On Lt;exact(Tallies head pre Hd Op Px On ltac:(lia)). }
exact(YlNg C en dst keys nodes ord cap size stride src count pos Rate Men Dst Origin Ready Src Cell Pos Small).
Qed.
End Qdej.
Module Qdek.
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
Import Qc6 QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import Qq0 Qii QdJL Qxu.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdc8 QdcC QdcD.
Import list.
Import extra.
Import alist finite_map.
Import QU.
Local Opaque evaluate Yi guestAst source_work.
  Local Abbreviation top:=(0,2^64-1).
Definition wide_args:list rng:=[top;top;top;(0,1024);top].
Definition min_state:state2:=List.fold_left(take trial_text) [Row 10 "min" [(32,32);top]] (Qa5U.YLE,[]).
Definition modexp_rows(T:rows_fun):rows_fun:=fun f args=>if andb(YeA f(strlit "buffer_read")) (fits args wide_args)then Some(wide_read,top)else if YeA f(strlit "min")then known(fst min_state) (snd min_state)f args else T f args.
Definition modexp_quote:=trace lean_rate(modexp_rows digits)no_loops 100[] (Yh guestFn_pre_modexp).
Definition modexp_short:N:=Eval vm_compute in match modexp_quote with Some n=>n|None=>0 end.
Print modexp_short.
Lemma modexp_checked:modexp_quote=Some modexp_short.
Proof. vm_cast_no_check(eq_refl(Some modexp_short)). Qed.
Lemma wide_size {F} (s:state 64 F)vs ps body sh:FLOOKUP Yi(strlit "buffer_read")=Some(ps,(body,sh)) ->locals s=FEMPTY|++ZIP(map fst ps,vs) ->List.map snd ps=List.map(shape_of(a:=64))vs ->List.Forall2 ranged wide_args vs ->body=Yh guestFn_buffer_read/\exists sz,Ya s(strlit "size")sz/\w2n sz<=1024.
Proof.
intros D Loc Sh Rg;rewrite YlIr in D.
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
- injection Q as<-;apply andb_true_iff in Hit as(Nm&Ft);pose proof(YkeN _ _ Nm)as ->.
intros ps body sh D s vs At M Loc Sh Rg r t k E Nt W.
destruct(wide_size s vs ps body sh D Loc Sh(fits_sound _ _ _ Ft Rg))as(-> &sz&Sz&Le).
split;[exact(YlIO s sz M Sz Le r t k E Nt W)|intros v _;apply top_all].
- clear Hit;destruct(YeA f(strlit "min"));[|exact(Th f args out Q)].
refine(fine_rows root start(known(fst min_state) (snd min_state))_ f args out Q).
assert(G:good F min_state).
{ unfold min_state;apply(plan_good F trial_text(trial_text_ok F));split;[exact(@Qa5U.YarW F)|constructor]. }
exact(known_ok F _ _(proj1 G) (proj2 G)).
Qed.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)Yfe.
Theorem modexp_short_holds:Ycq lean_rate root start(strlit "pre_modexp",([],modexp_short)).
Proof.
refine(row_from root start _ _ _ decl_modexp _);intros s Re M H.
exact(trace_ok lean_rate(modexp_rows digits)no_loops root start(modexp_rows_hold root start digits(digits_hold root start Given)) (no_loops_hold root start)100%nat _[]_ s modexp_checked Re M H(knows_none F s)).
Qed.
End Prices.
End Qdek.
Module Qdel.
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
Import QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import Qq0 Qii QdJL Qxu.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QdcD.
Import list.
Import extra.
Import alist finite_map.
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
Hypothesis Given:List.Forall(Ya9 root start)Yfe.
Theorem blake_short_holds:Ycq lean_rate root start(strlit "pre_blake2f",([],blake_short)).
Proof.
refine(row_from root start _ _ _ decl_blake _);intros s Re M H.
exact(trace_ok lean_rate base_rows no_loops root start(base_hold root start Given) (no_loops_hold root start)100%nat _[]_ s blake_checked Re M H(knows_none F s)).
Qed.
End Prices.
End Qdel.
Module Qdem.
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
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork QbQ Qv2 Qa3 Qe7.
Import Qgr QaR Qb5 QbY.
Import Qc6 QJ.
Import Qfc FrameIterationWork Qbe.
Import QiX QdW Qf5 QcL.
Import words.
Import Qq0 Qii QdJL Qa6g Qa6p Qxu QdXn QdXq.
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
Import QaA QbY Qap QT QN QQ Qbu.
Open Scope N_scope.
Import Qb5 Qbe QJ QqT Qa6g QTe Qa2u QaN QbQ Qa6o Qa6p QU QHK QdW Qfc QsF Qdc7 QdcD.
Import list.
Import extra.
Import alist finite_map.
Local Opaque evaluate Yi source_work.
  Local Abbreviation few_check_price:=QdcH.YlJE.
Local Abbreviation few_check_work:=QdcH.YlJI.
Definition zero_row:row:=(strlit "memzero",([(0,2^64-1);(0,32)],(36+65*(32/8+7),(0,2^64-1)))).
Lemma zero_row_fine F:row_fine F zero_row.
Proof.
intros ps body sh D s vs M Loc Sh Rg;unfold zero_row in D,Rg|-*;cbn[fst snd]in D,Rg|-*;rewrite YlI3 in D.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>p|None=>ps end)D:_=ps)as E1.
pose proof(f_equal(fun o=>match o with Some(p,(b,_))=>b|None=>body end)D:Yh guestFn_memzero=body)as E2.
rewrite<-E1 in Loc,Sh;rewrite<-E2;clear D E1 E2.
pose proof(List.Forall2_length Rg)as Ln;destruct vs as[|v0[|v1[|v2 vs]]];try discriminate Ln.
inversion_clear Rg as[|? ? ? ? _ R1];inversion_clear R1 as[|? ? ? ? R2 _].
assert(W:exists sz,v1=ValWord sz).
{ pose proof(f_equal(fun l=>List.nth 1 l panLang.One)Sh)as Q;cbn in Q;destruct v1 as[[w]| |];[eexists;reflexivity|discriminate Q|discriminate Q]. }
destruct W as(sz& ->);destruct R2 as(_&Le);cbn[snd]in Le.
intros r t k E Nt W;split;[|intros v _;apply top_all].
refine(N.le_trans _ _ _(Yhvf s sz M _ _ r t k E Nt W) (short_scan 36 65 _ _ Le)).
- unfold Ya;rewrite Loc;cbn[map ZIP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- change wrap with 18446744073709551616;lia.
Qed.
Definition post_quote:=option_map rc(body_price YAd[zero_row]100 YJW[]).
Definition tight_post:N:=Eval vm_compute in match post_quote with Some n=>n|None=>0 end.
Print tight_post.
Lemma post_checked:match body_price YAd[zero_row]100 YJW[]with Some o=>rc o=?tight_post|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Import QdXp.
Local Opaque YZr YlC7 body_price price YAd YaN.
Lemma tight_post_work {F}:@Yb9 F YF YJW tight_post.
Proof. intros s r t k M;exact(body_from_known YAd[zero_row]100 YJW[]tight_post s(@Y2i F) (List.Forall_cons _(zero_row_fine F) (List.Forall_nil _))post_checked M(knows_none F s)r t k). Qed.
Definition tight_wrapper_price:N:=YMD+YF Yxz+few_check_price+tight_post.
Eval vm_compute in tight_wrapper_price.
Theorem tight_wrapper_work {F} root(start s:state 64 F):reached root start YmG s ->mapped s ->YlBi s ->Ybr s YmG tight_wrapper_price.
Proof.
intros R M Inputs r t k E NT W.
set(suffix:=YF Yxz+(few_check_price+tight_post)).
assert(Suffix:forall u,caller_path Y9j Yxz u YmG s ->mapped u ->Ybr u Yxz suffix).
{ intros u Path Mu.
pose proof(YPy _ _ _ _ _ Path _ _ R)as Bind.
destruct(Inputs u Path)as(charge&paid&Values&Meter&Guard).
destruct Values as(ev&bal&q&rem&C&Ev&G&QR&Fit&Cap).
change(Ybr u(DecCall(strlit "res")One(strlit "bn254_pairing_check")Yb3w YJW) (YF Yxz+(few_check_price+tight_post))).
apply(Yb56 _ _ _ _ _ few_check_price tight_post _ Mu).
- intros body ls rt Entry.
destruct(YlBg _ _ _ _ _ _ _ _ _ _ C Ev G QR Fit Cap Meter Guard Entry)as(-> &Count&Bound).
exact(few_check_work _ q(Mu:mapped(set_locals ls(dec_clock u)))Count Bound).
- exact tight_post_work. }
pose proof(Yb3c _ _ _ _ YMD suffix s r t k checker_cut(@YeF F _ Y2i _ _ prefix_price)ltac:(unfold suffix,YMD,few_check_price;lia)Suffix M E NT W).
unfold tight_wrapper_price,suffix in*;lia.
Qed.
Theorem tight_pairs_work {F} root(start s:state 64 F):reached root start YmG s ->mapped s ->QdXn.frame_values s ->Ybr s YmG tight_wrapper_price.
Proof. intros R M V;exact(tight_wrapper_work root start s R M(QdXn.YlBo s M V)). Qed.
  Theorem tight_pair_holds {F} (root:prog 64) (start:state 64 F):(forall s,reached root start YmG s ->mapped s ->QdXn.frame_values s) ->Ycq lean_rate root start(strlit "pre_alt_bn128_pairing_check",([],tight_wrapper_price)).
Proof.
intro V;refine(row_from root start _ _ _ pair_decl _);intros s Re M H.
exact(YBm lean_rate s _ _ pair_floor M H(tight_pairs_work root start s Re M(V s Re M))).
Qed.
End Qdem.
Module Qden.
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
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QlF QaR QbY.
Import QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import Qq0 Qii QdJL Qa6g Qa6p QdMG Qxu QdXn.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work.
  Definition few_row:YbU:=(strlit "pre_alt_bn128_pairing_check",([],Qdem.tight_wrapper_price)).
Import QdcJ.
Definition rates:=few_row::(strlit "pre_modexp",([],Qdek.modexp_short))::(strlit "pre_blake2f",([],Qdel.blake_short))::grown_rows.
Definition leaf_price(p:prog 64):=walk lean_rate base_rows no_loops rates 200[]p.
Definition atom p:option outs:=match leaf_price p with Some n=>Some(if ends p then None else Some n,n)|None=>None end.
Fixpoint choose(p:prog 64):option outs:=match p with|Seq a b=>lift2 YlJN(choose a) (choose b) |If _ a b=>option_map(YlJK(YF p)) (lift2 YlJM(choose a) (choose b)) |_=>atom p end.
Definition quote:=option_map worst(choose run_body).
Definition few_pre:=Eval vm_compute in match quote with Some n=>n|None=>0 end.
Print few_pre.
Lemma checked:quote=Some few_pre.
Proof. vm_cast_no_check(eq_refl(Some few_pre)). Qed.
Local Opaque tier walk base_rows curves digits.
Section Prices.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)Yfe.
Definition pairs_funded:Prop:=blue_funded root start/\ forall s,reached root start YmG s ->mapped s ->frame_values s.
Lemma atom_ok:List.Forall(Ycq lean_rate root start)rates ->forall p o,atom p=Some o ->YMM lean_rate root start p o.
Proof.
intros Rows p o;unfold atom;destruct(leaf_price p)as[n|]eqn:Q;[|discriminate];intro E;injection E as<-.
assert(P:YbF lean_rate root start p n).
{ intros s Re M H;refine(walk_ok lean_rate base_rows no_loops rates root start(base_hold root start Given) (no_loops_hold root start)Rows 200 p[]n s Q Re M H _).
intros x a u Bad;discriminate Bad. }
destruct(ends p)eqn:L;[exact(YlJT lean_rate root start p n L P)|exact(YlJS lean_rate root start p n P)].
Qed.
Lemma choose_ok:List.Forall(Ycq lean_rate root start)rates ->forall p o,choose p=Some o ->YMM lean_rate root start p o.
Proof.
intro Rows;fix rec 1;intros p o Q;destruct p;try exact(atom_ok Rows _ _ Q);cbn[choose]in Q.
- destruct(choose p1)as[a|]eqn:Qa;[|discriminate Q];destruct(choose p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlJU lean_rate _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
- destruct(choose p1)as[a|]eqn:Qa;[|discriminate Q];destruct(choose p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as<-;exact(YlJY lean_rate _ _ _ _ _ _ _(rec _ _ Qa) (rec _ _ Qb)).
Qed.
Theorem few_precompile_paid:pairs_funded ->YbF lean_rate root start run_body few_pre.
Proof.
intros[B V];pose proof checked as Q;unfold quote in Q;destruct(choose run_body)as[o|]eqn:E;[|discriminate Q].
injection Q as Q;rewrite<-Q;refine(YlJR lean_rate root start _ _(choose_ok _ _ _ E)).
unfold rates;constructor;[exact(Qdem.tight_pair_holds root start V)|].
constructor;[exact(Qdek.modexp_short_holds root start Given)|].
constructor;[exact(Qdel.blake_short_holds root start Given)|].
exact(grown_hold root start Given B).
Qed.
End Prices.
Print few_pre.
End Qden.
Module Qdeo.
Import Qtt Qpr Ql6 Qpp.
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
Import Qat FrameIterationWork Qa5 QaR QaI QJ QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qh0 Qbr QT QoM Qpn QpN QsI QjP Qjg.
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
Import QbF QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qat.
Import FrameIterationWork.
Import Qa5 QkI QgA QfJ QmF Qa3 Qbr QaR Qkn Qh0.
Import QT Qjd Qjt QoS Qng Qo6 QbO QaI QnL QjS Qob QJ Qab Qoj QqA QN Qht QG.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq.
Import panSem.
Import Qwq QuC Qfg Qm6 QcK Qmm QcN QcO.
Import FrameIterationWork.
Import Qxc Qyd.
Open Scope N_scope.
Import Qx6 Qjl.
Import Qet Qa3 SiteTracker QCL QU2 IRBackCapBuilderShift.
Import QdYC QdYD QdYE QdYK QdYN QdYS.
Local Opaque evaluate Yi guestAst evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition done_pairs:Prop:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->Qden.pairs_funded YR s).
Theorem done_pairs_hold:done_pairs.
Proof.
refine(Ybn _ _ _(Yae _ _(Yae _ _ QdZP.YlDs QdYh.done_pairs_hold)Qx8.done_pairs_hold)).
intros input ctxt s0 k[[A B]P]s t At Run;split;[exact(conj(A s t At Run)(B s t At Run))|exact(P s t At Run)].
Qed.
End Qdeo.
Module QH1.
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
Import QiX QcL Qf5 Qxu.
Open Scope N_scope.
Local Opaque walk known Yb8 Yfb.
Import Qcn Qc6.
Definition cleanup_bound rate price:=covered_starts(fun _ _ s0 k=>forall s t j,reached QG.entry_call(set_clock k s0)YR s ->evaluate(YR,s)=(None,t) ->mapped s ->has_heap s ->YbE s t j ->j+rate*room t<=price+rate*room s).
End QH1.
Module Q7I.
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
Import QLq QfM QMO QdUJ QdUS QH1 QdUN QdUU QOv.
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
End Q7I.
Module Q7C.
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
Import Qgr QaR QbY.
Open Scope N_scope.
Import QJ.
Import QkB Qki Qfc FrameIterationWork.
Import QiX QdW Qf5 QcL.
Import words.
Import QGX QJl Qxu.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import Qq0 QHt.
Definition live_ranges:list rng:=[(0,31);(32,47);(48,48);(50,58);(61,62);(64,83);(86,95);(96,159);(160,164);(165,239);(243,243);(246,249);(251,253);(254,254);(256,2^64-1)].
Definition quick_price:N:=Eval vm_compute in match YiY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges with Some n=>n|None=>0 end.
Print quick_price.
Lemma checked:Yei(YiY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true.
Proof. vm_compute;reflexivity. Qed.
End Q7C.
Module Q7J.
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
Import QcN QcO Qgr QaR QbY.
Open Scope N_scope.
Import QJ.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QiX QpF QdW Qf5 QcL.
Import words.
Import QGX QJl QcN QcO QtG QdNj Quh Qxu.
Local Opaque evaluate Yi guestAst evaluate_decls YiY Yb8 walk.
Import QGD.
Import Qq0 QHt.
Local Opaque grow YiY Yb8 known Yff.
Import QNz.
Lemma leaf_given {F} root(start:state 64 F):Ya9 root start(strlit "ws_account_leaf",leaf_fee).
Proof.
assert(G:List.Forall(Ya9 root start)trie_given).
{ constructor;[refine(Yeq _ _ "trie_lookup" _ _ _(YdP _ _ _ _(trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
intros ps p sh D.
exact(Y6D root start trie_given(YFW trie_given)(strlit "ws_account_leaf") (YPo root start trie_given G)_ ps p sh leaf_fee D leaf_checked).
Qed.
Lemma ws_decl:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_ws_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ws_entry {F} root(start:state 64 F):List.Forall(Ya9 root start)extras ->Ycq lean_rate root start(strlit "ws_get_account_optional",([top],fast_price)).
Proof.
intros G ps body sh D s vs R M H _ _ _.
assert(E:body=Yh guestFn_ws_get_account_optional)by exact(f_equal body_of(eq_trans(eq_sym D)ws_decl)). subst body.
exact(grow_ok lean_rate _ _ root start(Yi1 root start fast_extras(fast_rows root start)) (YjR root start)100%nat _[]_ s fast_checked R M H(knows_none F s)).
Qed.
Import Q7C QdUS.
Theorem quick_given quick_price(checked:Yei(YiY account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges)quick_price=true):YjJ Yfe ->covered_starts(fun _ _ s0 k=>read_split QG.entry_call(set_clock k s0)lean_rate quick_price).
Proof.
intro G;refine(Ybn _ _ _(Yae _ _ G(Yae _ _ Ywz QdZQ.done_pairs_hold)));intros input ctxt s0 k(H&Site&Ready)s t j At M Heap E W.
assert(Gm:List.Forall(Ya9 YR s)extras).
{ unfold extras;apply List.Forall_app;split.
- constructor;[refine(Yeq _ _ "destroy_storage" _ _ _(Site s At));vm_compute;reflexivity|exact(List.Forall_inv_tail(H s At))].
- constructor;[refine(Yeq _ _ "calculate_blob_gas_price" _ _ _(YdP _ _ _ _(QdUh.sharp_blob_price _)));vm_compute;reflexivity|constructor;[apply leaf_given|constructor]]. }
refine(proj2(YkkP YR s account_rates lean_rate extras[84;85;240;245;241;242;244;250;255;49;63;59;60]live_ranges quick_price Gm _(YeG _ _ checked)s t j(reached_root _ _)M Heap E W)).
unfold account_rates;apply Ynw;[exact(Yi1 _ _ _ Gm)|apply YjR|].
constructor;[exact(ws_entry _ _ Gm)|].
exact(List.Forall_cons _(pre_entry _ _ _(run_precompile_paid _ _(H s At) (Ready s t At E))) (List.Forall_nil _)).
Qed.
End Q7J.
Module QSo.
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
Import QdW Qf5 QcL QJl Qxu Qq0 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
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
Import QI3 Qfg QOK Qxu.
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
End QSo.
Module Q7D.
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
Import Qc6 QdW Qf5 QcL QJl Qn9 QdNj Qxu Qq0 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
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
Import Qsk Qtw Qn9 QI3 QNJ Qfg QOK Qxu.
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
End Q7D.
Module QLS.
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
Import QyC QBj QIR QdW QDA Qf5 QcL QcX QDP QGX QJl Qxu Qq0 QHt.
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
Import QtJ QGY QI3 Qfg Quy QfM Qu1 Qu4 QOK QPB Qxu Q7B QyC Q7J QIR.
Import QHt QyC QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition tab_names:=List.map(fun f=>(strlit f,tops f))["htab_new_node";"htab_new_internal";"htab_new_leaf";"htab_set";"jset";"set_account";"mark_account_created";"record_pre_state_read";"warm_address";"warm_after_charge";"warm_storage_key";"get_code";"set_transient_storage"].
Definition late_names:=List.map(fun f=>(strlit f,tops f))["compute_contract_address";"get_pre_state_account_optional";"get_account_optional";"get_account";"is_account_alive";"op_selfbalance";"op_balance";"ext_code_of";"calculate_delegation_cost";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"destroy_storage";"destroy_account";"modify_state_commit";"ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"decode_witness_to_mpt";"ws_storage_trie";"ws_get_storage";"get_storage";"get_storage_original";"set_storage";"op_sload";"op_sstore"].
Definition decode_fee_of:=match QfM.Ybu Qddx.hot_layers(strlit "_decode_witness_node")with Some n=>n|None=>0 end.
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
Hypothesis Hot:Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers).
Lemma decode_holds:Ycq lean_rate root start decode_row.
Proof.
intros ps body sh D s vs Site M H _ _ _.
change(FLOOKUP Yi(strlit "_decode_witness_node")=Some(ps,(body,sh)))in D.
assert(Q:QfM.Ybu Qddx.hot_layers(strlit "_decode_witness_node")=Some decode_fee)by(vm_compute;reflexivity).
pose proof(Hot _ _ _ _ _ D Q)as P.
assert(B:QcL.floor_ok body=true)by(vm_compute in D;injection D as _<- _;vm_compute;reflexivity).
exact(QyC.hot_rate_lift root start body _ B P s Site M H).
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
End QLS.
Module Qdep.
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
Import Qg1 QaA Qap QN QT QQ QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qc6 Qyh QJ QyV QfM.
Import QkB Qki Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QcL.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QQ Qap QaA Qa6 QuP Qbd QbY QaF Qab.
Import QbU Qrh Quy Qu1 Qu4.
Import Qcn Qc6 QdW Qf5 QcL QGX QJl Qxu Qq0 QHt.
Import QNz.
Import panSem.
Import panProps.
Import QT Qap QQ QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY Qap QT QN QdW Qfc Qo8 QJs QHK Qii QJi QQ Qf5 Qc6 QcL Qwz QJ.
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
Import Qkn QBJ Qxk QgG Qjv QT Qj5 QvN QaF Qer Qa5 QaP Qn2 QQ QdP QG5 QAZ QBo QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Qg1 Qfg QcU QN QaI Qap QaA.
Import QJ Qbd QbU FrameIterationWork Qcn Qlk.
Import QaR Qy7 Qgr Qwv Qa3 QkB Qki Qdu Qc6 QcL QfM Ql7.
Import QI3 Qfg Quy QfM Qu1 Qu4 QOK Qxu.
Import QHt QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D QLS.
Import Qap QaA QbY Qbd QgM Qlk QN QT QaR QfC QJ QdW Qii QnI Qln Qwv QkB Qgr Qrh QAz QQ Qki Qc6 QcL Qwz QiX Qf5 Qfc.
Import QaF FrameIterationWork Qcn Qab.
Import Ql7.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst evaluate_decls source_work fixed fixed_rows sharp_rows known Yb8 walk awalk op_rows op_loops Yff YgQ grow.
  Definition op_quick_price:=Eval vm_compute in 139+mid_flat.
Definition op_cleanup_price:=Eval vm_compute in 31+exit_flat.
Definition op_done_exit:=Eval vm_compute in 2+(1+N.max(select_flat+5)(28+exit_flat)).
Section Round.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu pre_new).
Hypothesis Hot:Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers).
Let skip:=[84;85;240;245].
Lemma op_ranges:List.forallb(fun v=>orb(listed skip v) (List.existsb(fun a=>insideb a v)paid_ranges))YkeF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma mid_alive(s:state 64 F)a:List.In a paid_ranges ->reached root start dispatcher s ->mapped s ->has_heap s ->knows s[(strlit "op",a)] ->YcR lean_rate s dispatcher mid_flat.
Proof.
intros Ia Site M H Kn.
destruct(YDW _ _ _ a(YeG _ _ mid_checked)Ia)as(j&Q&Le).
exact(YjG _ _ _ _ _(YkZd _ _ _ _ _ root start(op_rows_hold root start extras Given) (op_loops_hold root start) (paid_hold root start Given Pre Hot) (mid_hold root start Given Pre Hot)200%nat _ _ _ s Q Site M H Kn)Le).
Qed.
Theorem op_opcodes s t k:reached root start YR s ->mapped s ->has_heap s ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->has_heap t/\room t<=room s/\ (k+lean_rate*room t<=op_quick_price+lean_rate*room s \/(exists b j,List.In(w2n b)skip/\~YbE s t k/\YpW s t b j/\k<=139+j) \/YbE s t k).
Proof.
intros At M Heap Run W.
destruct(YeC _ s t None YLt M Heap Run eq_refl)as[Down Ht].
split;[exact Ht|split;[exact Down|]].
pose proof op_ranges as All.
destruct(classic(YbE s t k))as[Clean|NC];[right;right;exact Clean|].
destruct(YlL s t k(proj1 M)Run W)as[Clean|(pc&u&b&j' &Pc&Byte&Go&J' &Same&K)];[contradiction|].
set(at_call:=Ybg(YaX s)pc)in*;set(entry:=YaY at_call(w2w b))in*.
destruct(YgS at_call u _ j' (proj1 M)Byte Go J')as(z&j&J&Ends);fold entry in J,Ends.
assert(Cost:k<=139+j/\exists r,evaluate(dispatcher,entry)=(r,z) /\r<>Some TimeOut/\alive r=true/\(has_heap z ->room t<=room z)).
{ destruct Ends as[(rv&E&U&Kj)|(exn&h&E&Handler&H&Kj)].
- split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros _]]]].
change(room(Yl t)<=room z);rewrite Same,U;apply N.le_refl.
- assert(Mz:mapped z)by exact(YI _ _ _ _ E(M:mapped entry)).
pose proof(YDm YF 3 _ _ YI6(set_var(strlit "err")exn(set_locals(locals at_call)z))h(proj1 Mz)H)as Hq.
split;[lia|eexists;split;[exact E|split;[discriminate|split;[reflexivity|intros Hz]]]].
change(room(Yl t)<=room z);rewrite Same;exact(proj1(YeC _(set_var(strlit "err")exn(set_locals(locals at_call)z))u None YNq Mz Hz Handler eq_refl)). }
destruct Cost as(Cost&r&E&Nt&Rs&Low).
destruct(listed skip(w2n b))eqn:Open.
{ right;left;exists b,j;split.
- apply List.existsb_exists in Open as(v&In&Eq);apply N.eqb_eq in Eq;rewrite Eq;exact In.
- split;[exact NC|split;[exists pc;auto|exact Cost]]. }
left;pose proof(proj1(List.forallb_forall _ _)All(w2n b) (YkeG b))as Rg;cbv beta in Rg;rewrite Open in Rg;cbn[orb]in Rg.
apply List.existsb_exists in Rg as(a&Ia&Ha).
pose proof(Yka root start s t k pc(proj1 M)At Run W NC Pc)as Call.
pose proof(Yix root start at_call u _(proj1 M)Call Byte Go)as There.
assert(Kn:knows entry[(strlit "op",a)]).
{ intros y a0 v Ry Ly;cbn[rassoc]in Ry;destruct(YdD y(strlit "op"))as[->|];[|discriminate Ry];injection Ry as<-.
unfold entry,YaY in Ly;cbn[set_locals locals]in Ly;rewrite FLOOKUP_UPDATE in Ly;injection Ly as<-.
unfold ranged,ValWord;rewrite fcp_defs.w2n_w2w;exact(YRt a _ Ha). }
destruct(mid_alive entry a Ia There(M:mapped entry) (Heap:has_heap entry)Kn r z j E Nt J Rs)as[Paid Hz].
specialize(Low Hz);change(room entry)with(room s)in Paid.
pose proof(N.mul_le_mono_l _ _ lean_rate Low);change op_quick_price with(139+mid_flat);lia.
Qed.
End Round.
End Qdep.
Module Qdeq.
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
Import QyC QIR Qc6 QdW QDA Qf5 QcL QJl Qn9 QdNj Qxu Qq0 QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab QJQ.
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
Import Qsk Qtw Qn9 QtJ QI3 QNJ Qfg QfM QOK QPB Qxu Q7B QyC QIR.
Import QyC QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QQ QbQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd QSo Q0L Q0S Q2B.
Import QNz.
Import panSem.
Import panProps.
Import QT QQ QN QbQ QlH QbY QaA.
Import QuM Qp5 Qjf Qe7 Qb5 QJ Qe3 Qap QhC QaR Qo8 Qc6.
Import Classical.
Import QcL QDX QEu Qkr QmN QSo.
Import Q7D Q2K QLS.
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
Definition node_extra:N:=Eval vm_compute in(decode_fee+keep_fee+100-lean_rate*32).
Print node_extra.
Definition to_fee:=Eval vm_compute in 1000+memeq_fee+nodedb_fee+N.max znode node_extra.
Print to_fee.
Lemma pays_enough:decode_fee+keep_fee+100<=lean_rate*32+N.max znode node_extra.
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
Hypothesis Hot:Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers).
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
Lemma node_alive s:reached root start node_bind s ->mapped s ->has_heap s ->YcR lean_rate s node_bind(N.max znode node_extra+100).
Proof.
intros Site M H r t k E Nt W A;pose proof steps_fit as(_&_&S1&_);pose proof pays_enough as K1.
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
subst b;refine(YkZ1 _ _ _ _(QyC.hot_rate_lift root start body decode_fee _ _(set_locals ls(dec_clock s))_ M H)).
- rewrite Nb;exact(node_checks).
- refine(Hot _ _ _ _ _ D _);vm_compute;reflexivity.
- exact(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ s body ls rt En)). }
assert(Cheap:forall v,o=Some(panSem.Return v) ->zeroish v ->j<=N.max znode node_extra).
{ intros v ->Zv;subst b.
eapply N.le_trans;[|apply N.le_max_l].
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
split;[clear -Qk S1 X X2 K1;nia|exact Y2].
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
refine(YjG lean_rate s _ _ _(YEE lean_rate 0 s _ _ _ _ _ memeq_fee(1+(100+(20+(nodedb_fee+(1+(100+(N.max znode node_extra+100)))-lean_rate*0))))M H(fun body ls rt En=>low_call s _ _ body ls rt _(proj1 lows_checked)M En) (proj1(proj2 keep_floor))_ _)_).
- intros;lia.
- intros en Step Me He _;pose proof(reached_child _ _ _ _ _ _ Site Step)as Ren.
refine(Ykc lean_rate en _ _ _ _(small_alive en to_first(proj1 small_checked) (reached_child _ _ _ _ _ _ Ren(seq_left_run _ _ en))Me He)_).
intros u Eu Hu;pose proof(reached_child _ _ _ _ _ _ Ren(seq_right_run _ _ en u Eu))as Ru;pose proof(YI _ _ _ _ Eu Me)as Mu.
refine(YjG lean_rate u _ _ _(YEE lean_rate 0 u _ _ _ _ _ nodedb_fee(1+(100+(N.max znode node_extra+100)))Mu Hu(fun body ls rt En=>low_call u _ _ body ls rt _(proj2 lows_checked)Mu En) (proj2(proj2 keep_floor))_ _)_).
+intros;lia.
+intros e2 Step2 M2 H2 _;pose proof(reached_child _ _ _ _ _ _ Ru Step2)as R2.
refine(Ykc lean_rate e2 _ _ _ _(small_alive e2 to_second(proj2 small_checked) (reached_child _ _ _ _ _ _ R2(seq_left_run _ _ e2))M2 H2)_).
intros u2 E2 Hu2;exact(node_alive u2(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ e2 u2 E2)) (YI _ _ _ _ E2 M2)Hu2).
+clear -S1;lia.
- clear -S0;assert(Q:420+memeq_fee+nodedb_fee+N.max znode node_extra<=to_fee)by(vm_compute;discriminate);lia.
Qed.
End Row.
End Qdeq.
Module Qder.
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
Import QBj QIR QdW Qf5 QcL QJl Qxu Qq0 QHt.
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
Import QI3 Qfg QOK Qxu Q7J QIR.
Import QHt QO8 Qvd Qii QnI.
Import Base.
Import Qbu Qap QN QT QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW Qbu QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K QLS.
Import Qkr QLS Qxu.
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
End Qder.
Module Q2v.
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
Import QdW Qf5 QcL QDP QGX QJl Qxu Qq0.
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
Import QtJ QGY QI3 Qfg QfM Qu4 QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K QLS.
Import Qkr QmN QAb QLS.
Import Qxu Qden Qder.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition later_names:=List.filter(fun a=>negb(YeA(fst a) (strlit "decode_witness_to_mpt")))late_names.
Definition to_row:YbU:=(Qdeq.to_name,([top;top],Qdeq.to_fee)).
Definition few_paid T X:=Yff lean_rate T X 200 late_names(ws_row::Yff lean_rate T X 200 tab_names[Yeu few_pre;decode_row]).
Section Paid.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers).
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
Hypothesis Hot:Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers).
Lemma low_base_hold P:List.Forall(Ya9 root start)P ->List.Forall(Ybx lean_rate root start) (low_base(op_rows P)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof.
intro G;pose proof(op_rows_hold root start P G)as T;pose proof(few_paid_hold root start Given Pre Hot)as Q.
unfold low_base;apply fold_live_ok;[exact T|apply op_loops_hold|exact Q|constructor;[exact(Qdeq.decode_alive root start Hot)|constructor;[exact(YH1 _ _ _ _(ws_holds root start Given))|]]].
apply YTU;[exact T|apply op_loops_hold|exact Q|constructor;[exact(grow_alive root start)|]].
exact(List.Forall_impl _(YH1 _ _ _)Q).
Qed.
Lemma low_mid_hold:List.Forall(Ybx lean_rate root start) (low_mid(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold low_mid;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact(low_base_hold more_extras Given)]. Qed.
Lemma low_high_hold:List.Forall(Ybx lean_rate root start) (low_high(op_rows more_extras)op_loops(few_paid(op_rows more_extras)op_loops)).
Proof. unfold low_high;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|exact low_mid_hold]. Qed.
End Alive.
End Q2v.
Module Qdes.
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
Import Qc6 QdW Qf5 QcL QGX QJl Qxu Qq0.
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
Import Qka QtJ QI3 Qfg QfM QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qden Qder.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Q2v QnM Qnr QTw.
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
Hypothesis Hot:Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers).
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
Theorem set_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(Ya9 root start)more_extras ->Ycq lean_rate root start(Yeu few_pre) ->Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers) ->Q4b.YjK root start ->List.Forall(Ybx lean_rate root start)set_rows.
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
End Qdes.
Module Q4q.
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
Import QdW Qf5 QcL QDP QGX QJl Qxu Qq0.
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
Import QtJ QI3 Qfg QfM QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qden Qder.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Q2v QTw QnM Qim.
Import Qdes.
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
Hypothesis Hot:Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers).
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
End Q4q.
Module Qdet.
Import List Bool.
Import Base Classical.
Import words.
Import finite_map alist.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QJ QN QT QsF QiX Qkr QmN.
Import Lia.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition decode_row:YbU:=(strlit "decode_account_from_leaf", ([(0,2^64-1);(0,2^64-1);(0,2^64-1)],QdZu.leaf_cost)).
Lemma decode_alive {F} C root(start:state 64 F):Ybx C root start decode_row.
Proof.
intros ps body sh D s vs At M H Loc Sh Rg;unfold decode_row in D|-*;cbn[fst snd]in D|-*.
assert(Dg:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)], (Yh guestFn_decode_account_from_leaf,One)))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
refine(Yst C s(Yh guestFn_decode_account_from_leaf)QdZu.leaf_cost ltac:(vm_compute;reflexivity)M H _).
intros r t k;exact(QdZu.account_price s r t k M).
Qed.
End Qdet.
Module Qdeu.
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
Import Qc6 QdW Qf5 QcL QGX QJl Qn9 Qx8 Qxu Qq0.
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
Import Qsk Qtw Qn9 Qka QtJ QI3 QNJ Qfg Qak QfM QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import Qap QN QT QU QQ QdW Qfc Qii Qf5 QnI QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K QLS.
Import Qkr QmN QAb QLS.
Import Qxu Qden Qder Q2v QTw QnM Qim.
Import Qdes.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QKp QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qae Qak Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz Qan Qae QQ.
Import Parameters.
Import HostMemory.
Import QcQ Qat QT QU QQ QjH QJ QgS Qab QnN QN QaT QaL Qau Qkr QmN Qo9 Qae QTw QWX QW2 QAb Qnr QiX Qfc QdP Qak QwM.
Import QcK Qav QW5 Qra QCL Qxg QaC Qar Qag QnM Q4q QQz Qdc2 QyJ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst source_work lwalk fold_live.
  Local Abbreviation code:=panSem.code.
Local Abbreviation leafb:=(Yh guestFn_ws_account_leaf).
Definition leaf_name:=strlit "ws_account_leaf".
Definition witness_new T X P:=fold_live lean_rate T X P 200[(strlit "ws_get_account_optional",[top])] (Qdet.decode_row::(leaf_name,([top],leaf_price))::read_rows T X P).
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
Hypothesis Hot:Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation X:=op_loops.
Local Abbreviation P:=(few_paid T X).
Local Abbreviation R:=(read_rows T X P).
Lemma witness_alive(u:state 64 F):reached root start Yhj u ->mapped u ->has_heap u ->slab u ->deep u ->Ya u(strlit "addr")key ->YcR C u Yhj slab_fee.
Proof.
intros At M H Sl De A.
assert(G2:List.Forall(Ya9 Yhj u)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Ycq lean_rate Yhj u(Yeu few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:Ycu Qddu.witness_rate Yhj u(QfM.Ybu Qddx.hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YiE _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
pose proof(op_rows_hold Yhj u more_extras G2)as Ts.
pose proof(few_paid_hold Yhj u G2 P2 H2)as Ps.
refine(walk_alive C Yhj u T X P(witness_new T X P)Ts(op_loops_hold Yhj u)Ps _ Yhj slab_fee u(YeG _ _ slab_fee_checked) (reached_root _ _)M H).
unfold witness_new;apply fold_live_ok;[exact Ts|apply op_loops_hold|exact Ps|constructor;[apply Qdet.decode_alive|];constructor;[exact(leaf_row u M A Sl De)|exact(read_rows_hold Yhj u G2 P2 H2)]].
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
Theorem slab_account_row {F} (root:prog 64) (start:state 64 F):List.Forall(Ya9 root start)more_extras ->Ycq lean_rate root start(Yeu few_pre) ->Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers) ->slab_reads root start ->Ybx lean_rate root start(gao,([top],slab_account_fee)).
Proof.
intros Given Pre Hot Rd ps body sh D s vs At M H _ _ _;cbn[fst snd]in*.
assert(Dg:FLOOKUP Yi gao=Some([(strlit "addr",panLang.One)],(Yh guestFn_get_account_optional,panLang.One)))by(vm_compute;reflexivity).
rewrite Dg in D;injection D as _<- _.
destruct(Rd s At)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&ws&child&nib&kinds&live&K&Sl).
rewrite<-slab_account_fee_is.
exact(account_slab bs pl rows n bo arr tx log builder msg fence first key ws child nib kinds live root start Given Pre Hot s K Sl At M H).
Qed.
End Qdeu.
Module Qdev.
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
Import Qyh QJ QY QyV QfM.
Import QkB Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QcL Qka.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import Qka QMm QtJ.
Import QdW Qf5 QcL QGX QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ QY.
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
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL QfM Ql7.
Import Qka QtJ QI3 Qfg QfM QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qden Qder Q2v QTw QnM Qch.
Import Qdes.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz.
Import Parameters.
Import HostMemory.
Import Qat QT QJ Qab QnN QN QaT Qau Qkr QmN QTw QW2 QAb Qnr QiX Qfc QdP.
Import QcK QCL QnM Q4q QQz.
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
Import Qyh QJ QY QyV QfM.
Import QkB Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QcL Qka.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import Qka QMm QtJ.
Import QdW Qf5 QcL QGX QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ QY.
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
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL QfM Ql7.
Import Qka QtJ QI3 Qfg QfM QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qden Qder Q2v QTw QnM Qch.
Import Qdes Q4q Qdeu.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
  Definition slab_table T X P:=fold_live lean_rate T X P 200 call_plan((gao,([top],slab_account_fee))::read_rows T X P).
Definition slab_set_table T X P:=fold_live lean_rate T X P 200 call_plan(List.app set_rows((gao,([top],slab_account_fee))::read_rows T X P)).
Definition slab_rows:list YbU:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=slab_table T X P in let Q:=slab_set_table T X P in List.map(fun f=>(f,([],plain_fee(if List.existsb(YeA f)set_ops then Q else R)f)))op_names).
Print slab_rows.
Lemma slab_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=slab_table T X P in let Q:=slab_set_table T X P in List.forallb(fun a:YbU=>List.existsb(YeA(fst a))op_names&&(match fst(snd a)with[]=>true|_=>false end&&has_row(if List.existsb(YeA(fst a))set_ops then Q else R) (fst a) (snd(snd a))))slab_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid set_rows YpP ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma slab_table_hold:slab_reads root start ->List.Forall(Ybx lean_rate root start) (slab_table T op_loops P).
Proof.
intro Rd;unfold slab_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
Lemma slab_set_table_hold:slab_reads root start ->Q4b.YjK root start ->List.Forall(Ybx lean_rate root start) (slab_set_table T op_loops P).
Proof.
intros Rd St;unfold slab_set_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
apply List.Forall_app;split;[exact(set_rows_alive root start Given Pre Hot St)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem slab_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(Ya9 root start)more_extras ->Ycq lean_rate root start(Yeu few_pre) ->Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers) -> (forall f,List.In f op_names ->forall z,reached root start(bodyof f)z ->slab_reads(bodyof f)z) -> (forall f,List.In f set_ops ->forall z,reached root start(bodyof f)z ->Q4b.YjK(bodyof f)z) ->List.Forall(Ybx lean_rate root start)slab_rows.
Proof.
intros Given Pre Hot Rd St;apply List.Forall_forall;intros a Ia.
pose proof(proj1(List.forallb_forall _ _)slab_checked a Ia)as Q;cbv zeta beta in Q;apply andb_true_iff in Q as[Q1 Q];apply andb_true_iff in Q as[Q2 Q3].
destruct a as[f[l n]];cbn[fst snd]in*;destruct l;[|discriminate Q2].
apply List.existsb_exists in Q1 as(g&Ig&Eg);destruct(YdD f g)as[<-|];[|discriminate Eg].
intros ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd]in*.
assert(Eb:body=bodyof f)by(unfold bodyof;rewrite D;reflexivity).
assert(Rs:slab_reads body s)by(rewrite Eb in At|- *;exact(Rd f Ig s At)).
assert(G2:List.Forall(Ya9 body s)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Ycq lean_rate body s(Yeu few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:Ycu Qddu.witness_rate body s(QfM.Ybu Qddx.hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YiE _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
destruct(List.existsb(YeA f)set_ops)eqn:K.
- assert(Ss:Q4b.YjK body s).
{ apply List.existsb_exists in K as(g&Ik&Ek);destruct(YdD f g)as[<-|];[|discriminate Ek].
rewrite Eb in At|- *;exact(St f Ik s At). }
exact(proj1(List.Forall_forall _ _)(slab_set_table_hold body s G2 P2 H2 Rs Ss)(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
- exact(proj1(List.Forall_forall _ _)(slab_table_hold body s G2 P2 H2 Rs)(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
End Qdev.
Module Qdew.
Import byte.
Import QmG QFC QrB QpX Qdu Qav QlU Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QFp Qat Qjd QBc QmM QNw QNx QNm QNy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QdU QT QOI Qan Qao Qni QJ Qab QN QG Qad QIx QMD QcK QxH Qaq QjZ Qkz.
Import SiteTracker Qpv QbO.
Import Qw0 QOc QOu QhM QCL Qav QnM QdcN Qra Qjl Qu2 Qim.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qg1 QN QT QJ QbX QyD Qqm Qjf Qa5 QaI.
Import FrameIterationWork Qv2 Qa3 Qe7.
Import Qgr QaR QbY.
Import Qc6 QJ.
Import Qfc FrameIterationWork.
Import QiX QcL.
Import Ast.
Import Qbb QT Qao QN Qa6 QuP QbY Qab.
Import Qc6 QdW Qf5 QcL QJl Qxu Qq0 QHt.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ Qe3 QhC QaR Qad Qo8 Qc6 Qav.
Import Classical.
Import QcL Qad QDX.
Import List.
Import words alignment.
Import QaR Qe3 QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 Qc6 QcL Qwz QJ Qav.
Import alist.
Import QiX.
Import Qq0 Qkr QiV Qgi Qcw QAm Qao QaX Qbr QbF Qab Qun QJQ.
Import Qkc SiteTracker Qad.
Import Basic.
Import Qe7 QfA.
Import finite_map alist.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qkn QBJ Qxk QgG Qjv QT Qj5 Qer Qa5 QaP Qn2 QdP QG5 QAZ QBo QgA Qet.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qmo.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Qg1 Qh6 Qfg QcU QkH QN QaI.
Import QJ FrameIterationWork.
Import QaR Qy7 Qgr Qa3 Qaq Qdu Qc6 QcL.
Import QI3 Qfg QOK Qxu.
Import QHt QO8 Qvd Qmy Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qmy QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr.
Import Q7D.
Import Q0L Q0S Q2B Q2K.
Import Qkr.
Import Qxu QTw QnM Qim.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import Qad QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qmy Qcm QcR Qbb.
Import Qad QbIX Qbb QAd Q87 Qdc1 QQz Qan Qcm.
Import Parameters.
Import HostMemory.
Import Qat QT QJ Qab QnN QN QaT Qau Qkr QTw QW2 Qnr QiX Qfc Qad QdP.
Import QcK Qav Qra QCL QnM Qxg Qdeu QQz Qhb.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation code:=panSem.code.
Local Abbreviation optional:=(Yh guestFn_get_account_optional).
  Definition slab_seen {F}(e:state 64 F):Prop:=exists bs ws child nib kinds live,FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) /\slab_forest e ws bs child nib kinds live.
Definition sees_slab {F} root(s:state 64 F):Prop:=forall e,reached root s optional e ->slab_seen e.
Theorem both_reads {F} root(s:state 64 F):Ytv root s ->sees_slab root s ->slab_reads root s.
Proof.
intros R Sl e At;destruct(R e At)as(bs&pl&rows&n&bo&arr&tx&log&b&msg&fe&fi&key&K).
destruct(Sl e At)as(bs' &ws&c&nib&ki&li&G&Fo).
destruct(YlJk bs pl rows n bo arr tx log b msg fe fi key(Some true)e K)as(G0&_);rewrite G0 in G;injection G as<-.
exists bs,pl,rows,n,bo,arr,tx,log,b,msg,fe,fi,key,ws,c,nib,ki,li;exact(conj K Fo).
Qed.
Lemma seen_move {F}(x y:state 64 F)bs ws child nib kinds live:FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs) ->slab_forest x ws bs child nib kinds live -> (forall k,List.In k(strlit "bs"::Ymp) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->slab_seen y.
Proof.
intros G Fo K Me;exists bs,ws,child,nib,kinds,live;split;[rewrite K by(left;reflexivity);exact G|].
exact(slab_move x y ws bs child nib kinds live Fo(fun k I=>K k(or_intror I))Me).
Qed.
Lemma seen_frame {F}(x y:state 64 F):slab_seen x ->Yl y=Yl x ->slab_seen y.
Proof.
intros(bs&ws&c&nib&ki&li&G&Fo)E;refine(seen_move x y bs ws c nib ki li G Fo _ _).
- intros k _;exact(f_equal(fun st:state 64 F=>FLOOKUP(globals st)k)E).
- intros a _ _;exact(f_equal(fun st:state 64 F=>memory st a)E).
Qed.
  Theorem placed_slab {F}(e:state 64 F)ws bs nib:Ych e ws bs ->FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals e)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals e)YaF=Some(ValWord nib) ->Yb5 e Yc2 Yc1 YG ->w2n YG<=w2n ws ->w2n nib+64<=w2n ws ->w2n bs<=w2n Yy ->slab_seen e.
Proof.
intros(lo&hi&_&tab&bound&kinds&live&child&_&_&_&Ch&Top& (Blocks&Graph&_) &Sep&Lc&_)G W N0 K Fr Nw Lim.
exists bs,ws,child,nib,kinds,live;split;[exact G|].
refine(conj W(conj N0(conj K(conj Ch(conj Graph(conj Lc(conj _(conj(proj2 Blocks)(conj _(conj Lim(conj Fr Nw))))))))))).
- intros x Lx;pose proof(proj1 Blocks x Lx)as B;pose proof(Sep x Lx)as Sx;split;[|lia].
destruct Sx as[Sx|Sx];[|exact Sx].
exfalso;assert(0<YcX(kinds x))by(destruct(kinds x);vm_compute;reflexivity);lia.
- lia.
Qed.
Lemma seen_enter {F}(s:state 64 F)f body0 sh0 body ls rt:code s=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,sh0)) ->slab_seen s ->QJ.entry_call s f[Var Local(strlit "addr")]body ls rt ->body=body0/\slab_seen(set_locals ls(dec_clock s)).
Proof.
intros C D R(vs&_&L&_);rewrite C in L;unfold lookup_code in L;rewrite D in L;destruct(andb _ _)in L;[|discriminate L];injection L as<- <- <-;split;[reflexivity|].
exact(seen_frame s _ R eq_refl).
Qed.
Lemma head_seen {F} k sh f body0 sh0 rest(e:state 64 F):code e=Yi ->FLOOKUP Yi f=Some([(strlit "addr",One)],(body0,sh0)) ->excludes_site read_mark read_safe rest=true ->read_mark(DecCall k sh f[Var Local(strlit "addr")]rest)=false -> (forall z:state 64 F,code z=Yi ->slab_seen z ->sees_slab body0 z) ->slab_seen e ->sees_slab(DecCall k sh f[Var Local(strlit "addr")]rest)e.
Proof.
intros C D Ex Mk Go R u At.
destruct(step_call _ _ _ _ _ _ read_mark optional u Mk ltac:(vm_compute;reflexivity)At)as[(b&ls&rt&En&In)|(b&ls&rt&val&m&En&Run&_&_&In)].
- destruct(seen_enter e f body0 sh0 b ls rt C D R En)as(-> &Rz).
exact(Go(set_locals ls(dec_clock e))C Rz u In).
- exfalso.
assert(Cm:code(set_var k val(set_locals(locals e)m))=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
pose proof(Qav.YaS _ _ read_safe_closed rest _ _ u Cm Ex In)as X;vm_compute in X;discriminate X.
Qed.
Theorem optional_slab {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab optional e.
Proof.
intros C R u At;rewrite(proj2(Ypx(Yob optional)optional e optional u ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)C At ltac:(vm_compute;reflexivity)));exact R.
Qed.
Local Example shapes:exists r1 r2 r3 r4,Yh guestFn_get_account=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r1/\ Yh guestFn_is_account_alive=DecCall(strlit "a")One(strlit "get_account_optional")[Var Local(strlit "addr")]r2/\ Yh guestFn_ext_code_of=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]r3/\ Yh guestFn_calculate_delegation_cost=DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]r4/\ excludes_site read_mark read_safe r1=true/\excludes_site read_mark read_safe r2=true/\excludes_site read_mark read_safe r3=true/\excludes_site read_mark read_safe r4=true.
Proof. do 4 eexists;repeat split;vm_compute;reflexivity. Qed.
Local Example declarations:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional,One)) /\ FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)) /\ FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem get_account_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_get_account)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&E&_&_&_&X&_);rewrite E.
refine(head_seen _ _ _ _ _ r1 e C(proj1 declarations)X _(fun z Cz Rz=>optional_slab z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem alive_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_is_account_alive)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&E&_&_&_&X&_);rewrite E.
refine(head_seen _ _ _ _ _ r2 e C(proj1 declarations)X _(fun z Cz Rz=>optional_slab z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem code_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_ext_code_of)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&E&_&_&_&X&_);rewrite E.
refine(head_seen _ _ _ _ _ r3 e C(proj1(proj2 declarations))X _(fun z Cz Rz=>get_account_seen z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Theorem cost_seen {F}(e:state 64 F):code e=Yi ->slab_seen e ->sees_slab(Yh guestFn_calculate_delegation_cost)e.
Proof.
intros C R;destruct shapes as(r1&r2&r3&r4&_&_&_&E&_&_&_&X);rewrite E.
refine(head_seen _ _ _ _ _ r4 e C(proj2(proj2 declarations))X _(fun z Cz Rz=>code_seen z Cz Rz)R);rewrite<-E;vm_compute;reflexivity.
Qed.
Local Abbreviation named:=QhM.named.
Theorem seen_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site read_mark(fun f=>named names f||read_safe f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->sees_slab b(set_locals ls(dec_clock x))) ->sees_slab root s.
Proof.
intros C O All e At.
destruct(Ykq read_mark(named names)read_safe read_safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
End Qdew.
Module Qdex.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QnD QC9 QbYb QGb Qbbu QNU QQh QbYa QBu QZ QT Qd3 Qcq Qaa Qao Qcd Qbp QbI QfJ QV6 QDV Qbm QsP Qqf QQ QjG Qfd Qac Q5f Qaq QJ QbD QN Qak Qas.
Import Parameters.
Import SourceSemantics.
Import extra.
Import SourceSemantics Parameters.
Import alignment.
Import Ast.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QHo QJp QIp QcW5 QdNH.
Import QQh.
Import Qtk Q4j QbD QcW2 Qud Q1B Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QcRT QcTp QcOf QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QBu QcLW QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QzQ QGb QcMY QfJ Qbm QcOl QcRB QcVs Q6w QcVv Q8r QrB Qa5 Qbr QaR QaI Qsx Qtz Qty Qtl QtA QiH QhE Qj1.
Import Qxf QtF.
Import Qyo Qxx.
Import FrameIterationWork Qji QxE QtP Qgw QqM.
Import QBc QcOM QBa Q4Z QcK QdMh QdMk QdMt Qmm Qjl QdMe QdN1 QdNL QdNM QGQ Qkz QjZ QeN Qv1.
Import Qha QaT Q4C QUg Qwf QnD QLm Q1F QmM Q4S QfL.
Import Qpv QC9 QYz QTq Qcq Qa6 Qda Q1E QmG Q3k Q3r QLX QbZ Qao Q3Z Q3Y Qak QlU Q3q QQx QbYZ Q4I Qat QZ QT Qaa Qcd QbI QaE QaU Qqe Qqf QQ QbO QjG QbF Qac QWy Qaq QJ Qab Q1S Q1m Q23 QZm QAC QN QG Qas Qkf Qau Q3N Q5b QFk QUl Q45 Q0J QWT QSi Q5e Q5d Q5c.
Import QQW Qbp QaN SiteTracker QNl QRG Qu2 Q1D Q0Q QVb QdU QNU QOQ QDV Qwd.
Import QUX QCQ QP0 QAG QkW.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
  Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylk o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:YeN ev rec a) (Hand:Ye3 ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypk x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\Y7 x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).
Theorem YlNm(e y:state 64 F)stmt r:Yjs Ynx(effect_function YgRN 5)stmt=true ->mapped e -> (forall site f args,(Ydx Yic f=true \/f=strlit "is_account_alive") ->YN site f args ->YcQ stmt e Inv site f args) ->Inv e ->evaluate(stmt,e)=(r,y) ->YaZ r ->Inv y.
Proof.
intros Check M Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YgXN o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y stmt YgRN extra Ynx r Check _ M _ _).
- intros f B;unfold YgRN in B;apply andb_true_iff in B as[B Ne].
unfold YE9,cc_bnd in B;unfold extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+apply bool_decide_spec in H;subst f;discriminate Ne.
- intros site f args[Wr|Ext]Here.
+exact(Writers site f args(or_introl Wr)Here).
+unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
*apply bool_decide_spec in A;subst f;exact(Writers site _ args(or_intror eq_refl)Here).
*apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix&W)En Body Flow.
split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QV6.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YHw(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite<-(W i I);unfold Yj;apply Keep;intros j J Eq.
pose proof(YgXL ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yo in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No;rewrite Sp in No;discriminate No.
Qed.
End Prefix.
Section TrackCache.
Context(cacheTag:Ygv).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YlNn(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop)op stmt pre r:let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in(op=241 \/op=242) ->Yjs Ynx(effect_function YgRN 5)stmt=true ->(exists mark,stmt=before_mark mark(YeD op)) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad h ev ->Y7 h ->Layout h -> (forall site f args,(Ydx Yic f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args -> (f=strlit "get_account" ->QNU.sender_site site=true) ->forall x p ls rt rv z,reached(YeD op)h site x ->YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YCE x tx ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->YWo cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z/\Qda.account_snapshot x z bs tx/\YCE z tx) ->YCE h tx ->evaluate(stmt,h)=(r,pre) ->YaZ r ->rjbL h ev rec pre/\Layout pre/\Qda.account_snapshot h pre bs tx/\Yj pre ev 88=Yj h ev 88/\YCE pre tx.
Proof.
intros Layout Kind Check Cut M Fr Gap St Before After Buf Arena Seed Wr Lk0 Run Flow.
destruct(YiUp h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>(Layout x/\YpO h x ev) /\(Qda.account_snapshot h x bs tx/\YCE x tx)).
assert(Move:forall x y,Ypk x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap&Lk);split.
- split;[exact(Yvv cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(Gl&Dom&Byte&Low).
split.
2:{ refine(YklO x y _ _ _ _ _ _ _ _ _ _ _ _(YLL cacheTag x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L)Lk _ Dom Byte Low).
intros g _;now rewrite Gl. }
exact(Ycg h x y bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((Ylk h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\Y7 pre) /\ record_words h pre rec).
{ refine(YlNm h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre stmt r Check M _ _ Run Flow).
- intros site f args Name Here x p ls rt rv z Visit0(((Watch&Ext&Snap&Lk) &BG) &Rec)Enter Body Good.
destruct Cut as(mark& ->).
destruct(YgZ mark _ _ _ _ _ _ _ _(reached_root(YeD op)h)Visit0 Here)as(site0&Visit&Here0).
assert(No:f=strlit "get_account" ->sender_site site0=true)by(intros ->;destruct Name as[Nm|Nm];discriminate Nm).
assert(Nm3:Ydx Yic f=true \/f=strlit "get_account" \/f=strlit "is_account_alive")by tauto.
destruct(Wr site0 f args Nm3 Here0 No x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec)Lk Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next&LkZ).
exact(conj(conj(conj Wz(conj ExtZ(conj(Ycg h x z bs tx Snap Next)LkZ)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(conj(Yji h bs tx)Lk0)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap&Lk) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap(conj Word Lk)))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End TrackCache.
End Qdex.
Module Qdey.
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
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QdU Qja Qd5 Qao QbR QbI QbF Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA QlL QfL Qk0.
Import Qxf QtF.
Import QfR Qjl QhM Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3 Qcu.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qad Qah Qh0 Qbr Qac QT QaL QoM Qpn QpN QsI QjP Qjg.
Import Qad Qao.
Import SiteTracker.
Import Qgp QdP Qcw QaX QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import Qa5 Qjv QnS QkI QgA QfJ QmF QgG Qa3 Qbr QaR Qkn Qb0 Qbg Qa8 QlY QaV Qja Qh0.
Import QT Qag Qch Qcl Qjd Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob Qaf QY Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6.
Import QcK Qmm QcN QcO Qxc QwF Qyd Qxl QwW.
Import Qx6 IRBackCapBuilderShift QhM Qjl.
Import Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QN QG.
Import QlU Qau QwJ Qkf Qv0 Qv1 QAG QCQ QzV QSW QnM QwP QHN.
Import byte.
Import QIh QFC QpX Qdu Ql9 QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx QMD QxH QEF Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ QWb QiY QO7 QaN Qgv Qtk QgW QHo QGQ Qqe QJp QAC QIp.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QrB QoD QpS Qsx QmG Qtz Qty Qtl QtA QlL Qxf QtF QfR Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qaj QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qr5 Qpe QaL QoM Qpn QpN QsI QjP Qad Qao.
Import SiteTracker Qgp QdP Qcw QaX.
Import QiV Qcu Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN Qa5 Qjv QnS QkI QgA QfJ QmF QgG Qa3 Qbr QaR Qkn Qb0 Qbg Qa8 QlY QaV Qja Qh0 QT Qag Qch Qjd Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob Qaf QY Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq Qk0 QuC Qfg Qm6 QcK Qmm QcN QcO.
Import Qxc QwF Qyd QwW Qx6 IRBackCapBuilderShift.
Import QhM Qjl Qxx QdU Qat.
Import Qd5 QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai.
Import QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QN QG QlU Qau QwJ Qkf Qv1 Qcl Qkz Qxl Qv0.
Import QCL QzV QU2 QnM Qu2 QwP QRq QES.
Import Parameters SourceSemantics.
Import QaF Qao Qah QfJ QQ QbO Qac Qai QJ Qaj QTt QY QN QG Qad QXI Q15 QdU QyU Q0p QFk QTN QES Qu2.
Import SiteTracker.
Import QVm Qdew Qdeu QQz Qag QeG Qhb Qjn Qb0 QP7 Qcru.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation code:=panSem.code.
  Lemma dispatch_pins:List.forallb(fun k=>keeps_key k past_start Yz)Ymp=true/\List.forallb(fun k=>keeps_key k past_start YeB)Ymp=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma bs_pin:List.forallb(entry_ok(strlit "bs")past_start)(functions guestAst)=true/\keeps_key(strlit "bs")past_start Yz=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma dispatch_keys {F}(s u:state 64 F)p:code s=Yi ->reached Yz s p u ->forall k,List.In k(strlit "bs"::Ymp) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k.
Proof.
intros C At k[<-|I].
- exact(proj2(Yaj(strlit "bs")past_start(proj1 bs_pin)_ _ _ _ C(proj2 bs_pin)At)).
- exact(proj2(Yaj k past_start(proj1(List.forallb_forall _ _)pins_closed k I)_ _ _ _ C(proj1(List.forallb_forall _ _)(proj1 dispatch_pins)k I)At)).
Qed.
Lemma dispatch_ws {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws).
Proof. intros((hp&_&_&_&_&W) &_);exact(proj1 W). Qed.
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem dispatch_slab input ctxt s0 k(s:S)ws bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->Ya5 start ws ->Ych s ws bs ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->slab_seen s.
Proof.
intros D start Site Bs Lim(Fr&_&_&nib&Nb&Nw)Place Ws.
pose proof(Y9D input ctxt s0 k s _ s D Site(reached_root _ _))as No.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity).
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Safe Bad Site)as(q&st&K&Visit&From).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
assert(Keys:forall k,List.In k Ymp ->FLOOKUP(globals s)k=FLOOKUP(globals st)k).
{ intros key I;exact(proj2(Yaj key past_start(proj1(List.forallb_forall _ _)pins_closed key I)_ _ _ _(YJ _ _(proj1 M)_ _ Visit) (proj1(List.forallb_forall _ _)(proj2 dispatch_pins)key I)From)). }
refine(placed_slab s ws bs nib Place Bs Ws(eq_trans No Nb)_ Fr Nw Lim).
pose proof(YjGv start st M Base Visit)as(Ka&Kb&Kr).
split;[rewrite Keys by(right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;left;reflexivity);exact Kb|exact Kr]].
Qed.
Theorem slab_self_round input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall ev rec tail,YaI x ev rec tail ->YjH bs tx msg fence first x ev) ->reached QG.entry_call start Yz s ->Yl s=Yl x ->reached Yz s YOE h ->Yl h=Yl s ->sees_slab YOE h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Target Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0&Runtime1& (hq&Rows0) &Child0).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YE in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x s root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);rewrite Begin;exact Bf).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YfD bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(Yho start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yi3 x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
  assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(YlC s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:Yme s)by exact(Yl1 x s Begin Core0).
assert(Links:Yaw s)by exact(Ycb x s Begin Links0).
pose proof Runtime as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct Core as(b1&t1&B1&T1&Cache&Reads);rewrite Bs in B1;injection B1 as<-;rewrite Ts in T1;injection T1 as<-.
assert(Active:YE s ev)by exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))Eg)Ev).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(YfD bs tx msg fence first s h ev Eq Ta)as(cm&target&Pt&Name&Key&Lm).
assert(Ah:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Active).
destruct self_checked as(N1&N2&Ok&Ke).
refine(seen_lexical[strlit "get_account"]YOE h(proj1 Mh)Ok _).
intros f c y args b ls rt N L Here En.
assert(f=strlit "get_account")as ->.
{ unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[apply bool_decide_spec in N;exact N|discriminate N]. }
rewrite YlKd in L.
assert(Pick:exists mid,evaluate(YsX,h)=(None,mid) /\lreach YlKb mid c y).
{ destruct(YlKc _ _ _ _ _ L)as[->|[In|(mid&Fee&In)]]; [contradiction Here|exfalso;exact(Ygf _ _ _ _ _ _ In Here N1)|exists mid;auto]. }
destruct Pick as(mid&Fee&In).
destruct(Yf9 _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0&ls0&rt0&val&t&_&_&_&_&Tail)]; [|exfalso;exact(Ygf _ _ _ _ _ _ Tail Here N2)].
assert(args=[YGZ])as ->by(destruct Here as[_ E];first[exact E|exact(eq_sym E)]).
pose proof(YI _ _ _ _ Fee Mh)as Mm.
assert(b=Yh guestFn_get_account)as ->by(rewrite(Qch.entry_body mid _ _ _ _ _(proj1 Mm)En);reflexivity).
set(en:=set_locals ls(dec_clock mid)).
pose proof(YiAe h mid en ev Mh Ah Fr Fee eq_refl)as Outer.
pose proof(Y5N s h en ev(YPv s h ev(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq))Outer)as All.
destruct(All)as(Dom&B&Keep&Words).
assert(Ae:YE en ev).
{ change(YE mid ev);unfold YE.
rewrite(Yap _ _(proj1 active_writer_table)(YsX,h)(proj1 Mh)Ke _ _ Fee);exact Ah. }
  destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&KeyB&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)KeyB)as(_&ws&item&_&Work&_&_&Place&Pref&_).
pose proof(dispatch_slab input ctxt s0 k s ws bs D Site Bs ltac:(lia)Work Place(dispatch_ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pref))as Seen.
destruct Seen as(b2&w2&ch&nb&ki&li&Gb&Fo).
refine(get_account_seen en(proj1(YI _ _ _ _ Fee Mh))_).
refine(seen_move s en b2 w2 ch nb ki li Gb Fo(dispatch_keys s en _(proj1(path_mapped _ _ _ _ M Site)) (YbI _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(Yaa _ _ _ _ L))Here En))_).
intros a L1 U1;apply Words;left.
pose proof Fo as(_&_&_&_&_&_&_&_&_&Li&_).
change(w2n Yy)with scratchStart in Li;lia.
Qed.
End Heads.
Definition opcode_slab(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>YgB 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->sees_slab(bodyof f)h).
Theorem slab_selfbalance_covered:opcode_slab(strlit "op_selfbalance")71.
Proof.
unfold opcode_slab,opcode_place.
assert(B:bodyof(strlit "op_selfbalance")=YOE)by(vm_compute;reflexivity);rewrite B.
refine(Ybn _ _ _(Yae _ _ covered_ground_holds Yos)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
exact(slab_self_round input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Hit Eq).
Qed.
End Qdey.
Module Qdez.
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
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QdU QbZ Qao QbI QbF Qji Qsx QmG Qtz Qty Qtl QtA QfL.
Import Qxf QtF.
Import QfR Qjl Qmm Qyo Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import Qab QsD QpI Qsc Qpz.
Import Qat Qb1 QaF FrameIterationWork Qa5 QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3 Qay.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qad Qah Qh0 Qbr Qac QT QoM Qpn QaE QpN QsI QjP Qjg.
Import Qad Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN Qay QaE.
Import Qa5 Qjv QnS QkI QgA QfJ QmF QgG Qa3 Qbr QaR Qkn Qb0 Qh0.
Import QT Qjd Qjt QoS Qng Qo6 QbO QaI Qac QnL QjS Qob Qoj Qak QbZ QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qat QaF FrameIterationWork QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import QlU Qau QwJ Qkf Qv1 QfE Qb1 QhX QAG QCQ QzV QSW Qav QnM QwP QHN.
Import Parameters.
Import Parameters SourceSemantics.
Import QHo QJp QIp Qba QcW5 QdNH.
Import Qtk Q4j Qbj QcW2 Qud QdY Q1B QuH Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QcRT QcTp QcOf QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QzQ QcMY QcOl QcRB QcVs Q6w QcVv QtP Q8r QBc QcOM QBa Q4Z QcK QdMh QdMk QdMt Qmm Qjl QdMe QdN1 QdNL QdNM QGQ Qkz QjZ QeN Qv1 QnM QdcN QwP QbYb QGb Qbbu QQh QbYa QBu QfJ QsP Qfd.
Import Qha QaT Q4C QUg Qwf QLm Q1F QmM Q4S QfL Qay.
Import Qpv QYz QTq Qa6 Qah Q1E QmG Q3k Q3r QLX QbZ Qao Qb0 Q3Z Q3Y Qak QlU Q3q QQx QbYY QbYZ Q4I Qat Qb1 QT Qav QaF QfE QbI QaE Qqe QQ QbO QbF Qac QWy Qai Qaq QJ Qab Qaj Q1S Q1m Q23 QZm QAC QN QG QhX Qas Qad Qkf Qau Q3N Q5b QFk QUl Q45 Q0J QWT QSi Q5e Q5d Q5c.
Import QQW Qw0 Qbp QaN SiteTracker QNl QRG Qu2 Q1D Q0Q QVb QdU QNU QOQ Qwd.
Import QsB QUX QCQ QP0 QAG Qcz.
Import byte.
Import QIh QFC QpX Qdu QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QjZ QWb QiY QO7 QaN Qbp Qgv Qtk Qwd QHo QGQ Qbj QfE Qqe QJp QAC QIp Qba QhX.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QrB QoD Qsx QmG Qtz Qty Qtl QtA Qxf QtF QfR Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qb1 QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qr5 Qpe QoM Qpn QpN QsI QjP QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN Qay QaE Qa5 Qjv QnS QkI QgA QmF QgG Qa3 Qbr QaR Qkn Qh0 QT Qjd Qjt QoS Qng Qo6 QaI QnL QjS Qob Qoj Qak QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm.
Import Qxc Qyd Qx6 IRBackCapBuilderShift.
Import Qjl Qxx Qat.
Import FrameIterationWork QbI QbF Qji.
Import Qab QxE QtP Qgw QfL QqM QdY Qas QlU Qau QwJ Qkf Qv1 Qw0 Qkz.
Import QCL QzV QU2 QnM QwP Qav QRq QbZ QaF Qao Qah QfJ QQ QbO Qac Qai QJ Qaj QTt QN QG Qad Q15 QdU QyU Q0p QFk QTN QES Qu2.
Import SiteTracker.
Import QVm Qb0 Qcru QHN Qdex Qdew Qdey Qdeu QQz QsB Qcz QQW QCQ.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition site_mark(f:mlstring)(p:prog 64):bool:=Yl9[f]p||match p with Seq(If _(DecCall _ _ g _ _)_)_=>bool_decide(g=f)|_=>false end.
Local Abbreviation body_of:=(fun op=>Yh(Yax op)).
  Definition cut_head(f:mlstring)(q:prog 64):bool:=match q with|DecCall _ _ g _ q'=>bool_decide(g=f)&&excludes_site(Yl9[f])(fun _=>true)q' |Seq(If _(DecCall _ _ g _ q')r)q''=>bool_decide(g=f)&&(excludes_site(Yl9[f])(fun _=>true)q'&&(excludes_site(Yl9[f])(fun _=>true)r&&excludes_site(Yl9[f])(fun _=>true)q'')) |_=>false end.
Definition cut_good op f:bool:=match first_mark_before_call(site_mark f)f(body_of op)with|Some q=>cut_head f q&&Yjs Ynx(effect_function YgRN 5)(before_mark(site_mark f)(YeD op)) |None=>excludes_site(Yl9[f])(fun _=>true)(body_of op)end.
Lemma cuts_good:forallb(fun op=>forallb(cut_good op)YTg)[241;242]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma cuts_same:forall op,op=241 \/op=242 ->forall f,List.In f YTg ->first_mark_before_call(site_mark f)f(body_of op)<>None ->before_mark(site_mark f)(body_of op)=before_mark(site_mark f)(YeD op).
Proof. intros op Op f I N;destruct Op as[->| ->];destruct I as[<-|[<-|[<-|[<-|[]]]]];first[vm_compute;reflexivity|exfalso;apply N;vm_compute;reflexivity]. Qed.
Lemma no_site f(p:prog 64) (s:S)c x args:excludes_site(Yl9[f])(fun _=>true)p=true ->lreach p s c x ->YN c f args ->False.
Proof.
intros E L Here;pose proof(Y3j(Yl9[f]) (Yl9[f])_(Y3k(Yl9[f]) (Yl9[f])_ _ _ _ E L))as No.
rewrite(YvH[f]_ _ _ Here ltac:(cbn;rewrite bool_decide_eq_true_2 by reflexivity;reflexivity))in No;discriminate No.
Qed.
Lemma head_state f q(m:S)c x args:cut_head f q=true ->lreach q m c x ->YN c f args ->x=m.
Proof.
intros H L Here;destruct q;cbn[cut_head]in H;try discriminate H.
- destruct q1;try discriminate H;destruct q1_1;try discriminate H.
apply andb_true_iff in H as[_ H];apply andb_true_iff in H as[H1 H];apply andb_true_iff in H as[H2 H3].
destruct(YlKc _ _ _ _ _ L)as[->|[In|(v&_&In)]];[contradiction Here| |exfalso;exact(no_site _ _ _ _ _ _ H3 In Here)].
destruct(YFn _ _ _ _ _ _ In)as[(-> &_)|(w&_&In')];[contradiction Here|].
destruct(negb _)in In';[|exfalso;exact(no_site _ _ _ _ _ _ H2 In' Here)].
destruct(Yf9 _ _ _ _ _ _ _ _ In')as[(_&E)|(b0&ls0&rt0&val&t&_&_&_&_&Tail)];[exact E|exfalso;exact(no_site _ _ _ _ _ _ H1 Tail Here)].
- apply andb_true_iff in H as[_ H].
destruct(Yf9 _ _ _ _ _ _ _ _ L)as[(_&E)|(b0&ls0&rt0&val&t&_&_&_&_&Tail)];[exact E|exfalso;exact(no_site _ _ _ _ _ _ H Tail Here)].
Qed.
Section TrackCache.
Context(cacheTag:Ygv).
Theorem small_layout {ow} input ctxt s0 k lower(s u h:S)op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X c x f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(body_of op)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let builder:=BuilderKeyBuffer buf in YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev ->YCE s tx ->List.In f YTg ->lreach(body_of op)h c x ->YN c f args ->Layout x.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Layout Seed Buf Arena builder Lay Links W1 W2 Targ Lk If L Here.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YLL cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
assert(Good:cut_good op f=true).
{ pose proof(proj1(forallb_forall _ _)cuts_good op ltac:(destruct Op as[->| ->];cbn;auto))as Q;exact(proj1(forallb_forall _ _)Q f If). }
unfold cut_good in Good.
destruct(first_mark_before_call(site_mark f)f(body_of op))as[q|]eqn:Fm;[|exfalso;exact(no_site _ _ _ _ _ _ Good L Here)].
apply andb_true_iff in Good as[Hd Check].
destruct(YuB(site_mark f)f _ q h x c args Fm L Here)as(mid&Path&Rest).
pose proof(head_state f q mid c x args Hd Rest Here)as ->.
destruct(YfM _ _ _ _ _ Path)as(pre&Run&Data).
pose proof(cuts_same op Op f If(fun Z=>eq_ind(Some q)(fun o=>match o with Some _=>True|None=>False end)I None(eq_trans(eq_sym Fm)Z)))as Same;cbv beta in Same;rewrite Same in Run.
assert(Ah:Y7 h)by(unfold Y7,YaH;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(YlNn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X op _ pre None Op Check(ex_intro _ _ eq_refl)Mh Fr Gap(Yey s h ev rec MG Ex)Before After(Yed s h ev MG Buf)Ah(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)Wr(Y4B s h tx Lk MG(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq))Run Logic.I)as(_&Q&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D0&_&B&_).
pose proof(Yaa _ _ _ _ L)as Rc.
refine(Yvv cacheTag pre mid bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd(eq_sym Data))(conj _(conj _ _))).
- rewrite D0;exact(YbJ _ _ _ _ Rc).
- rewrite B;exact(reached_byte_order _ _ _ _ Rc).
- intros;now rewrite(f_equal fst(eq_sym Data):memory mid=memory pre).
Qed.
  Theorem pinned_slab input ctxt s0 k(s u:S)p bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s p u ->Ya5 start ws ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ydh cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X ->slab_seen u.
Proof.
intros D start Site At Work Ps Pu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Lim:w2n bs<=w2n Yy/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs)).
{ pose proof(YLL cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ps)as(hp&_&_&_&_&_&L&A1&A2&A3&A4&A5&Bs&_);split;[lia|exact Bs]. }
destruct Ps as(_&item&ad&inner& (Place&Pref) &_).
destruct Pu as(_&item2&ad2&inner2& (Place2&Pref2) &_).
pose proof(dispatch_ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pref)as Ws.
destruct(dispatch_slab input ctxt s0 k s ws bs D Site(proj2 Lim) (proj1 Lim)Work Place Ws)as(b2&w2&ch&nb&ki&li&Gb&Fo).
pose proof(dispatch_keys s u p(proj1(path_mapped _ _ _ _ M Site))At)as Keys.
destruct Fo as(W&Nb& (Ka&Kb&Kr) &_&_&_&_&_&_&_&Fr&Nw).
rewrite Ws in W;injection W as<-.
refine(placed_slab u ws bs nb Place2 _ _ _ _ Fr Nw(proj1 Lim)).
- rewrite Keys by(left;reflexivity);exact(proj2 Lim).
- rewrite Keys by(right;left;reflexivity);exact Ws.
- rewrite Keys by(right;right;left;reflexivity);exact Nb.
- split;[rewrite Keys by(right;right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;right;left;reflexivity);exact Kb|exact Kr]].
Qed.
Lemma small_body f(x:S)args b ls rt:mapped x ->List.In f YTg ->slab_seen x ->QJ.entry_call x f args b ls rt ->sees_slab b(set_locals ls(dec_clock x)).
Proof.
intros M I Sl En;pose proof(seen_frame x(set_locals ls(dec_clock x))Sl eq_refl)as Se.
pose proof En as(vs&_&Look&_).
destruct I as[<-|[<-|[<-|[<-|[]]]]].
- assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->;exact(get_account_seen(set_locals ls(dec_clock x)) (proj1 M)Se).
- assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->;exact(alive_seen(set_locals ls(dec_clock x)) (proj1 M)Se).
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->;exact(code_seen(set_locals ls(dec_clock x)) (proj1 M)Se).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yh guestFn_calculate_delegation_cost,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->;exact(cost_seen(set_locals ls(dec_clock x)) (proj1 M)Se).
Qed.
End TrackCache.
End Qdez.
Module Qdf0.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qvg Qab Qagf QT QD4 QU QbMZ Q62 QaE QaN QQ Qa9 Qac QdH Qaj Q4M Qaf Qaq QJ QbD QY QN Qdm Qay Qbx Qak Qbl3 QbMX QajG Qbs Qae Qad QcK QfH.
Import alignment.
Import Qab QS4 QcVR QY9 QOR Qda.
Import Ast HostMemory.
Import SourceSemantics.
Import QjC Qbl1 Qbl2 QBK Qbfi QTd Qyx QbZK QE2 Qb3 Q0u Qbl4 QFw QFh Qat QT QD4 QU Qan Qah Qvg Qni QaE Qgy QQ QbO Qa9 QfH Qt5 Qod Qac Qai Qaf QJ Qb0 QmG QTr QcVS QnN QY QN Qdm QG Ql9 QcIh Qay Qbx Qae Qak QEJ QbMY Q2A QIH QJd QdH QcK QW5 QHl QhM QIx QCK Q1d QHx Qjl QIX Q9s Q4M QbMd QbD Qav QnM.
Import Base Classical.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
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
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB Qda QoD QdU Qb3 Qao QbF QmG Qtz Qty Qtl QtA Qx0.
Import QfR Qdm Qjl QhM.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QU Qan FrameIterationWork Qa5 QaR QQ QaI Qai Qdy QJ Qaj Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO QcF QN QG Qa3 Qay.
Import Qrc QcU Qgw Qpe Qad Qah Qh0 Qbr Qac QT QaE QsI Qjg.
Import Qad Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN Qay QaE.
Import QU.
Import Qa5 Qjv QnS QkI QgA QfJ QmF Qae Qan QgG Qa3 QpW Qnf Qbr QaR Qkn Qb0 Qh0.
Import QT Qjd Qjt QlV QoS Qng Qo6 QbO QaI Qac QnL QjS Qob Qdy Qaf QY Qoj Qak.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qxc.
Import IRBackCapBuilderShift QhM Qjl.
Import Qxx Qda.
Import QdU Qb3 Qat Qcq FrameIterationWork Qah QQ QbF Qai QJ Qab QxE Qgw QN QG.
Import QlU Qau QwJ Qv1 Qdm QAG QCQ QzV Qav QnM Qim QwP QHN.
Import byte.
Import QFC QpX Qdu QBK QKx QFw Qa9 QdH QHx Qbx Ql9 QCK QIX Qxp Qbs QKB QMn QFp QBc QmM QNw QNx QNm QNy QHl QIx QMD QxH QEF Qaq Qpv.
Import QOu MessageFields.
Import Qa6 QHE QOI Qvg Qni QOc QjZ QiY QO7 QaN Qgv Qtk QJp QAC.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QrB QoD QmG Qtz Qty Qtl QtA Qx0 QfR Qdm QsD QpI Qsc Qpz Qaj Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qrc Qpe QsI Qad Qao.
Import SiteTracker QdP Qcw QaX.
Import QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN Qay QaE QU Qa5 Qjv QnS QkI QgA QfJ QmF Qae Qan QgG Qa3 QpW Qnf Qbr QaR Qkn Qb0 Qh0 QT Qjd Qjt QlV QoS Qng Qo6 QbO QaI Qac QnL QjS Qob Qdy Qaf QY Qoj Qak.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK.
Import Qxc IRBackCapBuilderShift.
Import QhM Qjl Qxx Qda QdU Qb3 Qat.
Import Qcq FrameIterationWork Qah QQ QbF Qai.
Import QJ Qab QxE Qgw QN QG QlU Qau QwJ Qv1 Qkz.
Import QCL QzV QnM Qim Qu2 QwP Qxg Qav.
Import Parameters SourceSemantics.
Import Qan Qao Qah QfJ QQ QbO Qac Qai QJ Qaj QY QN QG Qad QdU Q0p Qgy Qxg Qu2.
Import SiteTracker.
Import Qdeu QQz Qhb Qb0 Qcru Qim Qdew QYy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qvg QQ Qac Qab Qaj Qaf QJ QN Qdm Qae Qbs Qak Qad.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qagf QT QD4 QU QbMZ Q62 QaE QaN QQ Qa9 Qac QdH Qaj Q4M Qaf Qaq QJ QbD QY QN Qdm Qay Qbx Qak Qbl3 QbMX QajG Qbs Qae Qad QcK QfH.
Import alignment.
Import Qab QS4 QcVR QY9 QOR Qda.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import QjC Qbl1 Qbl2 QBK Qbfi QTd Qyx QbZK QE2 Qb3 Q0u Qbl4 QFw QFh Qat QT QD4 QU Qan Qah Qvg Qni QaE Qgy QQ QbO Qa9 QfH Qt5 Qod Qac Qai Qaf QJ Qb0 QmG QTr QcVS QnN QY QN Qdm QG Ql9 QcIh Qay Qbx Qae Qak QEJ QbMY Q2A QIH QJd QdH QcK QW5 QHl QhM QIx QCK Q1d QHx Qjl QIX Q9s Q4M QbMd QbD Qav QnM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Local Abbreviation optional:=(Yh guestFn_get_account_optional).
  Definition all_reads {F} (Seen:state 64 F->Prop)root(s:state 64 F):Prop:=forall e,reached root s optional e ->Seen e.
Definition placed_at {F} ws bs(e:state 64 F):Prop:=Ych e ws bs/\FLOOKUP(globals e)(strlit "ws")=Some(ValWord ws) /\FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n Yy.
Definition read_mark(p:prog 64):bool:=Ylo p optional.
Theorem all_through {F} (Seen:state 64 F->Prop)names allow root(s:state 64 F):forallb(YtM names read_mark allow)(functions guestAst)=true ->excludes_site read_mark allow root=true ->code s=Yi -> (forall f c x args b ls rt,named names f=true ->reached root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->all_reads Seen b(set_locals ls(dec_clock x))) ->all_reads Seen root s.
Proof.
intros Closed Ok C All e At.
destruct(YoH names read_mark allow Closed root s optional e C Ok At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&Ac&Here&En&In).
exact(All f c x args b ls rt N Ac Here En e In).
Qed.
Section Move.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation getting:= (strlit "get_account").
Theorem transfer_prefix_any {F}(en:state 64 F)(R:state 64 F->Prop):mapped en ->R en -> (forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v) -> (forall u,R u ->exists hp,Yn u hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall u v hp top,mapped u ->mapped v ->R u ->table_heap_frame u v hp top ->(forall a,2952790016<=w2n a ->memory v a=memory u a) -> (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals v)key=FLOOKUP(globals u)key) ->R v) -> (forall p args,YN p getting args ->YcQ move en R p getting args) -> (forall u v value,reached move en commit u ->R u ->evaluate(commit,u)=(Some(panSem.Return value),v) ->R v) ->forall site x,reached move en site x ->Y2E site=true ->R x.
Proof.
intros M Init Same Heap Carry Read Commit.
intros site x0 Vis Mk;refine(Ydac en x0 site R M Init Same _ _ Vis Mk).
- intros p Store x outcome y Site _ StoreRun Flow.
pose proof(fun pre At=>Ydb7 en pre R M Init Same Read At)as Before.
destruct(Ydb8 en x y p outcome M(fun pre At=>Heap _(Before pre At))Store Site StoreRun Flow)as(pre&hp&Entry&Gl&High&Frame).
apply(Carry pre y hp _(path_mapped _ _ _ _ M Entry) (YI _ _ _ _ StoreRun(path_mapped _ _ _ _ M Site)) (Before _ Entry)Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros p f args Kind Here;unfold transfer_writer in Kind;repeat rewrite orb_true_iff in Kind.
destruct Kind as[[A|A]|A];apply bool_decide_spec in A;subst f;[exact(Read p args Here)| |].
all:intros x b ls rt r y Site Rx Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
+destruct(YcN x y _ args b ls rt r(proj1 Mx)(proj1(proj2(proj2 ProofBatch0156.QCK.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)(proj1 ProofBatch0156.QCK.move_writer_decls)L)as ->.
set(u:=set_locals ls(dec_clock x))in*;assert(Ru:R u)by(exact(Same x u eq_refl eq_refl eq_refl Rx)).
destruct(Heap _ Ru)as(h&Ptr&Al&Max).
pose proof(Yfsg u y h v Mx Ptr Al Max Body)as Frame.
destruct(YdTZ u y h v Mx Ptr Max Body)as(_&Span&Gl&Range).
assert(High:forall a,2952790016<=w2n a ->memory y a=memory u a).
{ intros a A;apply Range;right;change(w2n Yy<=w2n a)in A;lia. }
apply(Carry u y h _ Mx(YI _ _ _ _ Body Mx)Ru Frame High);intros name Diff;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence.
+destruct(YcN x y _ args b ls rt r(proj1 Mx)(proj2(proj2(proj2 ProofBatch0156.QCK.move_writer_decls)))Enter Body Flow)as(v& ->).
pose proof Enter as(vs&_&L&_);pose proof(Yak x _ _ _ _ _ _ _ _(proj1 Mx)(proj1(proj2 ProofBatch0156.QCK.move_writer_decls))L)as ->.
exact(Commit _ y v(YbI _ _ _ _ _ _ _ _ _ Site Here Enter)(Same x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)Body).
Qed.
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeV get=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem transfer_reads_placed input ctxt initial k ws item L en lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->Ya5 start ws ->YsA log L item ->w2n(YD bs)+64<=w2n log ->Step en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->late_run lower move en ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcL bs sender \/Yh9 en bs tx msg fence first sender) -> (YcL bs recipient \/Yh9 en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->all_reads(placed_at ws bs)move en.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Late Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x/\account_snapshot en x bs tx) /\ R x/\ Ycc en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(All:forall site x,reached move en site x ->Y2E site=true ->P x).
{
apply(transfer_prefix_any en P M(conj(conj Initial(Yji en bs tx))(conj Live(fun X V=>V))));[| | | |].
- intros x y Same Domain Byte((Old&Snap) &Tables&Word);split.
{ split;[|exact(Ycg en x y bs tx Snap(Y0s x y bs tx(f_equal fst Same)Domain Byte))].
apply(Y49 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yeg x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+intros X V;exact(proj1(proj2(Yuh x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x(_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Old&Snap) & (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ destruct Old as(Rows&Place&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(Ycg en x y bs tx Snap(Y9S x y bs pl rows n bo arr tx log builder msg fence first _ Tables(fun _ _ W=>W)Dom Byte _)).
intros h a Hh _ End _ _;unfold Yn in Ptr,Hh;rewrite Ptr in Hh;injection Hh as<-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1 Work)Before After Rows Cache)as(Ry&Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_&_&_&h&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
apply(Yhn x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+exact(Ysn x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+intros X V;exact(proj1(Yxq x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At((Old&Snap) &Tables&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(late_reached _ _ _ _ _ Late Seen _ _ Run)as Time.
pose proof(Yeg x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycc en z bs tx msg fence first).
{ intros X V;exact(Ya3 x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (YcL bs key \/Yh9 z bs tx msg fence first key)).
{ destruct(YPS en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YoM en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YoM en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycc z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YXe input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+intros X V;exact(proj1(Y9Q input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(YhrI input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Rel&_).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows&Cache).
pose proof Tz as(Rm&Ix&_).
assert(Mode:account_key_phase true z tx key/\Yfm z bs key \/Yfr z tx 8 20 key/\Yfr z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:Yec z bs tx key).
{ destruct Sep as[Small|Hi];[exact(Q0u.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(Ygl z bs tx key Ix Look).
- right;exact(Ygs6 z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(Ycg en z y bs tx(Yd3 en x z bs tx eq_refl Snap) (Y3n input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(YiQv input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb D(fun p u=>YiUC input ctxt initial k en p u D Root)Map Root Seen Releases Saved(conj Cache Rows)Before After Sponge Work Mode Addr Run Time)as(Cy&Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen((Old&Snap) &Ready&Word)Run.
pose proof(Ynz en u move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(YcL bs key \/Yh9 u bs tx msg fence first key)).
{ destruct(YL7 en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(YoM en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(YoM en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
pose proof Old as(Rows&Placed&Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:YoB tx key \/Yh9 u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm&Ix&Floors&Links).
destruct(YgxI u last bs pl rows n bo arr tx log builder msg fence first rv key(path_mapped _ _ _ _ M Seen)Rm Ix Floors Links Order K Before After J C A ReadTx Run)as(Post&Idx&Order2&Links2&Pass&_&Early).
split.
{ destruct(Ylq u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiUB bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span Gap Order High After(conj Rm(conj Ix(conj Floors Links)))K Rows Cache A Read Run)as(Scommit&Rend&Cend).
split;[|exact(Ycg en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(Yhn u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))). }
intros e At.
destruct(YftE en e(proj1 M)At)as(site&caller&args&ls&rt&ols&ort&Ac&Here&En&Rd&Eq&Role).
assert(Pc:P caller).
{ destruct Role as[(-> &_)|(tail& -> &_)];[exact(conj(conj Initial(Yji en bs tx))(conj Live(fun X V=>V)))|exact(All _ _ Ac eq_refl)]. }
destruct Pc as(((_&Place&Pref) &_) &Tables&_).
assert(Fe:Yl e=Yl caller)by(subst e;reflexivity).
destruct(Yp8 caller e ws item kb bs pl rows n bo arr tx log builder msg fence first Fe(conj Place Pref))as(Pe& (Q&_)).
split;[exact Pe|].
destruct Q as(q&_&_&_&_&W);split;[exact(proj1 W)|].
destruct Tables as((hp&_&_&_&_&_&Lm&A1&A2&A3&A4&A5&Bs&_) &_).
split;[|lia].
exact(eq_trans(f_equal(fun st:state 64 HostMemory.HostMemory=>FLOOKUP(globals st)(strlit "bs"))Fe)Bs).
Qed.
End Move.
End Qdf0.
Module Qdf1.
Import lemmas.
Import asm.
Import HostMemory.
Import QdU QmG QFC.
Import SiteTracker Qab QrB QpX Qdu Qav.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QCN QdE QgW QBK QKx Qb3 QFw Qgf QeB Qat QZ QT Qag Qaw QcK Qao Qbj QaV QaG Qah Qa8 Qni QaE Qxn Qce Qbg QQ QbO Qa9 Qac Qai Qbn Qdh QdD Qzj Qaf QsM QJ Qb0 QHx QY QN Qar Qdm QG Qay Qbx QlU Qkf Qau Qtk Ql9 Qjz QJJ Qra QIx QhM QCK QIX Qjl QOu Qav QnM Qim QdcN Qdew Qdf0.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation move:= (Yh guestFn_move_ether).
Definition read_prologue_users:list funname:=Eval vm_compute in List.filter(fun f=>negb(bool_decide(f=strlit "move_ether")))(Nat.iter 24(fun l=>List.map fst(List.filter(fun it=>in_list l(fst it) ||negb(Qav.excludes_site(fun _=>false)(fun f=>negb(in_list l f))(fst(snd(snd it)))))(functions guestAst)))[strlit "get_account_optional"]).
Definition read_prologue_reach f:=in_list prologue_family f&&negb(in_list read_prologue_users f).
Example prologue_read_table:forallb(YtM[strlit "move_ether"]read_mark read_prologue_reach)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prologue_read_root:Qav.excludes_site read_mark read_prologue_reach prologue=true.
Proof. vm_compute;reflexivity. Qed.
Theorem quiet_prologue_reads {F}{Seen:state 64 F->Prop}(en:state 64 F)ev msg:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yj en ev 112=panSem.Word msg ->memaddrs en(msg+n2w 136)%w ->YiO en msg ->all_reads Seen prologue en.
Proof.
intros C Ev D Cell Dm Quiet.
refine(all_through Seen[strlit "move_ether"]read_prologue_reach prologue en prologue_read_table prologue_read_root C _).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
exfalso;exact(Yhqw en s site args ev msg C Ev D Cell Dm Quiet Visit Here).
Qed.
Section TrackCache.
Context(cacheTag:Ygv).
Theorem prologue_reads buf ws X kb input ctxt s0 k lower en ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Ydh cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ya5 start ws ->Step en ->late_run lower prologue en ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybw en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient -> (YcL bs sender \/Yh9 en bs tx anchor fence first sender) -> (YcL bs recipient \/Yh9 en bs tx anchor fence first recipient) ->all_reads(placed_at ws bs)prologue en.
Proof.
intros builder Step D start U P Pro Layout Old Late Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good QdE.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YBH input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YGr input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yz5 start st M(Yab _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlJ;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yaj _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite(proj2(Yaj _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(all_through(placed_at ws block) [strlit "move_ether"]read_prologue_reach prologue en prologue_read_table prologue_read_root(YJ _ _(proj1 M)_ _ Pro)_).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QKx.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y33 en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycm en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeg en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
pose proof(Yuh en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycc en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,YcL block key \/Yh9 en block tx anchor fence first key ->YcL block key \/Yh9 m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(YoM en m _ _ _ _ _ _ Preserve K)]. }
assert(Input:Ydh cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(Yvv cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_&item&address&inner&Place&Gap0&JGap&High&Rows&Sep).
assert(Gap:YsA j inner item).
{ intros b0 len c size[(-> & ->)|(q0&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
exact(transfer_reads_placed input ctxt s0 k ws item inner m lower buf address(Yrz tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient D At Layout Gap AfterKey(conj Rows Place)Initial U P(late_reached _ _ _ _ _ Late Move)Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)).
Qed.
End TrackCache.
End Qdf1.
Module Qdf2.
Import byte.
Import QIh Qaj QmG QFC QrB Qsx QpX Qdu Qav QdD QlU Qkf Qau QCK Qxp Qjt Qbs Qtk.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QJO QJP QFp Qat Qjd QbL QaE Qb0 QKJ QBc QmM QNw QNx QNm QNy QfL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QHE QzQ QNu QJb QAB QdU QZ QT QU QLI QE8 QLA QOI Qaa Qao Qbj QaG Qah QQ Qac QyU Qai QJ Qab QBa QY QN Qdm QG Qae Qba Qra QHl QIx QN2 QMD Qag Qch QcK QxH Qb3 QEF Qaf Qhg QAI Qaq QjZ Qkz.
Import SiteTracker Qpv Qud QA3 QDI Qas Qjz QbO.
Import Qw0 QOc QOu QhM Qjl QCL Qav QnM Qim QdcN Qu2 Qdew Qdf0 Qdf1.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Yia:=(Yh guestFn_frame_start).
Definition account_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "get_account_optional"].
Definition read_safe f:=negb(in_list account_users f).
Example read_safe_closed:forallb(YaG read_mark read_safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ready_lexical {F}{Seen:state 64 F->Prop}(names:list funname)(root:prog 64)(s:state 64 F):code s=Yi ->excludes_site read_mark(fun f=>named names f||read_safe f)root=true -> (forall f c x args b ls rt,named names f=true ->lreach root s c x ->YN c f args ->QJ.entry_call x f args b ls rt ->all_reads Seen b(set_locals ls(dec_clock x))) ->all_reads Seen root s.
Proof.
intros C O All e At.
destruct(Ykq read_mark(named names)read_safe read_safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))as(f&c&x&args&b&ls&rt&N&L&Here&En&In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Lemma frame_start_ready {Seen:S->Prop}(entry:S):code entry=Yi -> (forall p,reached Yia entry prologue p ->Yl p=Yl entry ->all_reads Seen prologue p) ->all_reads Seen Yia entry.
Proof.
intros C All.
refine(ready_lexical[strlit "frame_prologue"]Yia entry C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E& ->).
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qch.entry_body x _ _ _ _ _(YJ _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
Theorem open_ready {Seen:S->Prop}(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev -> (forall p child,reached Yfw z prologue p ->open_facts z p m child ->all_reads Seen prologue p) ->all_reads Seen Yfw z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(ready_lexical[strlit "frame_start"]Yfw z(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)as(op&opened&child&cr&Path&E&Msg&Tag&Open&Mx&G& -> &Act&C&_&_&Keep).
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Em)Fr ltac:(rewrite Ge;exact Ev)ltac:(rewrite Ge;exact Cur)ltac:(rewrite Ge;exact Ptr)Room Before Msg Tag Open G C Keep)as(Fc&_&_&_&Link&Upper&Lower&Hp&_).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
pose proof(Yaa _ _ _ _ L)as Rx.
pose proof(YbI _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=Yia)by(rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply frame_start_ready;[exact(proj1 Mx)|].
intros p Rp Ep.
change(Yl p=Yl x)in Ep.
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp)_).
pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(Yl p));rewrite Ep;exact Mx|].
split;[unfold YE;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold Yj;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold Yn;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
Qed.
Theorem open_quiet_ready {Seen:S->Prop}(z:S)m kd ev rec:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->memaddrs z(m+n2w 136)%w ->YiO z m ->all_reads Seen Yfw z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm(flag&Flag&Q).
refine(open_ready z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R(Mp&Act&Fc&Link&Upper&_).
assert(D:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
refine(quiet_prologue_reads p child m(proj1 Mp)Act _ Link ltac:(rewrite D;exact Dm)_).
{ exact(YfzB p child Mp Fc 112 ltac:(lia)ltac:(reflexivity)). }
exists flag;split.
- unfold Yj in*;rewrite Upper;[exact Flag|rewrite Yo by lia;lia].
- destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite<-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite Yo by lia;lia.
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem open_site_ready ws kb X input ctxt s0 k lower(z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yfw z ->late_run lower Yfw z ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya z(strlit "cm")m ->Ya z(strlit "kind")kd ->YiX z(strlit "csnap"::YfT) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->Y7 z ->empty_word z ->YH ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->Ydh cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw z bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->Yj z m 16=panSem.Word sender ->Yj z m 32=panSem.Word recipient ->Ycv bs tx msg fence first z sender ->Ycv bs tx msg fence first z recipient ->all_reads(placed_at ws bs)Yfw z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_ready z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R(Mp&Act&Fc&Link&Upper&Lower&Hp&op&opened&E&Mop&Open&G).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(YbJ _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:Ybw op bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yeg z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold Yx;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop))Open G ltac:(rewrite Me;exact Lower)Top)as(Switch&Te&J).
assert(Pass:Ycc z p bs tx msg fence first).
{ exact(Yfa z op p _ _ _ _ _(Ya3 z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:Ydh cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(YJu cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)Y0Y key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->Yj p m i=Yj z m i).
{ intros i I;unfold Yj;apply Upper;rewrite Yo by lia;lia. }
exact(prologue_reads cacheTag buf ws X kb input ctxt s0 k lower p child m bs pl rows n bo arr tx log msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)Work Placed(late_reached _ _ _ _ _ Late R)Act Fc Link Te ltac:(rewrite J,Ge;exact Journal) (eq_trans(Cells 16 ltac:(lia))From) (eq_trans(Cells 32 ltac:(lia))To) (YHm _ _ _ _ _ _ _(YgU z p _ _ _ _ _ sender Pass Sender)) (YHm _ _ _ _ _ _ _(YgU z p _ _ _ _ _ recipient Pass Recipient))).
Qed.
End Pins.
End Qdf2.
Module Qdf3.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdu QdM QJ Qaf Qaq Qbm Qaj QN SiteTracker QfC QaU.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG Qaf QJ Qaq QY Qbf QN QT QaW Qbm QaU QcK.
Import QpX SiteTracker Qdu Qab Qaj.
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
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QdU Qb3 Qd5 Qnn Qao QbR QbI QbF Qji Qsx QmG Qtz Qty Qtl QtA Qx0 QfL Qhy.
Import Qxf QtF.
Import QfR Qdm Qjl QhM Qmm Qyo Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat Qb1 QU Qan QaF FrameIterationWork Qa5 QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3 Qay.
Import Qrc Qqv Qo7 QcU Qgw Qr5 Qpe Qad Qah Qh0 Qbr Qac QT QaL QoM Qpn QaE QpN QsI QjP Qjg.
Import Qad Qao.
Import SiteTracker.
Import Qgp QdP Qcw QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN Qay QaE.
Import QU.
Import Qa5 Qjv QnS QkI QgA QfJ QmF Qae Qan QgG Qa3 QpW Qnf Qbr QaR Qkn Qb0 Qbg Qa8 QaV Qh0.
Import QT Qag Qch Qcl Qjd Qjt QlV QoS Qng Qo6 QaU QbO QaI Qac QnL QjS Qob Qaf QY Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm Qxc Qyd Qxl.
Import Qx6 IRBackCapBuilderShift QhM Qjl.
Import Qxx.
Import QdU Qb3 Qat Qd5 QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QeK QN QG.
Import QlU Qau QwJ Qkf QaW Qv1 Qb1 Qdm QAG QCQ QzV QSW QnM Qim QwP QHN.
Import Parameters.
Import Parameters SourceSemantics.
Import QHo QJp QIp QcW5 QdNH.
Import Qtk Q4j QcW2 Qud Q1B Qaw Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QeB QcMm QcRT QcTp QcOf QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QzQ QcMY QcOl QcRB QcVs Q6w QcVv QtP Q8r QeK QBc QcOM QBa Q4Z QcK QdMh QdMk QdMt Qmm QhM Qjl QdMe QdN1 QdNL QdNM QGQ Qkz QjZ QeN Qv1 QnM QdcN QwP Qbf QbYb QPE QGb Qbbu QQh QbYa QfJ Qbm Qjr Qa9.
Import Qha QaT Q4C QUg Qwf QLm QU Q1F QmM Q4S QfL Qay.
Import Qag Qpv QYz QTq Qa6 QgW Qah Q1E QmG Q3k Q3r QLX Qao Qaf Qb0 Q3Z Q3Y QlU Q3q QQx QbYZ Q4I Qb3 Qat Qb1 QT Qd5 Qan QaF Qcd QbR QbI QaE QaU Qqe QQ QbO QbF Qac QWy Qai Qaq QJ Qab Qaj Q1S Q1m Q23 QZm QAC QY QaL QN QG Qae Qad Qkf Qau Q3N Q5b QFk QUl Qdm Q45 Q0J QWT QSi Q5e Q5d Q5c.
Import QQW QaN SiteTracker QNl QRG Qu2 Qim Q1D Q0Q QVb QdU Ql9 QOQ.
Import QUX QCQ QP0 QAG.
Import byte.
Import Qjr QIJ QIh Qih QFC QBG QFi QpX Qdu Qbm Qbf QCN QBK QKx Qgf Qxn Qce Qa9 Qdh QdH QsM QHx Qar Qbx Ql9 QCK QIX Qxp Qbs QJO QKB QJP QMn QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QeB QLI QE8 QLA QOI Qni QyU QBa QOc QjZ QWb QiY QO7 QaN Qcd Qgv Qtk QgW QHo QGQ Qqe QJp QAC QIp.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QrB QoD Qnn Qsx QmG Qtz Qty Qtl QtA Qx0 Qhy Qxf QtF QfR Qdm Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qb1 QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qo7 Qr5 Qpe QaL QoM Qpn QpN QsI QjP Qgp QdP Qcw QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN Qay QaE QU Qa5 Qjv QnS QkI QgA QmF Qae QgG Qa3 QpW Qnf Qbr QaR Qkn Qbg Qa8 QaV Qh0 QT Qch Qjd Qjt QlV QoS Qng Qo6 QaU QaI QnL QjS Qob Qaf Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm.
Import Qxc Qyd Qx6 IRBackCapBuilderShift.
Import QhM Qjl Qxx Qb3 Qat.
Import Qd5 FrameIterationWork QbR QbI QbF Qji.
Import Qab QxE QtP Qgw QfL QqM QeK QlU Qau QwJ Qkf QaW Qv1 Qcl Qkz Qxl.
Import QCL QzV QU2 QnM Qim QwP QRq Qan QaF Qao Qah QfJ QQ QbO Qac Qai QJ Qaj QTt QY QN Qar QG Qad QAJ Q15 QdU QyU Q0p QFk QTN QES Qu2.
Import SiteTracker.
Import QVm Qag Qhb Qb0 Qcru QcC QHN Qdex Qdew Qdey Qdeu QQz QQW QCQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QHo Qb1 QJp QIp QcW5 QdNH.
Import QUX QQh Qa6.
Import QPE Qtk Q4j Qcd QcW2 QAC Qud Qae Qad Q1B Qaw QaN Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QeB QcMm QbO QcRT QcTp QcOf Qau QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW Qkf QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QgW QzQ QGb QLm QU QcMY QaU QfJ Qbm Qqe Qb0 QcOl QcRB QcVs Q6w QcVv QmM Q8r QrB QoD Qan Qnn Qa5 Qao QaE Qbr QaR QaI Qac Qaj Qsx QmG Qtz Qty Qtl QtA Qx0 QiH QhE QY Qhy Qj1 QT QaL Qxf QtF QfR.
Import Qyo Qxx.
Import QdU Qb3 Qat Qd5 QaF FrameIterationWork QbR QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QeK QN QG.
Import Qaf Qaq QBc QcOM QBa Q4Z Qay SiteTracker QcK QdMh QdMk QdMt Qmm QhM Qjl.
Import QdMe QdN1 QdNL QdNM Qdm QWT QlU QGQ Qkz QjZ QeN Qbf Qv1 QAG QQW QCQ QnM Qim QdcN Qu2 QwP QP0 QHN Qdez Qdf0 Qdew.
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
Import QCN Qjr QBK QA3 QIJ QIh QdU Qb3 Qih Qgf QeB Qat QT Qag QU Qaw Qan QaF QaV Qah Qa8 Qni QaE Qxn Qce Qbg QQ Qa9 Qac Qai Qdh Qaf QsM QJ Qb0 Qaj QmG QFC QHx QY QN Qdm SiteTracker QG Qay Qbx.
Import QEF Qab QBG QrB Qsx QFi QaW QpX Qdu QaU Qbm QdH Qaq Qbf QbO QhM QCK Qim.
Import SourceSemantics.
Import extra.
Import QIX Qjl QrB.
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
Import Qjr QcC QBK QdU QJN Qat Qb1 Qd5 Qnn QaF QbR QbI Qhy Qqe Qac Qai QJ Qb0 QcVK QcVM QmG QcVT QFC QeK QN Qar Qdm Qau QG Qae.
Import Qab QrB QFi QaW QpX Qdu QaU Qaq QbO SiteTracker QY QQ Qaf Qaw Qah QU QT QaE.
Import Qbf QBG QPE QbUv Qcl Qao Qcd Qbm QAJ QbF QdH Qaj QcK Qsx QhM QCK QdLI.
Import SourceSemantics.
Import Qjl QdLJ QdLK QdLL.
Import Parameters.
Import Qad Qb3 QA3 Qu2 Qim QP0 QRq QdcO QdcP QbYT Qch.
Import extra.
Import QdcQ QdcO Qdew Qdey Qdf0 QYy.
Local Opaque evaluate Yi guestAst.
  Section Site.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)(cut:N)(phrase:prog 64->bool)(callee:funname->bool).
Hypothesis M:mapped en.
Hypothesis Same:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Atom:forall a s o t,phrase a=true ->lreach root en a s ->evaluate(a,s)=(o,t) ->YaZ o ->cut<=clock t ->P s ->P t.
Hypothesis Calls:forall a f xs u b ls rt o t,callee f=true ->lreach root en a u ->YN a f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->cut<=clock t ->P call ->P t.
Lemma lexical_done p s o t:Ye9 phrase callee p=true ->lreach root en p s ->evaluate(p,s)=(o,t) ->YaZ o ->cut<=clock t ->P s ->P t.
Proof.
intros Ok At Run Flow Cut Ps.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Ms.
refine(YET p s P phrase callee Ms Same _ _ Ok o t Ps Run Flow).
- intros a Hit u r z Lex Pu E Fl;pose proof(YaP _ _ _ _(Yaa _ _ _ _ Lex))as Time.
rewrite Run,E in Time;cbn[snd]in Time;exact(Atom a u r z Hit(Yqu _ _ _ _ _ _ At Lex)E Fl ltac:(lia)Pu).
- intros a f xs Ok1 Here u b ls rt r z Lex Pu Enter E Fl.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Lex)Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Calls a f xs u b ls rt r z Ok1(Yqu _ _ _ _ _ _ At Lex)Here Enter E Fl ltac:(lia) (Same u(set_locals ls(dec_clock u))(path_mapped _ _ _ _ Ms(Yaa _ _ _ _ Lex))eq_refl eq_refl eq_refl Pu)).
Qed.
Lemma child_clock p(s:state 64 F)q u:child_run p s q u ->clock u<=clock s.
Proof.
destruct 1;cbn[set_var set_locals dec_clock set_clock clock];try lia;repeat match goal with E:evaluate _=_|-_=>apply evaluate_clock in E;cbn[set_var set_locals dec_clock set_clock clock]in E end;lia.
Qed.
  Theorem lexical_walk q u:Ye9 phrase callee root=true ->P en ->lreach root en q u ->cut<=clock u -> (Ye9 phrase callee q=true/\P u) \/exists a v,phrase a=true/\reached a v q u.
Proof.
intros Check Init At;induction At as[|p s q u At IH Step];intro Cut;[left;auto|].
pose proof(child_clock _ _ _ _(Yur _ _ _ _ Step))as Le.
destruct(IH ltac:(lia))as[(Ok&Ps)|(a&v&Hit&In)].
2:{ right;exists a,v;split;[exact Hit|exact(reached_child _ _ _ _ _ _ In(Yur _ _ _ _ Step))]. }
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Ms;pose proof At as Lex.
destruct(phrase p)eqn:Hit.
{ right;exists p,s;split;[exact Hit|exact(reached_child _ _ _ _ _ _(reached_root _ _)(Yur _ _ _ _ Step))]. }
left.
pose proof Step as Step0;destruct Step;cbn[Ye9]in Ok;rewrite Hit in Ok;repeat rewrite andb_true_iff in Ok.
- exact(conj Ok(Same s(set_var x val s)Ms eq_refl eq_refl eq_refl Ps)).
- exact(conj(proj1 Ok)Ps).
- exact(conj(proj2 Ok)(lexical_done _ _ _ _(proj1 Ok)(lrs _ _ _ _ _ _ Lex(l_seql _ _ _))H I Cut Ps)).
- destruct Ok as[A B];destruct(negb _);auto.
- exact(conj(proj2 Ok)(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- destruct Ok as[Ord Body];split;[cbn[Ye9];now rewrite Hit,Ord,Body|].
destruct H3 as[->|Next];[|subst r;pose proof(YfQ p Ord _ _ _ H2)as Exit;contradiction].
exact(lexical_done _ _ _ _ Body(lrs _ _ _ _ _ _ Lex(l_wbody _ _ _ _ H H0 H1))H2 I Cut(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- discriminate.
- destruct Ok as[K B];split;[exact B|].
pose proof(YbI _ _ _ _ f args _ _ _(Yaa _ _ _ _ At)(conj eq_refl eq_refl)H)as Inside.
refine(Same u(set_var key val(set_locals(locals s)u))(YI _ _ _ _ H0(path_mapped _ _ _ _ M Inside))eq_refl eq_refl eq_refl _).
exact(Calls _ f args s body ls rt _ u K Lex(conj eq_refl eq_refl)H H0 I Cut(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)).
Qed.
End Site.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem placed_dispatch input ctxt s0 k(s u:S)p ws bs item kb pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s p u ->Ya5 start ws ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yo1 s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ych u ws bs ->slab_seen u.
Proof.
intros D start Site At Work Ts(Place&Pref)Place2.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Lim:w2n bs<=w2n Yy/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs)).
{ pose proof Ts as(hp&_&_&_&_&_&L&A1&A2&A3&A4&A5&Bs&_);split;[lia|exact Bs]. }
pose proof(dispatch_ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pref)as Ws.
destruct(dispatch_slab input ctxt s0 k s ws bs D Site(proj2 Lim) (proj1 Lim)Work Place Ws)as(b2&w2&ch&nb&ki&li&Gb&Fo).
pose proof(dispatch_keys s u p(proj1(path_mapped _ _ _ _ M Site))At)as Keys.
destruct Fo as(W&Nb& (Ka&Kb&Kr) &_&_&_&_&_&_&_&Fr&Nw).
rewrite Ws in W;injection W as<-.
refine(placed_slab u ws bs nb Place2 _ _ _ _ Fr Nw(proj1 Lim)).
- rewrite Keys by(left;reflexivity);exact(proj2 Lim).
- rewrite Keys by(right;left;reflexivity);exact Ws.
- rewrite Keys by(right;right;left;reflexivity);exact Nb.
- split;[rewrite Keys by(right;right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;right;left;reflexivity);exact Kb|exact Kr]].
Qed.
Theorem move_entry_placed input ctxt s0 k sys ws item items address lo kb lower en bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys move en ->Ya5 start ws ->YsA log items item ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->late_run lower move en ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Step en ->all_reads(placed_at ws bs)move en.
Proof.
intros D start main builder Step Sys Site Work Gap U P Cut Live Journal Sender Recipient SR RR Old.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YBH input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YGr input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yz5 start st M(Yab _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlJ;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yaj _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite(proj2(Yaj _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(transfer_reads_placed input ctxt s0 k ws item items en lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient D Pro Work Gap AfterKey Old Live U P Cut Sponge Sender Recipient(YHm _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem destruct_move_placed input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in Ya5 boot ws ->YsA log items item ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt,reached Yz s opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Step x ->QJ.entry_call x(strlit "move_ether")args body ls rt ->late_run lower body(set_locals ls(dec_clock x)) ->all_reads(placed_at ws bs)body(set_locals ls(dec_clock x)).
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt Hit Eq At Here Old En Late.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yeg s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgnH input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydu opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Late with late_run _ _ ?st=>set(y:=st)in*end.
exact(move_entry_placed input ctxt initial k s ws item items address lo kb lower y bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Work Gap U P Late(Yeg x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgU x y bs tx msg fence first key(Ya3 x y bs tx msg fence first eq_refl)SR)RR(YI1 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
Theorem destruct_slab_any input ctxt s0 k(s h:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->late_run lower Yz s ->YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yva s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykp s bs tx msg fence first ev ->Ya5 start ws -> (forall c k,YV item c k ->YU log YP c k) -> (forall q,List.In q inner ->Yau(fun b len=>YcK s ev b len \/Yop ws item b len)q) -> (forall b len,YcK s ev b len ->forall c k,YV item c k ->YU b len c k) -> @Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner s ->reached Yz s opcode h ->Yl h=Yl s ->sees_slab opcode h.
Proof.
intros builder D start U P Site Fetch Late0 Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache Seed Hit Eq.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(destruct(evaluate(Yz,s))as[o0 z0]eqn:E0;exact(Late0 _ _ E0)).
pose proof(late_reached _ _ _ _ _ Late0 Hit)as Late.
pose proof(Ykj6 input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo D U P Site Fetch Cut Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache)as Writers.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof Handler as(Floor&Order&Handles).
pose proof Fields as(rt0&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f0&low&a0&b0& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&FieldsR&Linked) &_).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Ts in Ts0;injection Ts0 as<-.
assert(B:Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybw s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj FieldsR Linked))).
assert(Gap:YsA log inner item).
{ intros b1 len c size[(-> & ->)|(q&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b1 len(or_intror(or_intror Cell))Seg)as Away;unfold YU in*;tauto. }
assert(Fr:YH ev)by exact(proj1(proj1(YaM _ _ _ Nest))).
set(Step:=@Yya HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner)in*.
pose proof(@YI1 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Keep.
pose proof(@Y49 HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Move.
fold Step in Keep,Move.
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Startup)).
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Ywi L))Ev). }
assert(Same:forall x z:S,mapped x ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Step x ->Step z).
{ intros x z Mx G Dm Be0;apply(Move x z);refine(conj(f_equal snd G)(conj Dm(conj Be0 _)));intros;now rewrite(f_equal fst G:memory z=memory x). }
assert(Atom:forall q x o z,YN6 q=true ->lreach opcode h q x ->evaluate(q,x)=(o,z) ->YaZ o ->lower<=clock z ->Step x ->Step z).
{ intros q x o z Check L Bd Fl _;exact(Move x z(YgPJ h x z ev q o(proj1 Mh)(Active q x L)Fr Check L Bd Fl)). }
assert(Calls:forall q f xs u b1 ls rt o z,YCg f=true ->lreach opcode h q u ->YN q f xs ->QJ.entry_call u f xs b1 ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b1,call)=(o,z) ->Yah o ->lower<=clock z ->Step call ->Step z).
{ intros site f args x body ls rt o z Check L Here En call Bd Fl Lz Pc.
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
assert(Px:Step x)by(exact(Keep call x eq_refl Pc)).
unfold YCg in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb2 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Bd)as Eq1.
destruct(evaluate_invariants _ _ _ _ Bd)as(D1&_&B1&_).
refine(Move x z(conj(f_equal snd Eq1)(conj D1(conj B1 _)))Px);intros;now rewrite(f_equal fst Eq1:memory z=memory x).
+exact(Move x z(Y2v x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Bd Fl)Px).
+apply bool_decide_spec in Mask;subst f.
exact(Move x z(YWm x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Bd Fl)Px).
+apply YmZ in W.
pose proof((proj1(List.forallb_forall _ _))YgPK f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Bd Fl)as(v& ->).
exact(proj1(Writers h site f args x body ls rt v z Hit Eq W L Here Px En Bd Lz)). }
pose proof(Keep s h Eq Seed)as Ph.
refine(Qdf2.ready_lexical YlKO opcode h(proj1 Mh)YlKP _).
intros f c x args b1 ls rt Nf Ac0 Here En.
pose proof(Yaa _ _ _ _ Ac0)as Ac.
pose proof(YbI _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.
pose proof(path_mapped _ _ _ _ Mh Ac)as Mx.
pose proof(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 Eq B)as Bh.
assert(Lx:lower<=clock x).
{ destruct(evaluate(c,x))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);pose proof(late_reached _ _ _ _ _ Late Ac _ _ Ex);lia. }
unfold named,YlKO in Nf;cbn[existsb]in Nf;rewrite !orb_true_iff,!bool_decide_spec in Nf.
assert(Px:Step x).
{ destruct(lexical_walk opcode h Step lower YN6 YCg Mh Same Atom Calls c x destruct_checked Ph Ac0 Lx)as[(_&Px)|(a&v&Leaf&In)];[exact Px|].
rewrite(leaf_alone a v c x Leaf In)in Here;destruct(leaf_no_call a _ args Leaf Here). }
pose proof(fun p u At=>placed_dispatch input ctxt s0 k s u p ws bs item kb pl rows n bo arr tx log builder msg fence first D Site At Work Tables(proj2 Seed))as Seen.
assert(Sx:slab_seen x)by exact(Seen c x(reached_trans _ _ _ _ _ _ Hit Ac)(proj1(proj2 Px))).
pose proof(seen_frame x(set_locals ls(dec_clock x))Sx eq_refl)as Se.
destruct Nf as[->|[->|[->|Nf]]];[| | |discriminate Nf].
- intros t0 Rt.
refine(Seen _ t0(reached_trans _ _ _ _ _ _ Hit(reached_trans _ _ _ _ _ _ Inside Rt))_).
exact(proj1((destruct_move_placed input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a0 b0 lower D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal h c args x b1 ls rt Hit Eq Ac0 Here Px En(late_reached _ _ _ _ _ Late Inside))t0 Rt)).
- rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En);exact(alive_seen(set_locals ls(dec_clock x)) (proj1 Mx)Se).
- rewrite(Qch.entry_body x _ _ _ _ _(proj1 Mx)En);exact(get_account_seen(set_locals ls(dec_clock x)) (proj1 Mx)Se).
Qed.
End Qdf3.
Module Qdf4.
Import asm.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import QbF Qao Qac Qjr QiY Qas Qbl Qab.
Import extra.
Import QeR Qak QbI0 Qbm QfK Qfd QbO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbI0 Qat QT QU Qao QQ Qha QbF Qab Qbl QN Qau QaT QYy.
Import Parameters.
Import SourceSemantics.
Import extra.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QbI5 QZY QbI0 QrA Qat QfK QU Qet QbI Qbm QQ QbO QbF Qfd Qac Qai QJ Qab Qaj Qbl QY QN QG Qas QYy QbW6 QbW7.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QZY Qat QT QU Qao QbI QQ QbF Qac QeN QJ Qab Qaj QN Qau QdY Qak QYy.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbIB QbT1 Qat QT QU QiP Qet QbI QQ QbF Qac Qai QJ Qab Qaj Qbl QY QN QG QdY Qak Qas QYy QbW6 QbW7 QbWM.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Q1E QmG Q3k QnN Q3r Q4I.
Import QLX Q3Z Q3Y Q3q QWy Q1S Q1m Q23 QZm Q3N Q5b QQx Qha Qaj Qbl QaT Q4C QUg QGb Qtk QUX QQh Qbm Qud Qa6 QlU Qkf Qau QLm QT QU QbI Qqe QbO QbF Qac Qai Qab Q1F QmM Q4S QfL QY Qas Qat QYz QiP Qao QQ Qaq QJ QAC Qpv QN QG Qak QFk QUl Q45 Q0J QWT QSi Q5e Q5d Q5c QAG.
Import QQW QaN SiteTracker QNl QRG Qu2 Q1D Q0Q QVb QdU QOQ.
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
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QdU Qao QbI QbF Qji Qsx QmG Qtz Qty Qtl QtA Qx0 QfL.
Import Qxf QtF.
Import QfR Qjl Qmm Qyo Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QU FrameIterationWork Qa5 QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qh0 Qbr Qac QT QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import QU.
Import Qa5 QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qh0.
Import QT Qjd Qjt QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qak QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qat FrameIterationWork QbI QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import QlU Qau QwJ Qkf Qv1 QAG QCQ QzV QSW QnM QwP QHN.
Import byte.
Import Qjr QIh QFC QpX Qdu Qbm QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx Qbl QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ QWb QiY QO7 QaN Qgv Qtk QHo QGQ Qqe QJp QAC QIp.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD Qsx QmG Qtz Qty Qtl QtA Qx0 Qxf QtF QfR Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qaj QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qr5 Qpe QoM Qpn QpN QsI QjP Qao.
Import SiteTracker QdP Qcw QaX.
Import QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN QU Qa5 QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qh0 QT Qjd Qjt QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qak QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm.
Import Qxc Qyd Qx6 IRBackCapBuilderShift.
Import Qjl Qxx QdU Qat.
Import FrameIterationWork QbI QQ QbF Qji Qai.
Import QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas QlU Qau QwJ Qkf Qv1 Qkz.
Import QCL QzV QU2 QnM Qu2 QwP QRq QES.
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
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QdU Qao QbI QbF Qji Qsx QmG Qtz Qty Qtl QtA Qx0 QfL.
Import Qxf QtF.
Import QfR Qjl Qmm Qyo Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QU FrameIterationWork Qa5 QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qh0 Qbr Qac QT QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import QU.
Import Qa5 QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qh0.
Import QT Qjd Qjt QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qak QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qat FrameIterationWork QbI QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import QlU Qau QwJ Qkf Qv1 QAG QCQ QzV QSW QnM QwP QHN.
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
Import Qao QfJ QQ QbO Qac Qai QJ Qaj QTt QY QN QG Q15 QdU QyU Q0p QFk QTN QES Qu2.
Import SiteTracker.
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
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QdU Qao QbI QbF Qji Qsx QmG Qtz Qty Qtl QtA Qx0 QfL.
Import Qxf QtF.
Import QfR Qjl Qmm Qyo Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QU FrameIterationWork Qa5 QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qh0 Qbr Qac QT QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import QU.
Import Qa5 QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qh0.
Import QT Qjd Qjt QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qak QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qat FrameIterationWork QbI QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import QlU Qau QwJ Qkf Qv1 QAG QCQ QzV QSW QnM QwP QHN.
Import byte.
Import Qjr QIh QFC QpX Qdu Qbm QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx Qbl QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ QWb QiY QO7 QaN Qgv Qtk QHo QGQ Qqe QJp QAC QIp.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QrB QoD Qsx QmG Qtz Qty Qtl QtA Qx0 Qxf QtF QfR Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qaj QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qr5 Qpe QoM Qpn QpN QsI QjP Qao.
Import SiteTracker QdP Qcw QaX.
Import QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN QU Qa5 QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qh0 QT Qjd Qjt QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qak QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm.
Import Qxc Qyd Qx6 IRBackCapBuilderShift.
Import Qjl Qxx QdU Qat.
Import FrameIterationWork QbI QQ QbF Qji Qai.
Import QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas QlU Qau QwJ Qkf Qv1 Qkz.
Import QCL QzV QU2 QnM Qu2 QwP QRq QES.
Import Parameters SourceSemantics.
Import Qao QfJ QQ QbO Qac Qai QJ Qaj QTt QY QN QG Q15 QdU QyU Q0p QFk QTN QES Qu2.
Import SiteTracker.
Import QVm Qdew Qdeu QQz Qcru.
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
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QdU Qao QbI QbF Qji Qsx QmG Qtz Qty Qtl QtA Qx0 QfL.
Import Qxf QtF.
Import QfR Qjl Qmm Qyo Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QU FrameIterationWork Qa5 QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qh0 Qbr Qac QT QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import QU.
Import Qa5 QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qh0.
Import QT Qjd Qjt QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qak QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qat FrameIterationWork QbI QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import QlU Qau QwJ Qkf Qv1 QAG QCQ QzV QSW QnM QwP QHN.
Import Parameters.
Import Parameters SourceSemantics.
Import QHo QJp QIp QcW5 QdNH.
Import Qtk Q4j QcW2 Qud QdY Q1B Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QcRT QcTp QcOf QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QzQ QcMY QcOl QcRB QcVs Q6w QcVv QtP Q8r QBc QcOM QBa Q4Z QcK QdMh QdMk QdMt Qmm Qjl QdMe QdN1 QdNL QdNM QGQ Qkz QjZ QeN Qv1 QnM QdcN QwP QeR QbYb QGb Qbbu QQh QbYa QfJ Qbm Qfd Qjr.
Import Qha Qbl QaT Q4C QUg Qwf QLm QU Q1F QmM Q4S QfL.
Import QiP Qpv QYz QTq Qa6 Q1E QmG Q3k QnN Q3r QLX Qao Q3Z Q3Y Qak QlU Q3q QQx QbYZ Q4I Qat QT QbI Qqe QQ QbO QbF Qac QWy Qai Qaq QJ Qab Qaj Q1S Q1m Q23 QZm QAC QY QN QG Qas Qkf Qau Q3N Q5b QFk QUl Q45 Q0J QWT QSi Q5e Q5d Q5c.
Import QQW QaN SiteTracker QNl QRG Qu2 Q1D Q0Q QVb QdU QOQ.
Import QUX QCQ QP0 QAG.
Import byte.
Import Qjr QIh QFC QpX Qdu Qbm QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx Qbl QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ QWb QiY QO7 QaN Qgv Qtk QHo QGQ Qqe QJp QAC QIp.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QrB QoD Qsx QmG Qtz Qty Qtl QtA Qx0 Qxf QtF QfR Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qr5 Qpe QoM Qpn QpN QsI QjP QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN QU Qa5 QnS QkI QgA QmF QgG Qa3 QpW Qbr QaR Qkn Qh0 QT Qjd Qjt QoS Qng Qo6 QaI QnL QjS Qob Qoj Qak QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm.
Import Qxc Qyd Qx6 IRBackCapBuilderShift.
Import Qjl Qxx Qat.
Import FrameIterationWork QbI QbF Qji.
Import Qab QxE QtP Qgw QfL QqM QdY Qas QlU Qau QwJ Qkf Qv1 Qkz.
Import QCL QzV QU2 QnM QwP QRq Qao QfJ QQ QbO Qac Qai QJ Qaj QTt QY QN QG Q15 QdU QyU Q0p QFk QTN QES Qu2.
Import SiteTracker.
Import QVm Qcru QHN Qdex Qdew Qdey Qdeu QQz QQW QCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import Qfd QfK Qaq Qac QeR Qbm.
Import RunInvCont QiP.
Import SiteEm QiY PlacedSites Ql1 HandlerFam3 Qul CoreSites2 Qas SiteTracker QiQ Qak Qaj QuG QjF Qn5 Qa6 QeN QqW Qj9 Qws QaP QoA Qbb Qo0 CoreSites3 Qro Qj6.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDv QDC QZB QQ QEL Qj6 QeN.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdu QJ Qaq Qbm Qaj QN SiteTracker QfC.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG QJ Qaq QY QN QT Qbm QcK Qak.
Import QpX SiteTracker Qdu Qab Qaj.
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
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QdU Qao QbI QbF Qji Qsx QmG Qtz Qty Qtl QtA Qx0 QfL.
Import Qxf QtF.
Import QfR Qjl Qmm Qyo Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QU FrameIterationWork Qa5 QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
Import Qrc Qqv QcU Qgw Qr5 Qpe Qh0 Qbr Qac QT QoM Qpn QpN QsI QjP Qjg.
Import Qao.
Import SiteTracker.
Import QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN.
Import QU.
Import Qa5 QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qh0.
Import QT Qjd Qjt QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qak QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm Qxc Qyd.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qat FrameIterationWork QbI QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import QlU Qau QwJ Qkf Qv1 QAG QCQ QzV QSW QnM QwP QHN.
Import Parameters.
Import Parameters SourceSemantics.
Import QHo QJp QIp QcW5 QdNH.
Import Qtk Q4j QcW2 Qud QdY Q1B Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QcRT QcTp QcOf QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QzQ QcMY QcOl QcRB QcVs Q6w QcVv QtP Q8r QBc QcOM QBa Q4Z QcK QdMh QdMk QdMt Qmm Qjl QdMe QdN1 QdNL QdNM QGQ Qkz QjZ QeN Qv1 QnM QdcN QwP QeR QbYb QGb Qbbu QQh QbYa QfJ Qbm Qfd Qjr.
Import Qha Qbl QaT Q4C QUg Qwf QLm QU Q1F QmM Q4S QfL.
Import QiP Qpv QYz QTq Qa6 Q1E QmG Q3k QnN Q3r QLX Qao Q3Z Q3Y Qak QlU Q3q QQx QbYZ Q4I Qat QT QbI Qqe QQ QbO QbF Qac QWy Qai Qaq QJ Qab Qaj Q1S Q1m Q23 QZm QAC QY QN QG Qas Qkf Qau Q3N Q5b QFk QUl Q45 Q0J QWT QSi Q5e Q5d Q5c.
Import QQW QaN SiteTracker QNl QRG Qu2 Q1D Q0Q QVb QdU QOQ.
Import QUX QCQ QP0 QAG.
Import byte.
Import Qjr QIh QFC QpX Qdu Qbm QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx Qbl QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ QWb QiY QO7 QaN Qgv Qtk QHo QGQ Qqe QJp QAC QIp.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QrB QoD Qsx QmG Qtz Qty Qtl QtA Qx0 Qxf QtF QfR Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qr5 Qpe QoM Qpn QpN QsI QjP QdP Qcw QaX QiV Qkc QcF Qkq QcU Qjw Qtg Qjg QrX QrO QrM QrN QU Qa5 QnS QkI QgA QmF QgG Qa3 QpW Qbr QaR Qkn Qh0 QT Qjd Qjt QoS Qng Qo6 QaI QnL QjS Qob Qoj Qak QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm.
Import Qxc Qyd Qx6 IRBackCapBuilderShift.
Import Qjl Qxx Qat.
Import FrameIterationWork QbI QbF Qji.
Import Qab QxE QtP Qgw QfL QqM QdY Qas QlU Qau QwJ Qkf Qv1 Qkz.
Import QCL QzV QU2 QnM QwP QRq Qao QfJ QQ QbO Qac Qai QJ Qaj QTt QY QN QG Q15 QdU QyU Q0p QFk QTN QES Qu2.
Import SiteTracker.
Import QVm Qcru QHN Qdex Qdew Qdey Qdeu QQz QQW QCQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QHo QJp QIp QcW5 QdNH.
Import QUX QQh Qa6.
Import Qtk Q4j QcW2 QAC Qud Q1B QaN Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QbO QcRT QcTp QcOf Qau QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW Qkf QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QzQ QGb QLm QU QcMY QfJ Qbm Qqe QcOl QcRB QcVs Q6w QcVv QmM Q8r QrB QoD Qa5 Qao Qbr QaR QaI Qac Qaj Qsx QmG Qtz Qty Qtl QtA Qx0 QiH QhE QY Qj1 QT Qxf QtF QfR.
Import Qyo Qxx.
Import QdU Qat FrameIterationWork QbI QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import Qaq QBc QcOM QBa Q4Z SiteTracker QcK QdMh QdMk QdMt Qmm Qjl.
Import QdMe QdN1 QdNL QdNM QWT QlU QGQ Qkz QjZ QeN Qv1 QAG QQW QCQ QnM QdcN Qu2 QwP QP0 QHN Qdez Qdew.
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
Import Qjr QA3 QIh QdU Qat QT QU QQ Qac Qai QJ Qaj QmG QFC QY QN SiteTracker QG.
Import QEF Qab QrB Qsx QpX Qdu Qbm Qaq QbO QCK.
Import SourceSemantics.
Import extra.
Import Qjl QrB.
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
Import Qjr QdU Qat QbI Qqe Qac Qai QJ QcVK QcVM QmG QcVT QFC QN Qau QG.
Import Qab QrB QpX Qdu Qaq QbO SiteTracker QY QQ QU QT.
Import Qao Qbm QbF Qaj QcK Qsx QCK QdLI.
Import SourceSemantics.
Import Qjl QdLJ QdLK QdLL.
Import Parameters.
Import QA3 Qu2 QP0 QRq QdcO QdcP.
Import extra.
Import QdcQ QdcO Qdew Qdey QYy.
Import QbI5 QbW7 QbW6 QP0 QVm Qdey Qdez QEQ Qdf3.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation stop:=(panLang.Return(panLang.Const(n2w 0))).
Lemma dec_run {F} key sh f es q(s:state 64 F)b ls rt val z r t:QJ.entry_call s f es b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->shape_of val=sh ->shape_of val=rt ->evaluate(q,set_var key val(set_locals(locals s)z))=(r,t) ->exists t',evaluate(DecCall key sh f es q,s)=(r,t') /\Yl t'=Yl t.
Proof.
intros(vs&A&L&Ck)R Sh Rt Q.
rewrite evaluate_eqn;cbn[evaluate_body].
rewrite A,L.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,R.
rewrite(bool_decide_eq_true_2 _ Sh),(bool_decide_eq_true_2 _ Rt);cbn[andb].
rewrite Q;eexists;split;reflexivity.
Qed.
Lemma stop_run {F}(s:state 64 F):exists t,evaluate(stop,s)=(Some(panSem.Return(ValWord(n2w 0))),t) /\Yl t=Yl s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body eval].
lazymatch goal with|-context[if ?c then _ else _]=>destruct c eqn:Sz end;[eexists;split;reflexivity|exfalso;revert Sz;vm_compute;discriminate].
Qed.
Lemma var_run {F}(s:state 64 F)key val:FLOOKUP(locals s)key=Some val ->shape_of val=One ->exists t,evaluate(panLang.Return(panLang.Var Local key),s)=(Some(panSem.Return val),t) /\Yl t=Yl s.
Proof.
intros L O;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite L,O.
lazymatch goal with|-context[if ?c then _ else _]=>destruct c eqn:Sz end;[eexists;split;reflexivity|exfalso;revert Sz;vm_compute;discriminate].
Qed.
Lemma one_word(v:v 64):shape_of v=One ->exists w,v=ValWord w.
Proof. destruct v as[[w]| |];cbn;intro E;[now exists w|discriminate E|discriminate E]. Qed.
Lemma bind_inv {F} root(e:state 64 F)k sh f args tl s q u:lreach root e(DecCall k sh f args tl)s ->lreach(DecCall k sh f args tl)s q u -> (q=DecCall k sh f args tl/\u=s) \/exists body ls rt val z,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh/\shape_of val=rt/\ lreach root e tl(set_var k val(set_locals(locals s)z)) /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intros P R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
pose proof(lrs _ _ _ _ _ _ P L)as P'.
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[first[reflexivity|eassumption|symmetry;eassumption]|split;[first[eassumption|reflexivity|symmetry;eassumption]|split;eassumption]]]].
Qed.
Section Walk.
Context(h:S)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first ws:word 64)(item:table_instance)(kb:word 64).
Definition fine(s:S):Prop:=(exists a b,Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s) /\ Yo1 s ws item kb bs pl rows n bo arr tx log builder msg fence first/\Yad s ev.
Lemma fine_frame(s t:S):Yl t=Yl s ->fine s ->fine t.
Proof.
intros E((a&b&B) &C&Bf);split;[exists a,b;exact(Ygr h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E B)|].
split;[exact(Yp8 s t ws item kb bs pl rows n bo arr tx log builder msg fence first E C)|exact(Yed s t ev(f_equal(@Yx _)E)Bf)].
Qed.
Lemma fine_phrase stmt(s t:S)fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaZ r ->fine s ->fine t.
Proof.
intros Ck M E Lf((a&b&B) &C&Bf).
pose proof B as(N&_&LF&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
split;[exists a,b;exact(YP0 h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b stmt fuel r Ck M B E Lf)|].
split;[exact(YgJz ws item kb bs pl rows n bo arr tx log builder msg fence first stmt s t ev rec fuel r Ck M Fr(proj1 LF)E Lf C)|].
exact(proj2(Ys7 stmt s t ev rec fuel r Ck M Fr(conj(proj1 LF)Bf)E Lf)).
Qed.
Context(body:prog 64)(Mh:mapped h).
Lemma lexical_mapped p(s:S):lreach body h p s ->mapped s.
Proof. intro L;exact(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ L)). Qed.
Lemma walk_bind key sh f es q(s:S)c y g args:lreach body h(DecCall key sh f es q)s ->fine s ->lreach(DecCall key sh f es q)s c y ->YN c g args ->Yel(effect_function YcP 3)(DecCall key sh f es stop)=true ->bool_decide(g=f)=false ->exists val z,let u:=set_var key val(set_locals(locals s)z)in shape_of val=sh/\fine u/\lreach body h q u/\lreach q u c y.
Proof.
intros L Fi At Here Ck Ne.
destruct(bind_inv body h key sh f es q s c y L At)as[(-> & ->)|(b&ls&rt&val&z&En&Run&Sh&Rt&L2&At2)].
{ exfalso;refine(eq_true_false_abs _ _ Ne);apply bool_decide_spec;destruct Here as[E _];first[exact E|exact(eq_sym E)]. }
exists val,z;cbv zeta;split;[exact Sh|split;[|split;[exact L2|exact At2]]].
set(u:=set_var key val(set_locals(locals s)z))in*.
destruct(stop_run u)as(t1&R1&F1).
destruct(dec_run key sh f es stop s b ls rt val z _ t1 En Run Sh Rt R1)as(t&R&F2).
refine(fine_frame t u(eq_sym(eq_trans F2 F1))(fine_phrase _ s t 3 _ Ck(lexical_mapped _ _ L)R Logic.I Fi)).
Qed.
Lemma walk_mask key es q(s:S)c y g args:lreach body h(DecCall key One(strlit "to_address_masked")es q)s ->fine s ->lreach(DecCall key One(strlit "to_address_masked")es q)s c y ->YN c g args ->bool_decide(g=strlit "to_address_masked")=false ->exists val z,let u:=set_var key val(set_locals(locals s)z)in fine u/\Ya u key(ev+n2w 240)%w/\lreach body h q u/\lreach q u c y.
Proof.
intros L Fi At Here Ne.
destruct(bind_inv body h key One _ es q s c y L At)as[(-> & ->)|(b&ls&rt&val&z&En&Run&Sh&Rt&L2&At2)].
{ exfalso;refine(eq_true_false_abs _ _ Ne);apply bool_decide_spec;destruct Here as[E _];first[exact E|exact(eq_sym E)]. }
exists val,z;cbv zeta.
set(u:=set_var key val(set_locals(locals s)z))in*.
assert(Lu:FLOOKUP(locals u)key=Some val)by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key))as[_|Bad];[reflexivity|contradiction]).
pose proof(lexical_mapped _ _ L)as Ms.
destruct(var_run u key val Lu Sh)as(t1&R1&F1).
destruct(dec_run key One _ es _ s b ls rt val z _ t1 En Run Sh Rt R1)as(t&R&F2).
destruct Fi as((a&bb&B) &C&Bf).
destruct(YgK6 ws item kb bs pl rows n bo arr tx log builder msg fence first _ s s t h root stack ev rec tail l a bb key One es _ _ C Ms(reached_root _ s)B R Logic.I)as(v&last&_&_&Bv&Cv&_&Bfv&Av&_&Rv&Fv).
destruct(var_run v key(ValWord(ev+n2w 240)%w)Av eq_refl)as(t2&R2&F3).
rewrite R2 in Rv;injection Rv as Ev<-.
split;[|split;[unfold Ya;rewrite Lu;f_equal;exact(eq_sym Ev)|split;[exact L2|exact At2]]].
refine(fine_frame v u _ _);[exact(eq_trans(eq_sym(eq_trans F2 F1))(eq_trans Fv F3))|].
split;[exists a,bb;exact Bv|split;[exact Cv|exact(Bfv Bf)]].
Qed.
Lemma walk_phrase p q(s:S)c y g args:Yel(effect_function YcP 3)p=true ->hasc g p=false ->lreach body h(Seq p q)s ->fine s ->lreach(Seq p q)s c y ->YN c g args ->exists u,evaluate(p,s)=(None,u) /\fine u/\lreach body h q u/\lreach q u c y.
Proof.
intros Ck No L Fi At Here.
destruct(tseq body h p q s c y L At)as[(-> & ->)|[In|(u&R&L2&At2)]].
- contradiction Here.
- exfalso;exact(Ygf _ _ _ _ _ _ In Here No).
- exists u;split;[exact R|split;[exact(fine_phrase p s u 3 None Ck(lexical_mapped _ _ L)R Logic.I Fi)|split;[exact L2|exact At2]]].
Qed.
Lemma walk_warm ck w start lower q(s:S)c y g args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body h ->(forall p u,reached body h p u ->lower<=clock u) ->hasc g(YB5 ck)=false ->lreach body h(Seq(YB5 ck)q)s ->fine s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck w ->lreach(Seq(YB5 ck)q)s c y ->YN c g args ->exists u,fine u/\Y7 u/\locals u=locals s/\lreach body h q u/\lreach q u c y.
Proof.
intros M0 Bs U P Root Late No L Fi Ad Cw At Here.
destruct(tseq body h _ q s c y L At)as[(-> & ->)|[In|(u&R&L2&At2)]].
- contradiction Here.
- exfalso;exact(Ygf _ _ _ _ _ _ In Here No).
- pose proof(lexical_mapped _ _ L)as Ms.
assert(Site:reached body h(YB5 ck)s)by(eapply reached_child;[exact(Yaa _ _ _ _ L)|apply seq_left_run]).
pose proof(YKg start s lower ck M0 Bs U P(reached_trans _ _ _ _ _ _ Root Site)(Late _ _ Site))as Ar.
destruct Fi as((a&b&B) &C&Bf).
destruct(YM6 s u h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b w ck Ar Ms B Ad Cw R)as(Loc&Ar2&_&Keep&aa&ak&B2).
exists u;split;[split;[exists aa,ak;exact B2|split;[|exact(Keep Bf)]]|split;[exact Ar2|split;[exact Loc|split;[exact L2|exact At2]]]].
exact(YgK9 s u h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b w ck ws item kb Ms B C Ad Cw R).
Qed.
Lemma walk_extend start q(s:S)c y g args:panSem.code start=Yi ->reached QG.entry_call start body h ->hasc g YAx=false ->lreach body h(Seq YAx q)s ->fine s ->Y7 s ->lreach(Seq YAx q)s c y ->YN c g args ->exists u,fine u/\locals u=locals s/\lreach body h q u/\lreach q u c y.
Proof.
intros Cs Root No L((a&b&B) &C&Bf)Ar At Here.
destruct(tseq body h _ q s c y L At)as[(-> & ->)|[In|(u&E&L2&At2)]].
- contradiction Here.
- exfalso;exact(Ygf _ _ _ _ _ _ In Here No).
- pose proof(lexical_mapped _ _ L)as Ms.
assert(Hit:reached QG.entry_call start YAx s).
{ refine(reached_trans _ _ _ _ _ _ Root _);eapply reached_child;[exact(Yaa _ _ _ _ L)|apply seq_left_run]. }
destruct(Ydi s u None _ _ E)as(p&ls0&rt0&rv&z&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn0 L0)as ->.
pose proof(YgKT start s z h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ ls0 rt0 rv ws item kb Cs Hit Ms B Bf Ar Ent Eval C)as Cz.
destruct(Y41 start s z h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ ls0 rt0 rv Cs Hit Ms B Bf Ar Ent Eval)as(Bz&Bfz&_).
exists u;split;[|split;[exact Names|split;[exact L2|exact At2]]].
refine(fine_frame z u Frame _);split;[exists a,b;exact Bz|exact(conj Cz Bfz)].
Qed.
End Walk.
End Qdf4.
Module Qdf5.
Import asm.
Import Qad Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QN QT QJ QU.
Import Parameters.
Import Qaj QQ QY QG.
Import SourceSemantics.
Import QbF Qao QdN Qah Qac QaG Qjr QiY Qav Qab.
Import extra.
Import QeR QbI0 QcT QfK Qfd Qaw QbO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbI0 Qat QT QU Qaa Qao QQ Qha QbF Qab QN Qau QaT Qad QYy.
Import Parameters.
Import SourceSemantics.
Import extra.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QYV QbI0 Qat QfK QU Qaw Qet QcT Qah QdN QQ QbO QbF Qfd Qac Qai QJ Qab Qaj QY QN QG QYy.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr Qat QT QU Qaa Qao QaG QQ QbF Qac QeN QJ Qab Qaj QN Qau QdY QYy.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QYV QbT1 Qat QT QU Qet Qaa Qah QQ QbF Qac Qai QJ Qab Qaj QY QN QG QdY Qad QYy.
Import Parameters.
Import SourceSemantics.
Import extra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QaG Q1E QmG Q3k Q3r Q4I.
Import QLX Q3Z Q3Y Q3q Qav QWy Q1S Q1m Q23 QZm Q3N Q5b QQx Qha Qaj QaT Q4C QUg QGb Qtk QUX QQh Qud Qa6 QlU Qkf Qau QLm QT QU Qd5 QaF QbR Qah Qqe QbO QbF Qac Qai Qab Q1F QmM Q4S QfL QY Qat QYz Qaa Qao QQ Qaq QJ QAC Qpv QN QG Qad QFk QUl Q45 Q0J QWT QSi Q5e Q5d Q5c QAG.
Import QQW QaN SiteTracker QNl QRG Qu2 Qim Qxg Q1D Q0Q QVb QdU QOQ.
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
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QdU Qja Qd5 Qao QbR QbF Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA Qx0 QlL QfL.
Import Qxf QtF.
Import QfR QdN Qjl QhM Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QU QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
Import Qrc Qqv Qo7 QcU Qgw Qr5 Qpe Qad Qah Qh0 Qbr Qac QT QoM Qpn QpN QsI QjP Qjg.
Import Qad Qao.
Import SiteTracker.
Import Qgp QdP Qcw QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN.
Import QU.
Import Qa5 QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qja Qh0.
Import QT Qch Qjd Qaa Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm QcN QcO Qxc QwF Qyd Qxl QwW.
Import Qx6 IRBackCapBuilderShift QhM Qjl.
Import Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbR Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QN QG QdY.
Import QlU Qau QwJ QdN Qkf Qv0 Qv1 QAG QCQ QzV QSW Qav QnM Qim QwP QHN.
Import byte.
Import Qjr QIh QFC QpX Qdu QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QaY QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ QWb QiY QO7 QaN Qgv Qtk QHo QGQ Qqe QJp QAC QIp.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QpS Qsx QmG Qtz Qty Qtl QtA Qx0 QlL Qxf QtF QfR Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qaj QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qo7 Qr5 Qpe QoM Qpn QpN QsI QjP Qad Qao.
Import SiteTracker Qgp QdP Qcw QaX.
Import QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN QU Qa5 QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qja Qh0 QT Qch Qjd Qaa Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm QcN QcO.
Import Qxc QwF Qyd QwW Qx6 IRBackCapBuilderShift.
Import QhM Qjl Qxx QdU Qat.
Import Qd5 QaF FrameIterationWork QbR Qah QQ QbF Qji Qai.
Import QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QN QG QdY QlU Qau QwJ QdN Qkf Qv1 Qkz Qxl Qv0.
Import QCL QzV QU2 QnM Qim Qu2 QwP Qxg Qav QRq QES.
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
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QdU Qja Qd5 Qao QbR QbF Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA Qx0 QlL QfL.
Import Qxf QtF.
Import QfR QdN Qjl QhM Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QU QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
Import Qrc Qqv Qo7 QcU Qgw Qr5 Qpe Qad Qah Qh0 Qbr Qac QT QoM Qpn QpN QsI QjP Qjg.
Import Qad Qao.
Import SiteTracker.
Import Qgp QdP Qcw QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN.
Import QU.
Import Qa5 QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qja Qh0.
Import QT Qch Qjd Qaa Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm QcN QcO Qxc QwF Qyd Qxl QwW.
Import Qx6 IRBackCapBuilderShift QhM Qjl.
Import Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbR Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QN QG QdY.
Import QlU Qau QwJ QdN Qkf Qv0 Qv1 QAG QCQ QzV QSW Qav QnM Qim QwP QHN.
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
Import QaF Qao Qah QfJ QQ QbO Qac Qai QJ Qaj QTt QY QN QG Qad Q15 QdU QyU Q0p QFk QTN QES Qxg Qu2.
Import SiteTracker.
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
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QdU Qja Qd5 Qao QbR QbF Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA Qx0 QlL QfL.
Import Qxf QtF.
Import QfR QdN Qjl QhM Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QU QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
Import Qrc Qqv Qo7 QcU Qgw Qr5 Qpe Qad Qah Qh0 Qbr Qac QT QoM Qpn QpN QsI QjP Qjg.
Import Qad Qao.
Import SiteTracker.
Import Qgp QdP Qcw QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN.
Import QU.
Import Qa5 QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qja Qh0.
Import QT Qch Qjd Qaa Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm QcN QcO Qxc QwF Qyd Qxl QwW.
Import Qx6 IRBackCapBuilderShift QhM Qjl.
Import Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbR Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QN QG QdY.
Import QlU Qau QwJ QdN Qkf Qv0 Qv1 QAG QCQ QzV QSW Qav QnM Qim QwP QHN.
Import byte.
Import Qjr QIh QFC QpX Qdu QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QaY QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ QWb QiY QO7 QaN Qgv Qtk QHo QGQ Qqe QJp QAC QIp.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QrB QoD QpS Qsx QmG Qtz Qty Qtl QtA Qx0 QlL Qxf QtF QfR Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qaj QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qo7 Qr5 Qpe QoM Qpn QpN QsI QjP Qad Qao.
Import SiteTracker Qgp QdP Qcw QaX.
Import QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN QU Qa5 QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qja Qh0 QT Qch Qjd Qaa Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm QcN QcO.
Import Qxc QwF Qyd QwW Qx6 IRBackCapBuilderShift.
Import QhM Qjl Qxx QdU Qat.
Import Qd5 QaF FrameIterationWork QbR Qah QQ QbF Qji Qai.
Import QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QN QG QdY QlU Qau QwJ QdN Qkf Qv1 Qkz Qxl Qv0.
Import QCL QzV QU2 QnM Qim Qu2 QwP Qxg Qav QRq QES.
Import Parameters SourceSemantics.
Import QaF Qao Qah QfJ QQ QbO Qac Qai QJ Qaj QTt QY QN QG Qad Q15 QdU QyU Q0p QFk QTN QES Qxg Qu2.
Import SiteTracker.
Import QVm Qdew Qdeu QQz QeG Qcru.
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
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QdU Qja Qd5 Qao QbR QbF Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA Qx0 QlL QfL.
Import Qxf QtF.
Import QfR QdN Qjl QhM Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QU QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
Import Qrc Qqv Qo7 QcU Qgw Qr5 Qpe Qad Qah Qh0 Qbr Qac QT QoM Qpn QpN QsI QjP Qjg.
Import Qad Qao.
Import SiteTracker.
Import Qgp QdP Qcw QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN.
Import QU.
Import Qa5 QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qja Qh0.
Import QT Qch Qjd Qaa Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm QcN QcO Qxc QwF Qyd Qxl QwW.
Import Qx6 IRBackCapBuilderShift QhM Qjl.
Import Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbR Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QN QG QdY.
Import QlU Qau QwJ QdN Qkf Qv0 Qv1 QAG QCQ QzV QSW Qav QnM Qim QwP QHN.
Import Parameters.
Import Parameters SourceSemantics.
Import QHo QJp QIp QcW5 QdNH.
Import Qtk Q4j QcW2 Qud QdY Q1B Qaw Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QcRT QcTp QcOf QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QzQ QcMY QcOl QcRB QcVs Q6w QcVv QtP Q8r QBc QcOM QBa Q4Z QcK QdMh QdMk QdMt Qmm QhM Qjl QdMe QdN1 QdNL QdNM QGQ Qkz QjZ QeN Qv1 QnM QdcN QwP QeR QbYb QGb Qbbu QQh QbYa QfJ Qfd Qjr.
Import Qha QaT Q4C QUg Qwf QLm QU Q1F QmM Q4S QfL.
Import Qpv QYz QTq Qa6 QaG Qah Q1E QmG Q3k Q3r QLX Qao Q3Z Q3Y QlU Q3q QQx QbYY QbYZ Q4I Qat QT Qav Qd5 QaF Qaa QbR Qqe QQ QbO QbF Qac QWy Qai Qaq QJ Qab Qaj Q1S Q1m Q23 QZm QAC QY QN QG Qad Qkf Qau Q3N Q5b QFk QUl Q45 Q0J QWT QSi Q5e Q5d Q5c.
Import QQW QaN SiteTracker QNl QRG Qu2 Qim Qxg Q1D Q0Q QVb QdU QOQ.
Import QUX QCQ QP0 QAG.
Import byte.
Import Qjr QIh QFC QpX Qdu QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QaY QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ QWb QiY QO7 QaN Qgv Qtk QHo QGQ Qqe QJp QAC QIp.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QrB QoD QpS Qsx QmG Qtz Qty Qtl QtA Qx0 QlL Qxf QtF QfR Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qo7 Qr5 Qpe QoM Qpn QpN QsI QjP Qgp QdP Qcw QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN QU Qa5 QnS QkI QgA QmF QgG Qa3 QpW Qbr QaR Qkn Qja Qh0 QT Qch Qjd Qaa Qjt QaG QoS Qng Qo6 QaI QnL QjS Qob Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm QcN QcO.
Import Qxc QwF Qyd QwW Qx6 IRBackCapBuilderShift.
Import QhM Qjl Qxx Qat.
Import Qd5 FrameIterationWork QbR QbF Qji.
Import Qab QxE QtP Qgw Qgz QfL QqM QdY QlU Qau QwJ QdN Qkf Qv1 Qkz Qxl Qv0.
Import QCL QzV QU2 QnM Qim QwP Qav QRq QaF Qao Qah QfJ QQ QbO Qac Qai QJ Qaj QTt QY QN QG Qad Q15 QdU QyU Q0p QFk QTN QES Qxg Qu2.
Import SiteTracker.
Import QVm QeG Qcru QHN Qdex Qdew Qdey Qdeu QQz QQW QCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaP Qao Qaa QaG Qer QaI QaF FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import Qaa Qfd QfK Qaq Qac QeR QaF.
Import RunInvCont.
Import SiteEm QiY Qav PlacedSites HandlerFam3 Qul CoreSites2 Qad SiteTracker QiQ Qaj QuG QjF Qn5 Qa6 QeN QqW Qws QaY QaP QoA Qbb Qo0 CoreSites3 QcT Qro Qj6.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDv QDC QZB QQ QEL Qj6 Qav Qgp Qch QeN.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdu QJ Qaq Qaj QN SiteTracker QfC.
Import QQ Qac QY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac QQ QG QJ Qaq QY QN QT QcK.
Import QpX SiteTracker Qdu Qab Qaj.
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
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QdU Qja Qd5 Qao QbR QbF Qji QpS QeG Qsx QmG Qtz Qty Qtl QtA Qx0 QlL QfL.
Import Qxf QtF.
Import QfR QdN Qjl QhM Qmm Qyo Qtt Qpr Ql6 Qgz Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat QU QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3.
Import Qrc Qqv Qo7 QcU Qgw Qr5 Qpe Qad Qah Qh0 Qbr Qac QT QoM Qpn QpN QsI QjP Qjg.
Import Qad Qao.
Import SiteTracker.
Import Qgp QdP Qcw QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN.
Import QU.
Import Qa5 QnS QkI QgA QfJ QmF QgG Qa3 QpW Qbr QaR Qkn Qja Qh0.
Import QT Qch Qjd Qaa Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm QcN QcO Qxc QwF Qyd Qxl QwW.
Import Qx6 IRBackCapBuilderShift QhM Qjl.
Import Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbR Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QN QG QdY.
Import QlU Qau QwJ QdN Qkf Qv0 Qv1 QAG QCQ QzV QSW Qav QnM Qim QwP QHN.
Import Parameters.
Import Parameters SourceSemantics.
Import QHo QJp QIp QcW5 QdNH.
Import Qtk Q4j QcW2 Qud QdY Q1B Qaw Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QcRT QcTp QcOf QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QzQ QcMY QcOl QcRB QcVs Q6w QcVv QtP Q8r QBc QcOM QBa Q4Z QcK QdMh QdMk QdMt Qmm QhM Qjl QdMe QdN1 QdNL QdNM QGQ Qkz QjZ QeN Qv1 QnM QdcN QwP QeR QbYb QGb Qbbu QQh QbYa QfJ Qfd Qjr.
Import Qha QaT Q4C QUg Qwf QLm QU Q1F QmM Q4S QfL.
Import Qpv QYz QTq Qa6 QaG Qah Q1E QmG Q3k Q3r QLX Qao Q3Z Q3Y QlU Q3q QQx QbYY QbYZ Q4I Qat QT Qav Qd5 QaF Qaa QbR Qqe QQ QbO QbF Qac QWy Qai Qaq QJ Qab Qaj Q1S Q1m Q23 QZm QAC QY QN QG Qad Qkf Qau Q3N Q5b QFk QUl Q45 Q0J QWT QSi Q5e Q5d Q5c.
Import QQW QaN SiteTracker QNl QRG Qu2 Qim Qxg Q1D Q0Q QVb QdU QOQ.
Import QUX QCQ QP0 QAG.
Import byte.
Import Qjr QIh QFC QpX Qdu QCK Qxp Qbs QJO QJP QFp QKJ QBc QmM QNw QNx QNm QNy QHl QIx QMD QxH QEF Qaq Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QaY QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ QWb QiY QO7 QaN Qgv Qtk QHo QGQ Qqe QJp QAC QIp.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QrB QoD QpS Qsx QmG Qtz Qty Qtl QtA Qx0 QlL Qxf QtF QfR Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qo7 Qr5 Qpe QoM Qpn QpN QsI QjP Qgp QdP Qcw QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN QU Qa5 QnS QkI QgA QmF QgG Qa3 QpW Qbr QaR Qkn Qja Qh0 QT Qch Qjd Qaa Qjt QaG QoS Qng Qo6 QaI QnL QjS Qob Qoj Qaw QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm QcN QcO.
Import Qxc QwF Qyd QwW Qx6 IRBackCapBuilderShift.
Import QhM Qjl Qxx Qat.
Import Qd5 FrameIterationWork QbR QbF Qji.
Import Qab QxE QtP Qgw Qgz QfL QqM QdY QlU Qau QwJ QdN Qkf Qv1 Qkz Qxl Qv0.
Import QCL QzV QU2 QnM Qim QwP Qav QRq QaF Qao Qah QfJ QQ QbO Qac Qai QJ Qaj QTt QY QN QG Qad Q15 QdU QyU Q0p QFk QTN QES Qxg Qu2.
Import SiteTracker.
Import QVm QeG Qcru QHN Qdex Qdew Qdey Qdeu QQz QQW QCQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QHo QJp QIp QcW5 QdNH.
Import QUX QQh Qa6.
Import Qtk Q4j QcW2 QAC Qud Qad Q1B Qaw QaN Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QbO QcRT QcTp QcOf Qau QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW Qkf QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QzQ QGb QLm QU QcMY QfJ Qqe QcOl QcRB QcVs Q6w QcVv QmM Q8r QrB QoD Qja Qa5 Qao QaG Qbr QaR QaI Qac QpS Qaj Qsx QmG Qtz Qty Qtl QtA Qx0 QiH QhE QlL QY Qj1 QT Qxf QtF QfR.
Import QdN Qyo Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbR Qah QQ QbF Qji Qai QJ Qab QeG QxE QtP Qgw Qgz QfL QqM QN QG QdY.
Import Qaq QBc QcOM QBa Q4Z SiteTracker QcK QdMh QdMk QdMt Qmm QhM Qjl.
Import QdMe QdN1 QdNL QdNM QWT QlU QGQ Qkz QjZ QeN Qv1 QAG QQW QCQ Qav QnM Qim QdcN Qu2 QwP QP0 QHN Qdez Qdf0 Qdew.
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
Import Qjr QA3 QIh QdU Qat QT QU Qaw QaF Qah QQ Qac Qai QJ Qaj QmG QFC QY QN SiteTracker QG.
Import QEF Qab QrB Qsx QpX Qdu Qav Qaq QbO QhM QCK Qim.
Import SourceSemantics.
Import extra.
Import Qjl QrB.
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
Import Qjr QdU Qat Qd5 QaF QbR Qqe Qac Qai QJ QcVK QcVM QmG QcVT QFC QN Qau QG.
Import Qab QrB QpX Qdu Qav Qaq QbO SiteTracker QY QQ Qaw Qah QU QT.
Import Qao QbF Qaj QcK Qsx QhM QCK QdLI.
Import SourceSemantics.
Import Qjl QdLJ QdLK QdLL.
Import Parameters.
Import Qaa Qad QA3 Qu2 Qim Qxg QP0 QRq QdcO QdcP Qch.
Import extra.
Import QdcQ QdcO Qdew Qdey Qdf0 QYy.
Import QP0 QVm Qdey Qdez Qdf3 Qjr QWe Qdf4.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma other_key {F}(s z:state 64 F)key val k w:key<>k ->Ya s k w ->Ya(set_var key val(set_locals(locals s)z))k w.
Proof. unfold Ya;cbn[set_var set_locals locals];intros Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction(Ne E)|exact H]. Qed.
Local Abbreviation read_names:=[strlit "get_account";strlit "ext_code_of"].
Definition account_code(chg:prog 64)k sh f T:prog 64:=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxW(panLang.DecCall k sh f[panLang.Var Local(strlit "addr")]T))))).
Definition tail_ok(p:prog 64):bool:=forallb(fun g=>negb(hasc g p))read_names.
Definition reader_code(b:prog 64):Prop:= (exists chg k sh f T,b=account_code chg k sh f T/\Yel(effect_function YcP 3)chg=true/\keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true/\ tail_ok chg=true/\tail_ok T=true) \/b=copy_prefix Yun.
Lemma tail_free p g:tail_ok p=true ->List.In g read_names ->hasc g p=false.
Proof. intros T I;pose proof(proj1(List.forallb_forall _ _)T g I)as H;cbv beta in H;now apply Bool.negb_true_iff in H. Qed.
Section Reach.
Context(h:S)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs pl rows n bo arr tx log:word 64)(builder:Qat.builder_region)(msg fence first ws:word 64)(item:table_instance)(kb:word 64).
Local Abbreviation good:=(fine h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb).
Theorem reader_site body start lower c y g args:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body h ->(forall p u,reached body h p u ->lower<=clock u) ->reader_code body ->good h ->lreach body h c y ->YN c g args ->List.In g read_names ->good y/\Ya y(strlit "addr")(ev+n2w 240)%w/\args=[panLang.Var Local(strlit "addr")].
Proof.
intros M0 Bs U P Root Late Code Fi At Here I.
pose proof(path_mapped _ _ _ _ M0 Root)as Mh.
assert(Df:forall f,forallb(fun g=>negb(bool_decide(g=f)))read_names=true ->bool_decide(g=f)=false).
{ intros f F;pose proof(proj1(List.forallb_forall _ _)F g I)as H;cbv beta in H;now apply Bool.negb_true_iff in H. }
Local Ltac other Df:=apply Df;vm_compute;reflexivity.
Local Ltac local_step H:=unfold Ya in*;cbn[set_var set_locals locals]in*;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[exfalso;revert Bad;vm_compute;discriminate|exact H].
destruct Code as[(chg&k&sh&f&T& -> &Cc&Ka&Kc&Nc&Nt)| ->].
- pose proof(lr0(account_code chg k sh f T)h)as L0.
destruct(walk_bind h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ _ h c y g args L0 Fi At Here ltac:(vm_compute;reflexivity)ltac:(other Df))as(v1&z1&_&F1&L1&A1).
destruct(walk_mask h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ c y g args L1 F1 A1 Here ltac:(other Df))as(v2&z2&F2&W2&L2&A2).
destruct(walk_bind h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ _ _ c y g args L2 F2 A2 Here ltac:(vm_compute;reflexivity)ltac:(other Df))as(v3&z3&Sh3&F3&L3&A3).
destruct(one_word v3 Sh3)as(w& ->).
lazymatch type of L3 with lreach _ _ _ ?u=>set(u3:=u)in*end.
assert(W3:Ya u3(strlit "addr")(ev+n2w 240)%w)by(unfold u3;local_step W2).
assert(C3:Ya u3(strlit "c")w)by(unfold u3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)]).
destruct(walk_phrase h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh chg _ u3 c y g args Cc(tail_free chg g Nc I)L3 F3 A3 Here)as(u4&E&F4&L4&A4).
assert(W4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact W3).
assert(C4:Ya u4(strlit "c")w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
assert(Nw:hasc g(YB5(strlit "c"))=false)by(apply tail_free;[vm_compute;reflexivity|exact I]).
destruct(walk_warm h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh(strlit "c")w start lower _ u4 c y g args M0 Bs U P Root Late Nw L4 F4 W4 C4 A4 Here)as(u5&F5&_&Loc&L5&A5).
destruct(bind_inv _ h _ _ _ _ _ _ _ _ L5 A5)as[(-> & ->)|(bb&lsb&rtb&valb&zb&_&_&_&_&_&A6)]; [|exfalso;exact(Ygf _ _ _ _ _ _ A6 Here(tail_free T g Nt I))].
split;[exact F5|split;[unfold Ya in*;rewrite Loc;exact W4|destruct Here as[_ E2];first[exact E2|exact(eq_sym E2)]]].
- pose proof(lr0(copy_prefix Yun)h)as L0.
Local Ltac bind Df L F A Here L' F' A' v Sh:=let z:=fresh "z" in lazymatch type of F with fine ?h ?root ?stack ?ev ?rec ?tail ?l ?bs ?pl ?rows ?n ?bo ?arr ?tx ?log ?builder ?msg ?fence ?first ?ws ?item ?kb _=>lazymatch type of A with lreach _ _ ?c ?y=>lazymatch goal with Mh:mapped h|-_=>lazymatch type of Here with YN _ ?g ?args=>destruct(walk_bind h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ _ _ c y g args L F A Here ltac:(vm_compute;reflexivity)ltac:(other Df))as(v&z&Sh&F' &L' &A')end end end end.
bind Df L0 Fi At Here L1 F1 A1 v1 Sh1.
destruct(walk_mask h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh _ _ _ _ c y g args L1 F1 A1 Here ltac:(other Df))as(v2&z2&F2&W2&L2&A2).
bind Df L2 F2 A2 Here L3 F3 A3 v3 Sh3.
bind Df L3 F3 A3 Here L4 F4 A4 v4 Sh4.
bind Df L4 F4 A4 Here L5 F5 A5 v5 Sh5.
bind Df L5 F5 A5 Here L6 F6 A6 v6 Sh6.
bind Df L6 F6 A6 Here L7 F7 A7 v7 Sh7.
bind Df L7 F7 A7 Here L8 F8 A8 v8 Sh8.
bind Df L8 F8 A8 Here L9 F9 A9 v9 Sh9.
bind Df L9 F9 A9 Here La Fa Aa va Sha.
destruct(one_word v9 Sh9)as(w& ->).
lazymatch type of La with lreach _ _ _ ?u=>set(ua:=u)in*end.
assert(Wa:Ya ua(strlit "addr")(ev+n2w 240)%w).
{ unfold ua;repeat(apply other_key;[vm_compute;discriminate|]);exact W2. }
assert(Ca:Ya ua(strlit "acc")w).
{ unfold ua,Ya;cbn[set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[exfalso;revert Bad;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)]. }
assert(Ck:Yel(effect_function YcP 3)Yfj=true/\keeps_local(strlit "addr")Yfj=true/\keeps_local(strlit "acc")Yfj=true)by(vm_compute;repeat split;reflexivity).
destruct Ck as(Cc&Ka&Kc).
destruct(walk_phrase h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh Yfj _ ua c y g args Cc(tail_free Yfj g ltac:(vm_compute;reflexivity)I)La Fa Aa Here)as(u4&E&G4&M4&B4).
assert(W4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfj,ua)Ka None u4 E(or_introl eq_refl));exact Wa).
assert(C4:Ya u4(strlit "acc")w)by(unfold Ya in*;rewrite(YeJ _(Yfj,ua)Kc None u4 E(or_introl eq_refl));exact Ca).
assert(Nw:hasc g(YB5(strlit "acc"))=false)by(apply tail_free;[vm_compute;reflexivity|exact I]).
destruct(walk_warm h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh(strlit "acc")w start lower _ u4 c y g args M0 Bs U P Root Late Nw M4 G4 W4 C4 B4 Here)as(u5&G5&Ar5&Loc5&M5&B5).
destruct(walk_extend h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first ws item kb _ Mh start _ u5 c y g args(proj1 M0)Root(tail_free YAx g ltac:(vm_compute;reflexivity)I)M5 G5 Ar5 B5 Here)as(u6&G6&Loc6&M6&B6).
destruct(bind_inv _ h _ _ _ _ _ _ _ _ M6 B6)as[(-> & ->)|(bb&lsb&rtb&valb&zb&_&_&_&_&_&B7)]; [|exfalso;exact(Ygf _ _ _ _ _ _ B7 Here(tail_free YAw g ltac:(vm_compute;reflexivity)I))].
split;[exact G6|split;[unfold Ya in*;rewrite Loc6,Loc5;exact W4|destruct Here as[_ E2];first[exact E2|exact(eq_sym E2)]]].
Qed.
End Reach.
Section Heads.
Theorem reader_round body input ctxt s0 k lower(x s h:S)bs pl rows n bo arr tx log buf msg fence first floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmF start x bs pl rows n bo arr tx log buf msg fence first floor -> (forall p u,reached QG.entry_call start p u ->lower<=clock u) ->reader_code body ->excludes_site read_mark(fun f=>named read_names f||read_safe f)body=true ->reached QG.entry_call start Yz s ->Yl s=Yl x ->reached Yz s body h ->Yl h=Yl s ->Ytv body h/\sees_slab body h.
Proof.
intros D start U Prior(Geo&Bank&Keys& (Full&Stack&Owned&Order) &Journal0&Store)Late Code Ok Site Begin Hit Eq.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Bf&_).
pose proof Journal0 as(Runtime0&_&Before&After& (e&rr&aa&ak&_&_&_&L0) &Core0&Links0&Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Eh:Yl h=Yl x)by exact(eq_trans Eq Begin).
pose proof L0 as(Start0&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold YE in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:YaI x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X0) &_).
pose proof(Ygw x h root stack ev rec tail l Nest(f_equal(@Yx _)Eh)(f_equal(@memaddrs 64 _)Eh)X0)as Xh.
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x s _ Begin(Store ev rec tail Chain))as Old.
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first x h _ Eh(Store ev rec tail Chain))as OldH.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yho start x bs tx msg fence first Full Stack Owned)as(AllRes&Logs).
pose proof(Yi3 x h bs tx msg fence first _(f_equal(@memory 64 _)Eh)(f_equal(@globals 64 _)Eh)(f_equal(@memaddrs 64 _)Eh)(f_equal(@be 64 _)Eh)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(YlC s bs pl rows n bo arr tx log buf msg fence first _ Old)as Runtime.
pose proof(YlC h bs pl rows n bo arr tx log buf msg fence first _ OldH)as RuntimeH.
pose proof(Yhc h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RuntimeH(Yl1 x h Eh Core0))as Handles.
destruct(Yim input ctxt s0 k s D Site)as(block&kb&_&_&_&KeyB&_).
destruct(YkC input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)KeyB)as(_&ws&item&_&Work&_&_&Place&Pref&_).
assert(Fi:fine h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb h).
{ split;[exists aa,ak;refine(conj Nest(conj(conj Xh(conj Res(fun a _=>eq_refl)))(conj _ Handles)));exact(Yhw x h ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak Eh L0)|].
split;[exact(Yp8 s h ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Eq(conj Place Pref))|exact(Yed x h ev(f_equal(@Yx _)Eh)Bf)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
assert(All:forall f c y args b ls rt,named read_names f=true ->lreach body h c y ->YN c f args ->QJ.entry_call y f args b ls rt ->Ytv b(set_locals ls(dec_clock y)) /\sees_slab b(set_locals ls(dec_clock y))).
{ intros f c y args b ls rt N L Here En.
assert(I:List.In f read_names).
{ unfold named in N;apply List.existsb_exists in N as(g&Ig&Eg);apply bool_decide_spec in Eg;subst g;exact Ig. }
destruct(reader_site h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb body start lower c y f args M(Yab _ _ _ D)U Prior Rh(fun p u At=>Late p u(reached_trans _ _ _ _ _ _ Rh At))Code Fi L Here I)as(Fy&Ay& ->).
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ L))as My.
set(en:=set_locals ls(dec_clock y)).
assert(Fe:fine h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb en)by exact(fine_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y en eq_refl Fy).
destruct Fe as((a&bb& (_&_& (_&RM&_) & ((_&_&Idx) &_))) & (PlaceE&_) &_).
assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fr as(Lo&H&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in H.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
pose proof En as(vs&Av&Look&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Ay;rewrite Ay in Av;injection Av as<-.
assert(Bod:(b=Yh guestFn_get_account \/b=Yh guestFn_ext_code_of) /\Ya en(strlit "addr")(ev+n2w 240)%w).
{ rewrite(proj1 My)in Look;unfold lookup_code in Look.
assert(F1:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(F2:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
destruct I as[<-|[<-|[]]];[rewrite F1 in Look|rewrite F2 in Look];(destruct(andb _ _)in Look;[|discriminate Look]);injection Look as<- <- _;(split;[auto|unfold Ya,en;cbn[set_locals locals];reflexivity]). }
destruct Bod as(Bod&Arg).
pose proof(YlK9 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM Idx(or_introl(or_intror Range))Arg)as Rd.
pose proof(placed_dispatch input ctxt s0 k s en b ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(YbI _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(Yaa _ _ _ _ L))Here En)Work Runtime(conj Place Pref)PlaceE)as Se.
pose proof(proj1 My:code en=Yi)as Ce.
destruct Bod as[->| ->].
- split;[exact(YlK5 en Ce Rd)|exact(get_account_seen en Ce Se)].
- split;[exact(code_ready en Ce Rd)|exact(Qdew.code_seen en Ce Se)]. }
split;[refine(Qu2.ready_lexical read_names body h(proj1 Mh)Ok _)|refine(seen_lexical read_names body h(proj1 Mh)Ok _)];intros f c y args b ls rt N L Here En;[exact(proj1(All f c y args b ls rt N L Here En))|exact(proj2(All f c y args b ls rt N L Here En))].
Qed.
End Heads.
Definition reader_codes:list(funname*N):=[(strlit "op_balance",49);(strlit "op_extcodesize",59);(strlit "op_extcodehash",63);(strlit "op_extcodecopy",60)].
Lemma reader_shapes c:List.In c reader_codes ->reader_code(bodyof(fst c)) /\excludes_site read_mark(fun f=>named read_names f||read_safe f)(bodyof(fst c))=true.
Proof.
intros[<-|[<-|[<-|[<-|[]]]]];(split;[|vm_compute;reflexivity]);cbn[fst].
- assert(B:bodyof(strlit "op_balance")=Yh guestFn_op_balance)by(vm_compute;reflexivity);rewrite B.
left;exists Ykl,(strlit "a"),One,(strlit "get_account"),YCb;split;[exact op_balance_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodesize")=Yh guestFn_op_extcodesize)by(vm_compute;reflexivity);rewrite B.
left;exists YBa,(strlit "code"),(Comb[One;One]),(strlit "ext_code_of"),size_tail;split;[exact op_extcodesize_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodehash")=Yh guestFn_op_extcodehash)by(vm_compute;reflexivity);rewrite B.
left;exists Ykl,(strlit "a"),One,(strlit "get_account"),hash_tail;split;[exact op_extcodehash_shape|vm_compute;repeat split;reflexivity].
- assert(B:bodyof(strlit "op_extcodecopy")=Yh guestFn_op_extcodecopy)by(vm_compute;reflexivity);rewrite B.
right;exact Yfet.
Qed.
Theorem readers_covered c:List.In c reader_codes ->YlKD(fst c)(snd c) /\opcode_slab(fst c)(snd c).
Proof.
intro I;destruct(reader_shapes c I)as(Code&Ok).
assert(Both:covered_starts(fun _ _ s0 r=>YgB 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->Ytv(bodyof(fst c))h/\sees_slab(bodyof(fst c))h)).
{ unfold opcode_place;refine(Ybn _ _ _(Yae _ _ covered_ground_holds Yos)).
intros input ctxt s0 r((D&_&_&U&P&_) &Targets)E head x s h(Hd&Open&Pre&On&Late&Site&Begin&_&Hit&Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs&pl&rows&n&bo&arr&tx&log&buf&msg&fence&first&floor&O&Ta).
refine(reader_round _ input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O _ Code Ok Site Begin Hit Eq).
intros p u At;pose proof(late_start _ _ _(late_everywhere 3 s0 r E p u At));lia. }
split;refine(Ybn _ _ _ Both);intros input ctxt s0 r H E head x s h Pl;[exact(proj1(H E head x s h Pl))|exact(proj2(H E head x s h Pl))].
Qed.
End Qdf5.
Module Qdf6.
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
Import Qyh QJ QY QyV QfM.
Import QkB Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QcL Qka.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import Qka QMm QtJ.
Import QdW Qf5 QcL QGX QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ QY.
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
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL QfM Ql7.
Import Qka QtJ QI3 Qfg QfM QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qden Qder Q2v QTw QnM Qch.
Import Qdes.
Import QsF QdIn.
Import IRBackCapDecoderItems Qab QdIq.
Import QaP Q87 QyZ QAd.
Import alist finite_map.
Import Qdc1 QoU Qrj Qbb.
Import QbIX Qbb QAd Q87 Qdc1 QQz.
Import Parameters.
Import HostMemory.
Import Qat QT QJ Qab QnN QN QaT Qau Qkr QmN QTw QW2 QAb Qnr QiX Qfc QdP.
Import QcK QCL QnM Q4q QQz.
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
Import Qyh QJ QY QyV QfM.
Import QkB Ql7 Qfc FrameIterationWork.
Import QCw QiX Qln QcL Qka.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qbb QT Qao QN QaA Qa6 QuP QbY Qab.
Import Qka QMm QtJ.
Import QdW Qf5 QcL QGX QJl Qxu Qq0.
Import QNz.
Import panSem.
Import panProps.
Import QT QN QbY QaA.
Import extra.
Import SourceSemantics.
Import list.
Import QuM Qp5 Qjf Qe7 QJ QY Qe3 QhC QaR Qo8.
Import Classical.
Import QcL QDX.
Import List.
Import words alignment.
Import QaR Qe3 QaA QbY QT QN QdW Qfc Qo8 QJs QHK Qii QJi Qf5 QcL Qwz QJ QY.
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
Import QaR Qy7 Qgr Qa3 QkB Qdu QcL QfM Ql7.
Import Qka QtJ QI3 Qfg QfM QOK Qxu.
Import QO8 Qvd Qii QnI.
Import Base.
Import QN QT QdW Qfc Qii Qf5 QnI Qln QoU QrR Qrj.
Import Lia List.
Import QdW QBL QDW QsF QEM QrR QoU Qrj QB1 Qvd Qkr QmN QSo.
Import Q7D.
Import QSo Q0L Q0S Q2B Q2K.
Import Qkr QmN QAb.
Import Qxu Qden Qder Q2v QTw QnM Qch.
Import Qdes Q4q Qdeu.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import Qdev Qdf5.
  Definition reader_names:list mlstring:=List.map fst reader_codes.
Definition reader_plan:=Eval vm_compute in List.app call_plan(List.map(fun f=>(f,[]:list rng))reader_names).
Definition reader_table T X P:=fold_live lean_rate T X P 200 reader_plan((gao,([top],slab_account_fee))::read_rows T X P).
Definition reader_rows:list YbU:=Eval vm_compute in(let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=reader_table T X P in List.map(fun f=>(f,([],plain_fee R f)))reader_names).
Print reader_rows.
Lemma reader_checked:let T:=op_rows more_extras in let X:=op_loops in let P:=few_paid T X in let R:=reader_table T X P in List.forallb(fun a:YbU=>List.existsb(YeA(fst a))reader_names&&(match fst(snd a)with[]=>true|_=>false end&&has_row R(fst a) (snd(snd a))))reader_rows=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque evaluate Yi guestAst source_work fixed fixed_rows sharp_rows known Yb8 walk awalk lwalk fold_live op_rows op_loops Yff YgQ grow low_base low_mid low_high few_paid set_rows YpP ready_fee get_fee zero_fee test_fee witness_fee back_fee.
Section Under.
Context {F:Type} (root:prog 64) (start:state 64 F).
Hypothesis Given:List.Forall(Ya9 root start)more_extras.
Hypothesis Pre:Ycq lean_rate root start(Yeu few_pre).
Hypothesis Hot:Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers).
Local Abbreviation T:=(op_rows more_extras).
Local Abbreviation P:=(few_paid T op_loops).
Lemma reader_table_hold:slab_reads root start ->List.Forall(Ybx lean_rate root start) (reader_table T op_loops P).
Proof.
intro Rd;unfold reader_table;apply fold_live_ok;[exact(op_rows_hold root start more_extras Given)|apply op_loops_hold|exact(few_paid_hold root start Given Pre Hot)|].
constructor;[exact(slab_account_row root start Given Pre Hot Rd)|exact(read_rows_hold root start Given Pre Hot)].
Qed.
End Under.
Theorem reader_rows_alive {F} (root:prog 64) (start:state 64 F):List.Forall(Ya9 root start)more_extras ->Ycq lean_rate root start(Yeu few_pre) ->Ycu Qddu.witness_rate root start(QfM.Ybu Qddx.hot_layers) -> (forall f,List.In f reader_names ->forall z,reached root start(bodyof f)z ->slab_reads(bodyof f)z) ->List.Forall(Ybx lean_rate root start)reader_rows.
Proof.
intros Given Pre Hot Rd;apply List.Forall_forall;intros a Ia.
pose proof(proj1(List.forallb_forall _ _)reader_checked a Ia)as Q;cbv zeta beta in Q;apply andb_true_iff in Q as[Q1 Q];apply andb_true_iff in Q as[Q2 Q3].
destruct a as[f[l n]];cbn[fst snd]in*;destruct l;[|discriminate Q2].
apply List.existsb_exists in Q1 as(g&Ig&Eg);destruct(YdD f g)as[<-|];[|discriminate Eg].
intros ps body sh D s vs At M H Lo Sh Rg;cbn[fst snd]in*.
assert(Eb:body=bodyof f)by(unfold bodyof;rewrite D;reflexivity).
assert(Rs:slab_reads body s)by(rewrite Eb in At|- *;exact(Rd f Ig s At)).
assert(G2:List.Forall(Ya9 body s)more_extras)by(refine(List.Forall_impl _ _ Given);intros b G ps' p sh' D' x r t k Ax;exact(G ps' p sh' D' x r t k(reached_trans _ _ _ _ _ _ At Ax))).
assert(P2:Ycq lean_rate body s(Yeu few_pre))by(intros ps' b sh' D' x vs' Ax;exact(Pre ps' b sh' D' x vs'(reached_trans _ _ _ _ _ _ At Ax))).
assert(H2:Ycu Qddu.witness_rate body s(QfM.Ybu Qddx.hot_layers))by(intros f0 ps' b rt n0 D' Q;exact(YiE _ _ _ _ _ _ _ At(Hot f0 ps' b rt n0 D' Q))).
exact(proj1(List.Forall_forall _ _)(reader_table_hold body s G2 P2 H2 Rs)(f,([],n))(has_row_in _ _ _ Q3)ps body sh D s vs(reached_root _ _)M H Lo Sh Rg).
Qed.
Definition open_rows:list YbU:=List.app reader_rows slab_rows.
End Qdf6.
Module Qdf7.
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
Import SourceSemantics.
Import ffi.
Import Base.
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
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import QrB QoD QdU QbZ Qd5 Qao QbI QbF Qji Qsx QmG Qtz Qty Qtl QtA QfL.
Import Qxf QtF.
Import QfR Qdm Qjl Qmm Qyo Qtt Qpr Ql6 Qpp.
Import BBCopy.
Import QY Qab QsD QpI Qsc Qpz.
Import Qat Qb1 QU QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai QJ Qaj QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qj1 QcF QN QG Qa3 Qay.
Import Qrc Qqv Qo7 QcU Qgw Qr5 Qpe Qad Qah Qh0 Qbr Qac QT QoM Qpn QaE QpN QsI QjP Qjg.
Import Qad Qao.
Import SiteTracker.
Import Qgp QdP Qcw QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN Qay QaE.
Import QU.
Import Qa5 Qjv QnS QkI QgA QfJ QmF QgG Qa3 Qbr QaR Qkn Qb0 Qh0.
Import QT Qjd Qjt QaG QoS Qng Qo6 QbO QaI Qac QnL QjS Qob QY Qoj QbZ QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6.
Import QcK Qmm Qxc Qyd Qxl.
Import Qx6 IRBackCapBuilderShift Qjl.
Import Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import QlU Qau QwJ Qkf Qv1 QfE Qb1 QhX QbL Qdm QAG QCQ QzV QSW Qav QnM Qim QwP QHN.
Import Parameters.
Import Parameters SourceSemantics.
Import QHo QJp QIp QnA Qba QcW5 QdNH.
Import Qtk Q4j Qbj QcW2 Qud QdY Qld Q1B QuH Qku Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QcRT QcTp QcOf QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QzQ QcMY QcOl QcRB QcVs Q6w QcVv QtP Q8r QBc QcOM QBa Q4Z Qra QcK QdMh QdMk QdMt Qmm Qjl QbL QdMe QdN1 QdNL QdNM QGQ Qkz QjZ QeN Qt9 Qv1 QnM QdcN QwP QbYb QGb Qbbu QQh QbYa QfJ.
Import Qha QaT Q4C QUg Qwf QLm QU Q1F QmM Q4S QfL Qay.
Import Qpv QYz QTq Qa6 QgW QaG Qah Q1E QmG Q3k QnN Q3r QLX QbZ Qao Qb0 Q3Z Q3Y QlU Q3q QQx QbYY QbYZ Q4I Qat Qb1 QT Qav Qd5 QaF QfE QbI QaE Qqe Qqf QQ QbO QbF Qac QWy Qai QJ Qab Qaj Q1S Q1m Q23 QZm QAC QY QN QG QhX Qas Qad Qkf Qau Q3N Q5b QFk QUl Qdm Q45 Q0J QWT QSi Q5e Q5d Q5c.
Import QQW Qw0 Qbp QaN SiteTracker QNl QRG Qu2 Qim Q1D Q0Q QVb QdU Ql9 QOQ Qzr.
Import QUX QCQ QP0 QAG.
Import byte.
Import QIh QFC QpX Qdu Ql9 QCK Qxp Qbs QJO QJP QFp QbL QKJ QBc QmM QNw QNx QNm QNy Qra QHl QIx QMD QxH QEF Qpv Qud QA3.
Import QDI QOu MessageFields.
Import Qa6 QHE QzQ QNu QJb QAB QLI QE8 QLA QOI QyU QBa QOc QjZ QWb QiY QO7 QaN Qbp Qgv Qtk QgW QHo QGQ Qku Qbj QfE Qqe QJp Qt9 QAC QIp QnA Qld Qba QhX.
Import GasLimit.
Import Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import QrB QoD Qsx QmG Qtz Qty Qtl QtA Qxf QtF QfR Qdm Qyo Qtt Qpr Ql6 Qpp QsD QpI Qsc Qpz Qb1 QrV Qo2 QlO Qoi QiH QhE Qpg Qsg QqO Qj1 Qrc Qqv Qo7 Qr5 Qpe QoM Qpn QpN QsI QjP Qgp QdP Qcw QaX QiV Qkc QcF Qkq QcU QwA Qjw Qtg Qjg QrX QrO QrM QrN Qay QaE QU Qa5 Qjv QnS QkI QgA QmF QgG Qa3 Qbr QaR Qkn Qh0 QT Qjd Qjt QaG QoS Qng Qo6 QaI QnL QjS Qob Qoj QqA Qht.
Import BBPc BBJump BBSwap BBCopy Qet Qkh.
Import QuL Qtd Qth Qs9 Qrq Qwq QuC Qfg Qm6 QcK Qmm.
Import Qxc Qyd Qx6 IRBackCapBuilderShift.
Import Qjl Qxx Qat.
Import Qd5 FrameIterationWork QbI QbF Qji.
Import Qab QxE QtP Qgw QfL QqM QdY Qas QlU Qau QwJ Qkf Qv1 Qw0 Qkz Qxl.
Import QCL QzV QU2 QnM Qim QwP Qav QRq QbZ QaF Qao Qah QfJ QQ QbO Qac Qai QJ Qaj QTt QY QN QG Qad Q15 QdU QyU Q0p QFk QTN QES Qu2.
Import SiteTracker.
Import QVm Qb0 Qcru QHN Qdex Qdew Qdey Qdeu QQz QQW QCQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.
Import QHo Qb1 QJp QIp QnA Qba QhX QcW5 QdNH.
Import QUX QQh Qa6.
Import Qtk Q4j Qzr Qbj QfE QcW2 QAC Qud Qld Qad Q1B QuH Qku QaN Qgq QcRV QVL QcLm QcLl Q74 QcRO QcRG QcTm QcTn.
Import QcVq QY8 QcMm QbO QcRT QcTp QcOf Qau QcVr QdMb QdMa QdMW QdMX QdMU QdMP QdMZ QdMY QcLW Qkf Qbp QcTo QcOT QcOg QcNW QcMd QAB QdMc QdMd QZZ QgW QzQ QGb QLm QU QcMY QfJ Qqe Qb0 QcOl QcRB QcVs Q6w QcVv QmM Q8r QrB QoD QbZ Qa5 Qao QaG QaE Qbr QaR QaI Qac Qaj Qsx QmG Qtz Qty Qtl QtA QiH QhE QY Qj1 QT Qxf QtF QfR.
Import Qyo Qxx.
Import QdU Qat Qd5 QaF FrameIterationWork QbI Qah QQ QbF Qji Qai QJ Qab QxE QtP Qgw QfL QqM QN QG QdY Qas.
Import QBc Qqf QcOM QBa Q4Z Qay Qra SiteTracker QcK QdMh QdMk QdMt Qmm Qjl.
Import QbL QdMe QdN1 QdNL QdNM Qdm QWT QlU QGQ Qkz QjZ QeN Qt9 Qw0 Qv1 QAG QQW QCQ Qav QnM Qim QdcN Qu2 QwP QP0 QHN Qdez Qdf0 Qdew.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section TrackCache.
Context(cacheTag:Ygv).
Theorem placed_seen input ctxt s0 k(s u:S)p bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s p u ->Ya5 start ws ->Ydh cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->placed_at ws bs u ->slab_seen u.
Proof.
intros D start Site At Work Ps Pu.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Lim:w2n bs<=w2n Yy/\FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs)).
{ pose proof(YLL cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ps)as(hp&_&_&_&_&_&L&A1&A2&A3&A4&A5&Bs&_);split;[lia|exact Bs]. }
destruct Ps as(_&item&ad&inner& (Place&Pref) &_).
destruct Pu as(Place2&_).
pose proof(dispatch_ws _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pref)as Ws.
destruct(dispatch_slab input ctxt s0 k s ws bs D Site(proj2 Lim) (proj1 Lim)Work Place Ws)as(b2&w2&ch&nb&ki&li&Gb&Fo).
pose proof(dispatch_keys s u p(proj1(path_mapped _ _ _ _ M Site))At)as Keys.
destruct Fo as(W&Nb& (Ka&Kb&Kr) &_&_&_&_&_&_&_&Fr&Nw).
rewrite Ws in W;injection W as<-.
refine(placed_slab u ws bs nb Place2 _ _ _ _ Fr Nw(proj1 Lim)).
- rewrite Keys by(left;reflexivity);exact(proj2 Lim).
- rewrite Keys by(right;left;reflexivity);exact Ws.
- rewrite Keys by(right;right;left;reflexivity);exact Nb.
- split;[rewrite Keys by(right;right;right;left;reflexivity);exact Ka|split;[rewrite Keys by(right;right;right;right;left;reflexivity);exact Kb|exact Kr]].
Qed.
Theorem paid_slab {ow} input ctxt s0 k lower(s u h:S)op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh(Yax op))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->Yl h=Yl s ->Ya5 start ws ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->let Layout:=fun x=>Ydh cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->Y7 s ->let builder:=BuilderKeyBuffer buf in YfS s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbW s msg 152 ->YbW s msg 160 ->YcD bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YCE s tx -> (forall g sp sender recipient,reached QG.entry_call start Ybm g ->(forall r t,evaluate(Ybm,g)=(r,t) ->lower<=clock t) ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Layout g ->Ybw g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->all_reads(placed_at ws bs)Ybm g) ->sees_slab(Yh(Yax op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Leaf t To.
pose proof(proj1 Inv)as Ex.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
pose proof(YLL cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=Yax op)in*.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Ok:excludes_site read_mark(fun f=>in_list YlKB f||read_safe f)(Yh f0)=true)by(destruct Kind as[->| ->];[exact(proj1(proj2 read_paid_closed))|exact(proj2(proj2 read_paid_closed))]).
destruct(Ykq read_mark(in_list YlKB)read_safe(proj1 read_paid_closed)(Yh f0)h _ t(proj1 Mh)Ok To ltac:(vm_compute;reflexivity))as(f&c&caller&args&b&ls&rt&Nm&L&Here&Enter&In).
destruct(named_one _ _ Nm)as[<-|Small].
2:{ pose proof(small_layout cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X c caller f args D Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena Lay Links W1 W2 Targ Lk Small L Here)as Lc.
pose proof(reached_trans _ _ _ _ _ _ Hit(Yaa _ _ _ _ L))as Rc.
exact(small_body f caller args b ls rt(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ L))Small(pinned_slab cacheTag input ctxt s0 k s caller _ bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Rc Work Seed Lc)Enter t In). }
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> &tgt&v&pre&Path&Prefix&Data&Same0&Args).
set(en:=set_locals ls(dec_clock caller))in*.
assert(Reach:reached(Yh f0)h Ybm en)by exact(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached Yz s(Yh f0)h1 ->Yl h1=Yl s ->evaluate(before_mark Yb4(Yh f0),h1)=(None,pre1) ->rjbL h1 ev rec pre1/\Layout pre1/\Ybw pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq1:Yx h1=Yx s)as MG1.
assert(Ah:Y7 h1)by(unfold Y7,YaH;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix cacheTag h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind(path_mapped _ _ _ _ Ms Hit1)Fr Gap(Yey s h1 ev rec MG1 Ex)Before After(Yed s h1 ev MG1 Buf)Ah(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)Wr(Y4B s h1 tx Lk MG1(f_equal(@memaddrs 64 _)Eq1)(f_equal(@be 64 _)Eq1))Run1 Logic.I)as(Live&Q&_&_&LkP).
destruct(Yklt input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1 D U P Site Hit1 Body Low Op(path_mapped _ _ _ _ Ms Hit1)Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_&Ix1&_).
exact(conj Live(conj Q(YklR cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live&Q&_).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAq _ _ _ _ _ Path)as(w&RunW&Lw).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(Yklu input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))h Hit Eq pre Prefix Time)as(Tables&Log&Key).
pose proof(eq_trans Same0(eq_sym Data):Yx en=Yx pre)as Same.
assert(Ev:YE h ev)by(unfold YE;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(YVB h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)as(sender&recipient&From&Toward&Sender&Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(YbJ _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,Ycv bs tx msg fence first pre addr ->Ycv bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Ycf pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yjg pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp&_) &_&Ga).
pose proof(Yey pre en ev rec Same Exp)as St.
pose proof St as((Aev&Cur&Em&Pl) &_).
destruct Pl as(b0&sp0&cap&fp&top&_&_&_&_&_&_&_&Sp&_&_&_&Top).
refine(placed_seen input ctxt s0 k s t _ bs pl rows n bo arr tx log buf msg fence first ws kb X D Site(reached_trans _ _ _ _ _ _ Hit To)Work Seed _).
refine(Leaf en top sender recipient(reached_trans _ _ _ _ _ _ Site At)_ Aev Cur Em _ Sp Top _(Yeg pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables)_ From Toward(Pass _ Sender)(Pass _ Recipient)t In).
- intros r z Rn;exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Rn)).
- unfold Y7,YaH;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(Yvv cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qdf7.
Module Qdf8.
Import byte.
Import QIh QmG QFC QrB Qsx QpX Qdu QlU Qkf Qau QCK Qxp Qjt Qbs Qtk QJO QJP QFp Qat Qjd QbL QaE Qb0 QKJ QBc QmM QNw QNx QNm QNy QfL QHl QIx QMD QcK QxH QEF.
Import SiteTracker Qpv Qud QA3 QDI.
Import Qas Qw0 QOu QhM Qjl QMp.
Import Quc QaN MessageFields Qa6.
Import asm.
Import Classical.
Import HostMemory.
Import QHE QzQ QNu QJb QAB QdU QLI QE8 QLA QOI Qbj Qah QbO Qac QyU Qai QJ Qab QBa QY Qdm QG Qba.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import QT QN QU.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qao QQ Qaa QOc Qld Qkz QjZ QuB QDp QAI QMx Qqr QCL.
Import QuB QDp QAI QMx Qqr QCL QWb QzV QnM QdcN Qu2 QwP Qdew Qdf0 Qdf1 Qdf2.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(Yh guestFn_start_child).
Local Abbreviation message_site:=Quc.child_msg_site.
Lemma read_start_one {Seen:S->Prop}(e:S):code e=Yi ->Ya e(strlit "kind")(n2w 1) -> (reached child_body e Yfw(Yi0 e) ->all_reads Seen Yfw(Yi0 e)) ->all_reads Seen child_body e.
Proof.
intros C K All.
refine(ready_lexical[strlit "destroy_storage";strlit "increment_nonce";strlit "frame_start"]child_body e C ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(YvH _ _ _ _ Here _);unfold named in N;cbn[existsb List.map]in N|- *.
repeat rewrite orb_true_iff in N;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec in N|- *;intuition congruence. }
destruct(start_walk e x c L St)as[(In&_)|(z&Run&_&Rz&In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(Yap5 e K))in Run;injection Run as<-.
pose proof(YbI _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ In)Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
Theorem generic_ready {Seen:S->Prop}(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev -> (forall z m,reached Ybm g Yfw z ->generic_open g z m ev rec ->all_reads Seen Yfw z) ->all_reads Seen Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side All.
pose proof Em as(empty&Empty).
pose proof Ar as(hp&fp&sp0& (Hp&Fp&Sp0) &Ord).
rewrite Sp in Sp0;injection Sp0 as<-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(ready_lexical[strlit "start_child"]Ybm g(proj1 M)ltac:(vm_compute;reflexivity)_).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v&Rv&Lv&Slots&Gv&Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
pose proof Ord as(_&Fl&Lo&Hi&_).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev)ltac:(rewrite Gv;exact Sp)ltac:(rewrite Gv;exact Fp)Hi Side Fr Lv Here)as(m&Rx&_&Ea&Cm&Low&High&Gx&Addr&Quiet& (Dm0&Dm) &Keep).
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> &Ce&Ke&Se).
set(e:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Rv(YbI _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply read_start_one;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz)_).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(Yi0 e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(Yi0 e)=globals g|+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g|+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(Yi0 e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ce|].
split;[unfold Ya;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold Ya,Yi0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w&W);exists w;unfold Ya;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 m=true).
{ apply YKR;rewrite<-(proj2 Mx);exact Dm0. }
unfold YbA;repeat split;assumption||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(YdDD g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold Ya;rewrite Slots by(unfold YgLH;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite Yo in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
Theorem generic_quiet_ready {Seen:S->Prop}(g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ymy g ->all_reads Seen Ybm g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m _(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&Qz&_).
exact(open_quiet_ready z m(n2w 1)ev rec Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)).
Qed.
Section Pins.
Context(cacheTag:Ygv).
Theorem generic_paid_ready ws kb X input ctxt s0 k lower(g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybm g ->late_run lower Ybm g ->Ya5 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->empty_word g ->Y7 g ->YH ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->Ydh cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ybw g bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->Ya g(strlit "caller")sender ->Ya g(strlit "to")recipient ->Ycv bs tx msg fence first g sender ->Ycv bs tx msg fence first g recipient ->all_reads(placed_at ws bs)Ybm g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_ready g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m R(Mz&Cm&Kd&Sc&Ez&Cz&Az&Emz&Pz&Room&Low&Dm&_&Addr&Gother&Keep).
assert(Dz:memaddrs z=memaddrs g)by exact(YbJ _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz&Bdz&Pass).
destruct(Addr sender recipient Caller To)as(Cs&Cr).
exact(open_site_ready cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz ltac:(rewrite Gother by discriminate;exact Journal)Cs Cr(YgU g z _ _ _ _ _ sender Pass Sender)(YgU g z _ _ _ _ _ recipient Pass Recipient)).
Qed.
End Pins.
End Qdf8.
