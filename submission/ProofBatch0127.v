From Candidate Require Import ProofBatch0039 ProofBatch0044 ProofBatch0003 ProofBatch0028 ProofBatch0000 ProofBatch0007 ProofBatch0023 ProofBatch0126 ProofBatch0074 ProofBatch0036 ProofBatch0026 ProofBatch0024 ProofBatch0002 ProofBatch0013 ProofBatch0035 ProofBatch0006 ProofBatch0021 ProofBatch0012 ProofBatch0025 ProofBatch0056 ProofBatch0046 ProofBatch0041 ProofBatch0040 ProofBatch0001 ProofBatch0034 ProofBatch0011 ProofBatch0010 ProofBatch0054 ProofBatch0022 ProofBatch0005 ProofBatch0029 ProofBatch0014 ProofBatch0037 ProofBatch0055 ProofBatch0038 ProofBatch0009 ProofBatch0018 ProofBatch0004 ProofBatch0043 ProofBatch0063 ProofBatch0057 ProofBatch0091 ProofBatch0064 ProofBatch0067 ProofBatch0066 ProofBatch0058 ProofBatch0089 ProofBatch0084 ProofBatch0045 ProofBatch0082 ProofBatch0078 ProofBatch0062 ProofBatch0081 ProofBatch0077 ProofBatch0122 ProofBatch0092 ProofBatch0090 ProofBatch0124 ProofBatch0123 ProofBatch0047 ProofBatch0093 ProofBatch0106 ProofBatch0083 ProofBatch0085 ProofBatch0051 ProofBatch0065 ProofBatch0073 ProofBatch0052 ProofBatch0120 ProofBatch0087 ProofBatch0061 ProofBatch0086 ProofBatch0116 ProofBatch0020 ProofBatch0076 ProofBatch0095 ProofBatch0059 ProofBatch0072 ProofBatch0080 ProofBatch0119 ProofBatch0113 ProofBatch0094 ProofBatch0125 ProofBatch0070 ProofBatch0104 ProofBatch0103 ProofBatch0019 ProofBatch0088 ProofBatch0069 ProofBatch0053 ProofBatch0100 ProofBatch0101 ProofBatch0102 ProofBatch0098 ProofBatch0049 ProofBatch0097 ProofBatch0099 ProofBatch0096 ProofBatch0121 ProofBatch0071 ProofBatch0112 ProofBatch0111 ProofBatch0068 ProofBatch0075 ProofBatch0060 ProofBatch0114 ProofBatch0118 ProofBatch0108 ProofBatch0105.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list extra.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib Require Lia.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.

Module QcUQ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qcz Qde Qcn Qai Qav Qdk QG QJ QN QQ Qax.
Open Scope N_scope.
Definition YiS8(p:prog 64):=match p with
|Seq panLang.Skip(Dec m One _(Dec t One _ _))=>bool_decide(m=strlit "msg") &&bool_decide(t=strlit "te")
|_=>false end.
Theorem YiS9 {F}(start en:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaY en ->lower<=clock en ->Y8 en.
Proof.
intros M B U P At Cut.
refine(YkR YiS8 start en YaY lower _ _ _ _ _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros[];reflexivity.
- intros[]tail;reflexivity.
Qed.
End QcUQ.

Module QcUR.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QcUN QazK QAN Qf8 QnP QaA5 QaA7 QqR Qa9f Q8L Qab Qbn Qce QJ Qac Qaa QT QN QazI Qbw QQ QG Qbq QY QbX Qaf Qao Qax.
Open Scope N_scope.
Definition YiSA f:=YmA f&& (YbQ0 f||YbRJ f||YbRH f).




Local Opaque evaluate Yi YaI.
End QcUR.

Module QcUS.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QcUN QazK QAN Qf8 QnP QaA5 QaA7 QqR Qa9f Q8L Qab Qbn Qce QJ Qac Qaa QT QN QazI Qbw QQ QG Qbq QY QbX Qao Qaf Qax.
Open Scope N_scope.
Import QcUR Qrq QI9 QtT QgI QAv QdP Qbg QcD QcP Qao Qaf.
Definition YiSB(p:prog 64):=Ylh p||Yebz p.
Definition YiSC(p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>YbeT p f|_=>true end.
Example funding_dispatch_plan:YeR YiSB YiSA YaI=true/\
List.forallb YiSC(invariant_sites YiSB YaI)=true.
Proof. vm_compute;split;reflexivity. Qed.


Local Opaque evaluate Yi YaI.


Definition YiSD {F}(en:state 64 F)ev rec cap:=forall site f args,
List.In site(invariant_sites YiSB YaI) ->YN site f args ->YbeV f=true ->
f<>strlit "compute_jumpdests" ->YmA f=true ->YcE YaI en(fun s=>root_credit s ev rec cap)site f args.
Theorem YiSE {F}(start en:state 64 F)ev rec msg cap:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaI en ->
Yjf ev rec[] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->
w2n msg+176<=scratchStart ->YiSD en ev rec cap ->
(forall site args,List.In site(invariant_sites YiSB YaI) ->YN site(strlit "compute_jumpdests")args ->
YcE YaI en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args) ->
YdW YaI en(fun s=>root_credit s ev rec cap)YaI.
Proof.
intros M Base Root Geo Low Ev Link Ext Writes Bitmap.
pose proof(path_mapped _ _ _ _ M Root)as Me.
apply(YbPq YaI en _(fun x y=>YyR x y ev rec cap)
YiSB YiSA YaI(proj1 funding_dispatch_plan)).
- intros site I Q;apply orb_true_iff in Q as[Pure|Store].
+exact(YbPy YaI en site ev rec cap(proj1 Me)Pure).
+exact(YiS3 en ev rec msg cap Me Geo Low Ev Link Ext site Store).
- intros site f args I Allow Here;apply Bool.andb_true_iff in Allow as(Active&Cases).
destruct(YbQ0 f)eqn:Fee.
+unfold YbQ0 in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f.
*exact(YbPk YaI en site args ev rec cap Me Geo).
*exact(YbPn YaI en site args ev rec cap Me Geo).
+destruct(decide(f=strlit "compute_jumpdests"))as[->|NonBitmap];[exact(Bitmap site args I Here)|].
destruct(YbeV f)eqn:Remaining;[exact(Writes site f args I Here Remaining NonBitmap Active)|].
apply(YbOF YaI en site f args ev rec cap(proj1 Me)Active).
intros s b ls rt At Enter a InA;destruct(YbRJ f)eqn:Read.
*pose proof(YP _ _(proj1 Me)_ _ At)as C.
pose proof(Yeq Y0x YbRJ dispatch_readers_closed s f args b ls rt C Enter Read)as No.
split;intros e v st dst;[intros value R|intro R];
pose proof(YaT Y0x YbRJ dispatch_readers_closed _(set_locals ls(dec_clock s))_ st C No R)as Bad;discriminate Bad.
*destruct(decide(f=strlit "memcpy"))as[->|Different].
-- assert(Check:YiSC site=true)by(exact(proj1(forallb_forall _ _) (proj2 funding_dispatch_plan)site I)).
assert(Copy:YbeN site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];exact Check. }
apply YbeU in Copy;subst site;destruct Here as(_&Eq);change(YbeL=args)in Eq;subst args.
exact(YbeR start s b ls rt a M Base(Yn _ _ _ _ _ _ Root At)Enter
(proj1(YiS2 en ev rec a Geo Low InA))).
-- destruct(YbRP f Cases)as[Fee'|Data].
++change(YbQ0 f=true)in Fee';congruence.
++pose proof(YbeW f Data Different);congruence.
Qed.
End QcUS.

Module QcUT.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qav QcUN QcUQ QcUS QZL QaMo QiW QaF3 QU6 QaF6 Qnc Qda QI9 QQj Qdk Qf8 Qbn Qa9f QqR Qcn Qde Qab QZ Qac QQ QG QN QJ Qbw Qao Qaa Qaf Qaj Qau Qce Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst YaI.
Lemma YiSF f:YbeV f=true ->f<>strlit "compute_jumpdests" ->List.In f YbeX.
Proof.
unfold YbeV;rewrite existsb_exists;intros(g&In&E)Other;apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto.
Qed.
Theorem YiSG input ctxt s0 k depth en ev rec cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y8 depth ->reached QG.entry_call start YaY depth ->
reached YaY depth YaI en ->FLOOKUP(globals depth)(strlit "cur_cont")=Some(ValWord rec) ->
Yjf ev rec[] ->scratchStart<=w2n rec ->
(forall a,List.In a(YbOD ev rec) ->Yd7G en a) ->YiSD en ev rec cap.
Proof.
intros D start Arena Depth Body Ptr Geo Low Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Qau.Yae _ _ _ D)as Base.
pose proof(YP _ _(proj1 M)_ _ Depth)as C.
pose proof(Yn _ _ _ _ _ _ Depth Body)as Root.
destruct(YES start depth(proj1 M)Depth)as(_&actual&Current&Init).
rewrite Ptr in Current;injection Current as<-.
intros site f args I Here Class NotBitmap Active s b ls rt r t At Live Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root At))as Cs.
assert(G:forall key,List.forallb(entry_ok key YmA)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Keys;exact(Yap _ _ Keys(b,set_locals ls(dec_clock s))Cs
(Yz8 _ _ Keys _ _ _ _ _ _ Cs Enter Active)r t Run). }
apply(YbOE s t ev rec cap Live(G _(proj1 active_writer_table)) (G _(proj2 active_writer_table))).
intros a InA;assert(Above:w2n rec<=w2n a).
{ destruct Geo as((_&Roof&_) &Gap&_);change(w2n ev+280<=2965299200)in Roof;
destruct InA as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Order:Ygb en a).
{ intros p u Seen Mark;pose proof(Yn _ _ _ _ _ _ Body Seen)as Hit.
destruct(YbqD depth u(w2n rec)p C Init Hit Mark)as(fp&sp&Fp&Sp&Bound).
split;[exists fp,sp;repeat split;try assumption;lia|exact(YbqJ start depth u p M Base Depth Arena Hit Mark)]. }
exact(Yd7H input ctxt s0 k en a(memory s a)D Root ltac:(lia)Order(Tables a InA)
site f args(YiSF f Class NotBitmap)Here s b ls rt r t At eq_refl Enter Run Flow).
Qed.
End QcUT.

Module QcUU.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcUT QcUS QZL Qc6 Qad QG QT QN QJ Qao Qdk Qf8 QqR QQ Qcn QI2 Qaj Qau Qoz Qa9f.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiSH {F}(en:state 64 F) (ev rec:word 64):Prop:=
forall a,List.In a(YbOD ev rec) ->Yd7G en a.
End QcUU.

Module QcUV.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcUN QPY QaA7 Qbn Qa9f QqR Qbw Qag QQ QT QdP QnP Q8L QgI Qdk QN QJ Qac Qab QZ Qak QaG QaK Qdd Qc0 Q8M Qaf Qam QY QU Qbg QcD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiSI {F}(en:state 64 F)ev rec msg cap:
mapped en ->Yjf ev rec[] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
(forall site f args,YC6 f=true ->Qao.YN site f args ->
YcE YaY en(fun s=>root_credit s ev rec cap)site f args) ->
YdW YaY en(fun s=>root_credit s ev rec cap)YaY.
Proof.
intros M Geo Low Ev Link Ext Helpers.
refine(Yyl YaY en _(fun s t=>YyR s t ev rec cap)
YYO YbQb _ _ YaY direct_prepare_plan).
- intros p H;apply orb_true_iff in H as[Pure|Store];[exact(YbPy _ _ _ _ _ _(proj1 M)Pure)|].
destruct(YbQa _ Store)as[->|[->| ->]].
+intros s r t At Live Run Flow;pose proof(YJ5 _ _ _ _ _ Run Flow)as ->.
pose proof(proj2(Ybj s t _ _ Run))as Gl.
apply(YbOE s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct Geo as((_&Roof&_) &Gap&_);change(w2n ev+280<=2965299200)in Roof.
refine(YrW s t _ _ _(w2n ev+200) (path_mapped _ _ _ _ M At)
(Ydx s _ ev 200(proj1(proj1 Live)))_ Run a _).
*rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*destruct InA as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+exact(YbPp YaY en ev rec cap Geo).
+intros s r t At Live Run Flow;pose proof(YJ5 _ _ _ _ _ Run Flow)as ->.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(YboV en s ev msg(proj1 M)Ev(Ycf en ev 112 M(proj1 Geo)ltac:(lia)eq_refl)Link At)as LocalMsg.
destruct(Yj s ev 72)as[w]eqn:Read.
pose proof(YeI s ev 72 w(proj1(proj1 Live)) (Ycf s ev 72 Ms(proj1 Geo)ltac:(lia)eq_refl)Read)as Value.
destruct(YbH s t _ _ _ _(Ybd s _ msg(n2w 48)LocalMsg)Value Run)as(_&_&Keep).
pose proof(proj2(Ybj s t _ _ Run))as Gl;apply(YbOE s t ev rec cap Live);try(now rewrite Gl).
intros a InA;apply Keep;intro Eq;pose proof(proj1(YiS2 en ev rec a Geo Low InA))as Floor.
subst a;rewrite Yq in Floor by(unfold scratchStart in Ext;change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args H Here;apply orb_true_iff in H as[Help|Read];[exact(Helpers site f args Help Here)|].
apply bool_decide_spec in Read;subst f;intros s b ls rt r z At Fund(vs&_&Lookup&_)Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as Cs.
assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
exact(YyR s z ev rec cap(Ydk _(@Yg5 F)
(Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z r Cs Run)Fund).
Qed.
End QcUV.

Module QcUW.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QnP QaA5 QaA7 QqR Qa9f Qbn Qce QJ Qac Qaa Qaf QN QT Qbw QQ Qao Q8L QgI QdP QI3 Qam.
Open Scope N_scope.
Section Calls.
Variable spatial:funname->bool.
Variable writer_depth:nat.
Fixpoint funding_call_check(n:nat)(f:funname):bool:=
if YbQ0 f then true else if YmA f&&bounded_writers spatial writer_depth f then true else
match n with O=>false|S k=>match FLOOKUP Yi f with
|Some(_,(body,_))=>YeR Ylh(funding_call_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64)(cap:N).
Hypothesis M:mapped start.
Hypothesis Geo:Yjf ev rec[].
Hypothesis Writers:forall site s f args b ls rt,reached root start site s ->YN site f args ->spatial f=true ->
QJ.entry_call s f args b ls rt ->YbPx b(set_locals ls(dec_clock s))ev rec.
Local Opaque evaluate Yi guestAst.


End Calls.
End QcUW.

Module QcUX.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcUN QPY QaA7 Qbn Qa9f QqR Qbw Qag QQ QT QdP QnP Q8L QgI Qdk QN QJ Qac Qab QZ Qak QaG QaK Qdd Qc0 Q8M Qaf Qam QY QU Qbg QcD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QcUP QcUT QcUU QcUS QcUV Qa9f QbX Qoz QaA9 Qqv QJJ Qf8 QaF QQ QG Qac Qab Qaa Qaj Qau QbZ Qao Qcn Qde QcUW QCk Qtm Qu9 Q0D Qbu Qce Qah QDT.
Definition YiSJ f:=Ybow f||bool_decide(f=strlit "acct_new") ||bool_decide(f=strlit "sk_make").
Definition YiSK(p:prog 64):=match p with StoreByte a e=>Ybot a e|_=>false end.
Definition YiSL p:=Ylh p||YiSK p||copy_mark p.
End QcUX.

Module QcUY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy Qbi QDl QBG Q5W QrA QZ.
Definition YiSM {F}(s:state 64 F)msg:=Ybi s msg 40<=16777216 \/Yj s msg 40=panSem.Word(n2w 30000000).


Import Qud QT0 QwM Qai QvI.
Lemma YiSN {F}(start last:state 64 F)msg:mapped start ->(forall s,clock last<=clock s ->reached QG.entry_call start Yhm s ->Ya s(strlit "msg")msg ->YWV s msg/\YiSM s msg) ->
reached QG.entry_call start(YqY(strlit "process_message"))last ->Ya last(strlit "msg")msg ->
YiSM last msg.
Proof.
intros M Source At Msg;destruct(YeF _ _ _ _ _ _ ordinary_route_checked(proj1 M)At)as(entry&R&Steps).
pose proof(YMo _ _ _ _ _ Steps)as Earlier.
change(follows_route(YoZ++[seq_first;conditional_no])Yhm entry(YqY(strlit "process_message"))last)in Steps.
destruct(YGz _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YP _ _(proj1 M)_ _ R)as C.
destruct(YUP entry u p C Prefix)as(Slot& ->);apply YbS8 in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:Ypq entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd7p entry u _ msg C Reg Prefix(msg+n2w 40)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold YiSM,Ybi,Yj in*;now rewrite Keep.
Qed.
End QcUY.

Module QcUZ.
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
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap.
Theorem YiSO {F}(s t:state 64 F)parent prev msg ret:
mapped s ->Y8 s ->w2n msg+176<=scratchStart ->Ybh s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "kind")(n2w 0) ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child/\Yjf child rec[] /\root_credit t child rec(Ybi s msg 40) /\spendable t child=Ybi s msg 40.
Proof.
intros M Arena Range Empty Ev Cur K Msg E.
pose proof Arena as Arr;destruct Arr as(hp&fp&sp& (Hp&Fp&Sp) &Lo&High&Floor&Order&Top&Align).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Fit:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
destruct(Yj s msg 120)as[len]eqn:L;destruct(Yj s msg 40)as[reg]eqn:R;destruct(Yj s msg 48)as[bank]eqn:B.
pose proof(YGi s t parent msg fp sp len ret M Ev Msg Fp Sp Order(or_introl Gap)Fit L E)as Length.
destruct(YaxL s t parent prev msg len reg bank ret M Arena Range Ev Cur K Msg L Length R B E)
as(child&rec& -> &Ct&Kind&Et&Sep&Room&Reg&Reserve&_).
destruct(Yaym s t parent(n2w 0)msg fp sp len reg bank(ValWord child)M Empty Ev(ex_intro _ prev Cur)
K Msg Fp Sp Order(or_introl Gap)Fit L Length R B E)as(c&Eq&_&_&_&Spill);injection Eq as<-.
destruct(YbQI s t _(proj1 M)ltac:(exists fp,sp;repeat split;assumption)E)as(c&Eq&Record);injection Eq as<-.
exists child,rec;split;[reflexivity|split;[split;[exact Record|split;[exact Sep|intros f[]]]|]].
assert(Same:spendable t child=Ybi s msg 40)by(unfold spendable,Ybi;rewrite Reg,Spill,R;cbn;lia).
split;[split;[exact(conj Et(conj Ct(spill_root t child rec Kind)))|lia]|exact Same].
Qed.
End QcUZ.

Module QcUa.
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
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QbE QaL Qdk Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QqR QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa Qoz QI2 Qud QwM QaCt Qw0 QBG Qdi QD2 QbC.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import Qau QwM Qdn Qdk QbE QcUY QcUZ Qai Qab QqR QjH Qju Qaka Qba Qgn QT0 Qoz QvI.
Definition YiSP {F}(s:state 64 F)child rec gas:=
Ypx s child rec/\spendable s child=gas/\exists n,Yze 1 s=Some n/\gas+1<=n<=gas+2.
Lemma YiSQ {F}(s:state 64 F)ev rec gas:QqR.root_credit s ev rec gas ->spendable s ev=gas ->YiSP s ev rec gas.
Proof.
intros((E&C&Chain) &Bound)Value.
assert(Tag:Yj s rec 16=panSem.Word(n2w 0))by(inversion Chain;subst;try assumption;match goal with H:spill_chain _ _ _[] |- _=>inversion H end).
assert(Single:Ypx s ev rec)by(exact(conj E(conj C Tag))).
split;[exact Single|split;[exact Value|]];rewrite(Ydh9 s ev rec Single);eexists;split;[reflexivity|].
unfold spendable in Value;unfold Yhd;destruct(_&&_)%bool;lia.
Qed.
Theorem YiSR input ctxt s0 k s lower(fallback:Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall proc msg,lower<=clock proc ->reached QG.entry_call start Ych proc ->Ya proc(strlit "msg")msg ->
(YbQT proc msg/\YiSM proc msg) \/fallback) ->lower<=clock s ->reached QG.entry_call start prepared s ->
fallback \/
exists u child rec gas work,reached QG.entry_call start after_open_site u/\evaluate(preparation,u)=(None,s) /\
source_work YI preparation u=Some work/\Yjf child rec[] /\(gas<=16777216 \/gas=30000000) /\YiSP u child rec gas/\
((YiSP s child rec gas/\work=YbA7) \/exists en fin ret j,
reached preparation u YaY en/\YiSP en child rec gas/\evaluate(YaY,en)=(Some(panSem.Return ret),fin) /\
source_work YI YaY en=Some j/\Yy s=Yy fin/\work=YbA6+j).
Proof.
intros D start Fund Time Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
destruct(YbdY start s C Site)as(x&u&en&z&ret&T&Open&Enter&Body&Kind& (msg&Msg&Arg) &Same&Back&At&Prep).
destruct(YbdW start x msg C Open Arg)as(proc&Earlier&Process&Name&Frame).
destruct(Fund proc msg ltac:(lia)Process Name)as[(Operand&Amount)|Other].
{ right;pose proof(eq_trans Same Frame)as From.
destruct(YbQU proc en msg From Operand)as(Arena&Range&Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=Ybi en msg 40).
assert(Bound:gas<=16777216 \/gas=30000000).
{ unfold gas,Ybi,Yj;rewrite Memory;destruct Amount as[Low|Fixed];[now left|right;unfold Yj in Fixed;now rewrite Fixed]. }
pose proof(YeE input ctxt s0 k _ _ en(strlit "evm_empty")D Enter ltac:(cbn;auto))as Empty.
destruct(YeE input ctxt s0 k _ _ en(strlit "cur_cont")D Enter ltac:(cbn;auto))as(prev&Cur).
destruct(YeE input ctxt s0 k _ _ en(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Ev).
destruct(YiSO en z parent prev msg ret(path_mapped _ _ _ _ M Enter)Arena Range Empty Ev Cur Kind Msg Body)as(child&rec&_&Geo&Credit&Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,Yy v=Yy z ->YiSP v child rec gas).
{ intros v Eq;apply(YiSQ v child rec gas(YyR z v _ _ _ Eq Credit)).
unfold spendable,Ybi,Yj;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(YaN YI preparation u)as(work&W).
exists u,child,rec,gas,work;split;[exact At|split;[exact Prep|split;[exact W|split;[exact Geo|split;[exact Bound|split;[exact(Copy u Back)|]]]]]].
destruct(YBd u s work(YP _ _ C _ _ At)Prep W)as[(Eq&Price)|(e&f&v&j&_&Eq&Eval&Grade&Final&Price&_&R)].
- left;exact(conj(Copy s(eq_trans Eq Back))Price).
- right;exists e,f,v,j;exact(conj R(conj(Copy e(eq_trans Eq Back))(conj Eval(conj Grade(conj Final Price))))). }
now left.
Qed.
End QcUa.

Module QcUb.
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
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import Parameters.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QbE QaL Qdk Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QqR QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa Qoz QI2 Qud QwM QaCt Qw0 QBG Qdi QD2 QbC.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import Qau QwM Qdn Qdk QbE QcUY QcUZ Qai Qab QqR QjH Qju Qaka Qba Qgn QT0 Qoz QvI QcUa Qeh Qgy Qbv QyA.






Definition YiSS {F}(cap:N)(start post:state 64 F):=
exists u child rec gas work,reached QG.entry_call start after_open_site u/\evaluate(preparation,u)=(None,post) /\
source_work YI preparation u=Some work/\Yjf child rec[] /\(gas<=cap) /\YiSP u child rec gas/\
((YiSP post child rec gas/\work=YbA7) \/exists en fin ret j,
reached preparation u YaY en/\YiSP en child rec gas/\evaluate(YaY,en)=(Some(panSem.Return ret),fin) /\
source_work YI YaY en=Some j/\Yy post=Yy fin/\work=YbA6+j).
End QcUb.

Module QcUc.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcUN QPY QaA7 Qbn Qa9f QqR Qbw Qag QQ QT QdP QnP Q8L QgI Qdk QN QJ Qac Qab QZ Qak QaG QaK Qdd Qc0 Q8M Qaf Qam QY QU Qbg QcD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import Qav QcUQ QcUP QcUT QcUU QcUS QcUV Qa9f QbX Qoz QaA9 Qqv QJJ Qf8 QaF QQ QG Qac Qab Qaa Qaj Qau QbZ Qao Qcn Qde.
Definition YiST {F}(en:state 64 F)ev rec cap:=
(forall site args,YN site(strlit "set_delegation")args ->
YcE YaY en(fun s=>root_credit s ev rec cap)site(strlit "set_delegation")args) /\
(forall site s args b ls rt,reached YaY en site s ->YN site(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->YeW b(set_locals ls(dec_clock s))(ev+n2w 112)%w).
End QcUc.

Module QcUd.
Import Base.
Import extra.

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 QkA Qce Qjt QZ QlN QjU QaF QbM Qaj QmU QqQ Qiy QoB Qq5 QbI QaU QQ QbT QaL Qns Qdk Qk1 Qab Qai QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Ql9 QJ Qac Qiu Qb7 QmD Qcy Qaa QN QG Qat Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH.
Import HostMemory.
Import Qe7 Qk0 Qjj BBCopy QtI QqV Qqk Qdg Qau Qb3 Qaj Qs2 QQ Qai QtJ Qe4 Qua QN QjM QG QvK Qu7 QpI Qil Qjk Quk Qvh Qvc QtU QvM QvO QvR.
Import Parameters SourceSemantics.
Import Qrt QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU Qar.

Import QaX Qbm.

Import Qbe Qnt QbM Qcz QcO QlT Qo3 Qid Qlc QdH Qb3 QkM Qd3 QaJ QZ Qac Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qdg QjL Qn2 Qnp Qga Qhl.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QkR QvY QvZ.
Import Qjk QRO Qqv QaF Qag Qap QbM6 QbIM QbIJ QbPd QbI2 QbI3 QbI8 Qaa QJ Qao Qaf QG QbE8 QbEB QQ QN QT QbEC Qab Qau Qaj QyA Qam Qdk QY QJJ QbJN QC0 QaF6 Qav QxK Q7f QbX QZb QbNq Qda QbZ Q6a QaL Qfa Qai QdQ QbPm QbPk QuT QXB Q97 QXp QNJ QNs QcR QcUX QWM QjH QcUW QCk Qtm Qu9 Q0D Qbu Qce Qah QDT.
Import panSem.
Import Qa9f Qbn Qce QJ Qac Qaa Qaf QN QT Qbw QQ Qao QI3 Qam Qtm Qu9 Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import Qf8 Q0D QUx Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QNs QNJ Qtm QWM QCk QcUX.
Import ffi.
Import lemmas.
Import QBu QbU Qwr Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 Qud QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUY QcUZ Qab QqR QjH Qju Qaka Qba Qgn QT0 Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau QfW.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcUN QPY QaA7 Qbn Qa9f QqR Qbw Qag QQ QT QdP QnP Q8L QgI Qdk QN QJ Qac Qab QZ Qak QaG QaK Qdd Qc0 Q8M Qaf Qam QY QU Qbg QcD.
Import SourceSemantics.
Import QcUP QcUT QcUU QcUS QcUV Qa9f QbX Qoz QaA9 Qqv QJJ Qf8 QaF QQ QG Qac Qab Qaa Qaj Qau QbZ Qao Qcn Qde QcUc QcUQ QdK QvT Qjs Qai Qav.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 



Lemma YiSU input ctxt s0 k en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycs en ->scratchStart<=w2n addr ->
forall p u g xs q loc sh,reached Ycs en p u ->YN p g xs ->YiSJ g=true ->YbpA g=false ->
QJ.entry_call u g xs q loc sh ->YeW q(set_locals loc(dec_clock u))addr.
Proof.
intros D start Root Floor p u g xs q loc sh Visit Call Class Un Entry.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
pose proof(YP _ _(proj1 M)_ _ Root)as C.
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
unfold YiSJ in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[More|Acct]|Sk].
- destruct(YbpB g More)as[Eq|[Eq|Other]];[subst g|subst g|rewrite Un in Other;discriminate Other].
+exact(Ybp7 start u p xs q loc sh addr M Base All Call Entry Floor).
+exact(Ybp9 input ctxt s0 k en p u xs q loc sh addr D Root Visit Call Entry Floor).
- apply bool_decide_spec in Acct;subst g.
assert(G:YhL start(strlit "empty_trie_root")).
{ change(YhL s0(strlit "empty_trie_root"));eapply(Y08 _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(Ybo7 start u p xs q loc sh addr M Base G All Call Entry Floor).
- apply bool_decide_spec in Sk;subst g.
destruct(Ybnv start M Base(Ybnw _ _ D)p u All)as(buf&Buf&End).
destruct Entry as(vs&A&L&Tick);pose proof(YP _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(Ybny(set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).

Qed.

Definition YiSV {F} root(start:state 64 F)ev rec:=forall site s f args b ls rt,
reached root start site s ->YN site f args ->YiSJ f=true ->QZb.hash_site site f=true ->
QJ.entry_call s f args b ls rt ->YbPx b(set_locals ls(dec_clock s))ev rec.
Definition YiSW f:=checked_writer_sites YiSJ QZb.hash_site 12 panLang.Skip f.
Fixpoint marked_funding(n:nat)(f:funname):bool:=
if YbQ0 f then true else if YmA f&&YiSW f then true else
match n with O=>false|S k=>match FLOOKUP Yi f with
|Some(_,(body,_))=>YeR Ylh(marked_funding k)body|None=>false end end.
Example marked_delegation_checked:YeR YiSL(marked_funding 10)Ycs=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YiSX {F} root(start:state 64 F)ev rec:code start=Yi ->YiSV root start ev rec ->
forall site s f args b ls rt a,reached root start site s ->YN site f args ->YiSW f=true ->
QJ.entry_call s f args b ls rt ->List.In a(YbOD ev rec) ->YeW b(set_locals ls(dec_clock s))a.
Proof.
intros C Writers site s f args b ls rt a At Here Good Enter InA.
refine(YfXH YiSJ QZb.hash_site root start a C
(fun q u g xs p loc sh V H K Mk E=>Writers q u g xs p loc sh V H K Mk E a InA)12 site s f args b ls rt At Here _ Enter).
unfold YiSW in Good;cbn[checked_writer_sites]in Good|-*;destruct(YiSJ f);[|exact Good].
unfold QZb.hash_site in Good|-*;destruct(bool_decide(f=strlit "keccak256"));[discriminate Good|reflexivity].
Qed.

Theorem YiSY {F} root(start:state 64 F)ev rec cap:mapped start ->Yjf ev rec[] ->YiSV root start ev rec ->forall fuel,forall site f args,marked_funding fuel f=true ->YN site f args ->
YcE root start(fun s=>root_credit s ev rec cap)site f args.
Proof.
intros M Geo Writers;induction fuel as[|fuel IH];intros site f args Good Here;cbn[marked_funding]in Good.
all:destruct(YbQ0 f)eqn:Fee.
1,3:unfold YbQ0 in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f;
first[exact(YbPk root start site args ev rec cap M Geo)|exact(YbPn root start site args ev rec cap M Geo)].
all:destruct(YmA f&&YiSW f)eqn:Space.
2:discriminate Good.
1,2:apply Bool.andb_true_iff in Space as[Active W];apply(YbOF root start site f args ev rec cap(proj1 M)Active);
intros s b ls rt At Enter a InA;exact(YiSX root start ev rec(proj1 M)Writers site s f args b ls rt a At Here W Enter InA).
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Good;[|discriminate Good].
intros s b ls rt r t At Prior Enter E Flow;pose proof(YP _ _(proj1 M)_ _ At)as Cs.
pose proof Enter as(vs&A&L&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(Yyl root start _(fun x y=>YyR x y ev rec cap)Ylh
(marked_funding fuel) (fun p Pure=>YbPy root start p ev rec cap(proj1 M)Pure)IH body Good)as Keep.
apply(Keep _ _ _ Inside(YyR s(set_locals ls(dec_clock s))ev rec cap eq_refl Prior)E).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.

Theorem YiSZ {F}(start en:state 64 F)ev rec cap:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycs en ->
Yjf ev rec[] ->scratchStart<=w2n rec ->
YiSV Ycs en ev rec ->
YdW Ycs en(fun s=>root_credit s ev rec cap)Ycs.
Proof.
intros M B Root Geo Low Writers;pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(Yyl Ycs en _(fun s t=>YyR s t ev rec cap)YiSL
(marked_funding 10)_(YiSY Ycs en ev rec cap Me Geo Writers 10)
Ycs marked_delegation_checked).
intros p Q;unfold YiSL in Q;repeat rewrite Bool.orb_true_iff in Q;destruct Q as[[Pure|Header]|Copy].
- exact(YbPy _ _ _ _ _ _(proj1 Me)Pure).
- destruct p;try discriminate Header;intros s r t At Live Run Flow.
pose proof(YP _ _(proj1 Me)_ _ At)as C.
apply(YbOE s t ev rec cap Live).
+exact(Yap _ _(proj1 active_writer_table) (StoreByte e e0,s)C eq_refl r t Run).
+exact(Yap _ _(proj2 active_writer_table) (StoreByte e e0,s)C eq_refl r t Run).
+intros a InA;assert(Floor:=proj1(YiS2 en ev rec a Geo Low InA)).
refine(YgR(StoreByte e e0)s a C _(StoreByte e e0,s)(reached_root _ _)eq_refl r t Run).
refine(YbRF(fun _ _=>false)Ybot(fun _=>false) (StoreByte e e0)s a Header _ _ _).
*intros site u f args b ls rt Visit Here Bad;discriminate Bad.
*intros ad va u dst val Visit Bad;discriminate Bad.
*intros ad va u dst Visit Mark Dest;exact(Ybou start u ad va dst a M B Floor
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Visit))Mark Dest).
- intros s r t At Live Run Flow.
destruct header_parents as(_&_&_&_&_&_&_&Parent).
pose proof(Y7D _ _ _ _ _ _ Parent eq_refl(proj1 M)
(Yn _ _ _ _ _ _ Root At)Copy)as ->.
refine(YbMf Ycs en _(fun x y=>YyR x y ev rec cap)None _ _ eq_refl _ s r t At Live Run Flow).
apply(YbOF Ycs en Ybog(strlit "memcpy")copy_args ev rec cap(proj1 Me)eq_refl).
intros u b ls rt Hit Enter a InA;exact(Ybov start u Ybog copy_args b ls rt a M B
(proj1(YiS2 en ev rec a Geo Low InA)) (Yn _ _ _ _ _ _ Root Hit)eq_refl(conj eq_refl eq_refl)Enter).
Qed.




 
End QcUd.

Module QcUe.
Import QcUJ.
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
Import QBu QbU Qwr Qab QcR QbPd QZb Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import panLang.
Import Qf8 Q0D QUx.
Import Parameters.
Import Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QCk QNs QNJ Qtm QWM QaEw QaEx QaEy QaEv QQv QaF3 Qnc QU6 QaF6 Qda Qav QaAc Qa5u Qkw Qwe QqE QiW QbPd QZb QyA QdK Qik QZL Qer QcUM.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YiSa input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(YaY,en))) ->YiRb en ->YiRi start en.
Proof.
intros D start Setters Last Sites ev rec msg Depth Root Gap Cells Floor Ext Value EntryArena.
destruct(YES start en(evaluate_decls_functions _ guestAst s0 D)Depth)as(Cursor&actual&Ptr&Init).
rewrite(proj1(proj2 Root))in Ptr;injection Ptr as<-.
assert(Raw:forall entry,reached YaY en Ycs entry ->forall site s f args b ls rt,
reached Ycs entry site s ->YN site f args ->YbpA f=true ->
QJ.entry_call s f args b ls rt ->forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->
YeW b(set_locals ls(dec_clock s))addr).
{ intros entry Deleg site s f args b ls rt Visit Here _ Enter addr Field.
apply(YfXK Ycs entry b _ addr(YbK _ _ _ _ _ _ _ _ _ Visit Here Enter)).
refine(YiRc input ctxt s0 k en entry ev msg addr D Sites Depth Deleg EntryArena(proj1 Root)
ltac:(lia)Cells Value Ext _ _ _).
- destruct Field as[->| ->];rewrite Yq by(pose proof(proj1 Cells);lia);lia.
- apply(Yg54 start en rec _(evaluate_decls_functions _ guestAst s0 D)Depth(proj1(proj2 Root))).
destruct Field as[->| ->];rewrite Yq by(pose proof(proj1 Cells);lia);lia.
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Field as[Eq|Eq];rewrite Eq in Bad;
destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Bad by(pose proof(proj1 Cells);lia);lia. }
pose proof(YbpC input ctxt s0 k en ev rec msg D Depth Root Gap Cells Floor Ext Value Raw)as Delegate.
assert(C:code en=Yi)by exact(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Depth).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
intros site f args Helper Here;unfold YC6 in Helper;apply orb_true_iff in Helper as[H|H];apply bool_decide_spec in H;subst f.
- apply(YbMp _ _ _ _ _ _ _ C);[vm_compute;reflexivity|].
intros s b ls rt At Enter Local;exact(proj2(Delegate _ _ _ _ _ _ At Here Enter)Local).
- intros s b ls rt r t At Credit Enter Run Flow;apply YbMo in Credit.
pose proof(YP _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&L&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Body:reached YaY en YaI entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(V:Yj s ev 112=panSem.Word msg).
{ apply(Yboc en s ev msg site args C Value);try assumption.
apply(Yboe en ev msg Me(proj1 Root)Cells Value Ext ltac:(lia)).
intros q u xs p loc sh Visit Call E;exact(proj1(Delegate _ _ _ _ _ _ Visit Call E)). }
assert(Offset:w2n(rec+n2w 16)%w=w2n rec+16)by(apply Yq;pose proof(proj1 Cells);lia).
assert(Ord:Ygb entry(rec+n2w 16)%w).
{ intros q u Seen Mark;split.
2:{ exact(YbqJ start en u q M(Yae _ _ _ D)Depth EntryArena(Yn _ _ _ _ _ _ Body Seen)Mark). }
destruct(YbqD en u(w2n rec)q C Init(Yn _ _ _ _ _ _ Body Seen)Mark)as(fp&sp&Fp&Sp&Bound).
exists fp,sp;repeat split;try assumption;lia. }
assert(End:lower+1<=clock t+1)by(pose proof(YiRg _ _ _ _ _ _ Body Run)as T;lia).
pose proof(YbpW input ctxt s0 k entry ev msg(rec+n2w 16)%w r t D
(Yn _ _ _ _ _ _ Depth Body)(proj1 Credit)Cells V Ext ltac:(lia)ltac:(lia)
(YbqL entry _ _(path_mapped _ _ _ _ Me Body)Ord) (Yd7H input ctxt s0 k entry(rec+n2w 16)%w(memory entry(rec+n2w 16)%w)D(Yn _ _ _ _ _ _ Depth Body)ltac:(lia)Ord
(timed_setter_frames start entry t r(lower+1)_ Setters(Yn _ _ _ _ _ _ Depth Body)Run Flow End))Run Flow)as Mem.
assert(Allowed:YmA(strlit "prepare_dispatch")=true)by(vm_compute;reflexivity).
assert(G:forall key,List.forallb(entry_ok key YmA)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(Yap _ _ Table(YaI,entry)Cs(Yz8 _ _ Table _ _ _ _ _ _ Cs Enter Allowed)r t Run). }
apply YbMo;destruct Credit as(E&Cur&K);unfold Ypx;rewrite(G _(proj1 active_writer_table)),(G _(proj2 active_writer_table)).
split;[exact E|split;[exact Cur|unfold Yj;rewrite Mem;exact K]].
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qjy QaqS QjU Qjt Qdk QnP QJJ Qqv QAN Qf8 QCk Qrq QI9 QtT QWM QNJ Qtm QNs QbZ Qap Qd9 QY QbX Qce Qah QQ Qaj Qau Qam Qaa QG QJ Qaf Qao QN QT QaEw QiW QaMo Qda QaF6 QU6 Qav Qbu QaU Qab QZ QcR QbPd QbM0 QyA QZb QdK Qik QZL Qer QcC4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Local Example empty_dispatch_decl:
FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaI,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YiSb input ctxt initial k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(YaY,en))) ->YiRb en ->Yhi3 start en.
Proof.
intros D start Setters Last Sites ev msg a Depth Active Message Extent Record Cells Above Fresh
Arena Order cell Later Region p f args s body ls rt result z Helper Here Visit Entry Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Depth)as Me;pose proof(proj1 Me)as Code.
pose proof(YP _ _ Code _ _ Visit)as Cs.
assert(Delegated:forall q v xs bd loc sh,reached YaY en q v ->YN q(strlit "set_delegation")xs ->
QJ.entry_call v(strlit "set_delegation")xs bd loc sh ->forall c,c=(ev+n2w 112)%w \/
(w2n a<w2n c/\Ye08 ev c) ->YeW bd(set_locals loc(dec_clock v))c).
{ intros q v xs bd loc sh At Call Enter cell' Choice.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycs,One)))by(vm_compute;reflexivity).
assert(Id:bd=Ycs).
{ destruct Enter as(vs&_&L&_);exact(Yai _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ At)Fn L). }
subst bd;pose proof(YbK _ _ _ _ _ _ _ _ _ At Call Enter)as Deleg.
refine(YiRc input ctxt initial k en _ ev msg cell' D Sites Depth Deleg Arena Active
(proj1 Record)Cells Message Extent _ _ _).
- destruct Choice as[->|[Later' _]];[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Record);lia|lia].
- destruct Order as(fp&sp&Fp&Sp&R);exists fp,sp;split;[exact Fp|split;[exact Sp|]].
destruct Choice as[->|[Later' _]];[rewrite Yq by(pose proof(proj1 Cells);lia);
destruct Fresh as(l&data&Below&Buffer&Header&_);lia|lia].
- intros i In Bad;apply(f_equal w2n)in Bad.
destruct Choice as[Eq|[Later' [Below|Eq]]];try rewrite Eq in Bad;
destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Bad by(pose proof(proj1 Cells);lia);lia. }
unfold YC6 in Helper;apply orb_true_iff in Helper as[Name|Name];apply bool_decide_spec in Name;subst f.
- exact(YgR body(set_locals ls(dec_clock s))cell Cs
(Delegated p s args body ls rt Visit Here Entry cell(or_intror(conj Later Region)))
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs Entry)result z Run).
- pose proof Entry as(vs&Operands&Lookup&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cs empty_dispatch_decl Lookup)as ->.
set(inner:=set_locals ls(dec_clock s))in*.
assert(Entered:reached YaY en YaI inner).
{ eapply reached_child;[exact Visit|].
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(Yn _ _ _ _ _ _ Depth Entered)as Root.
assert(Value:Yj s ev 112=panSem.Word msg).
{ apply(Yboc en s ev msg p args Code Message);try assumption.
assert(Ace:w2n a<w2n ev)by(destruct Fresh as(l&data&Space&Buffer&Header&_);lia).
apply(Yboe en ev msg Me Active Cells Message Extent ltac:(lia)).
intros q u xs bd loc sh At Called Enter;exact(Delegated q u xs bd loc sh At Called Enter
(ev+n2w 112)%w(or_introl eq_refl)). }
pose proof(proj2(Yak _ _(proj1 active_writer_table)
YaY en _ _ Code depth_keeps_active Visit))as Current.
assert(Cur:FLOOKUP(globals inner)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Current Active).
assert(Ord:Ygb inner cell).
{ intros q u At Mark.
pose proof(Yn _ _ _ _ _ _ Entered At)as Within.
split;[|exact(YbqJ start en u q Map(Qau.Yae _ _ _ D)Depth Arena Within Mark)].
destruct(YbqD en u(w2n a)q Code Order Within Mark)
as(fp&sp&Fp&Sp&Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Watched:scratchStart<=w2n cell)by lia.
assert(Away:forall i,i<=192 ->i<>88 ->cell<>(ev+n2w i)%w).
{ destruct Region as[Below|AtLog];[exact(YbpT ev cell Cells Below)|].
intros i Small Diff Eq;apply(f_equal w2n)in Eq;rewrite AtLog in Eq.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
rewrite !YvQ in Eq by lia;lia. }
assert(End:lower+1<=clock z+1)by(pose proof(YiRg _ _ _ _ _ _ Entered Run)as T;lia).
exact(YbpV input ctxt initial k inner ev msg cell result z
D Root Cur Cells Value Extent Watched Away
(YbqL inner cell _(path_mapped _ _ _ _ Me Entered)Ord)
(Yd7H input ctxt initial k inner cell _ D Root Watched Ord(timed_setter_frames start inner z result(lower+1)cell Setters Root Run Flow End))Run Flow).
Qed.

Import Base.
Import extra.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qrt QaM Qaz Qrf Qtq QsA Qtg QaC Qtp Qtu QsY Qsf Qtk QoP Qtj.

Import Qtt.

Import QU Qar.

Import QaX Qbm.

Import Qbe Qnt QbM Qcz QcO QlT Qo3 Qid Qlc QdH Qb3 QkM Qd3 QaJ QZ Qac Qi7 QiR Qnz Qlx QdL QgF Qcg QdB Qng QpA Qad Qme Qrn Qbj QoC Qpz Qan QrK Qi4 QiF QfY Qba Qqj Qfv Qse Qcu Qok QbB Qcm Qc4 Qat QaE Qa4 Qb4 Qak Qi5 Qju Qne QcL Qcd QcE Qbk Qa9 QaB Qmz QcQ Qdm QaT Qkv QfV Qtd Qdg QjL Qn2 Qnp Qga Qhl.
Import QrQ Qe4 QtJ QoF QnX QhA QoI BBPc QrY BBJump BBSwap Qr8 Qsa Qsb Qrv Qqk BBCopy QqV QfA Qff Qcf Qh9 QkA QkR QvY QvZ.
Import Qjk QRO Qqv QaF Qag Qap QbM6 QbIM QbIJ QbPd QbI2 QbI3 QbI8 Qaa QJ Qao Qaf QG QbE8 QbEB QQ QN QT QbEC Qab Qau Qaj QyA Qam Qdk QY QJJ QbJN QC0 QaF6 Qav QxK Q7f QbX QZb QbNq Qda QbZ Q6a QaL Qfa Qai QdQ QbPm QbPk QuT QXB Q97 QXp QNJ QNs QcR QcUX QWM QjH QcUW QCk Qtm Qu9 Q0D Qbu Qce Qah QDT.
Import panSem.
Import Qa9f Qbn Qce QJ Qac Qaa Qaf QN QT Qbw QQ Qao QI3 Qam Qtm Qu9 Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab QMH QVz Qdd QaA7 QgI Q8L QdP QAv Qbg QcD QaA5 Qbq Qap QaG QaK QnP Qdk QbZ QhR QPY QaAA QjD Qax Qbl QaP Qbx QZ Qmp QaAB.
Import asm.
Import Qf8 Q0D QUx Qow QAN Qrq QtT Qaa QI3 QI9 QQj Qby QwF Qy9 QbI Qjp Qaj Qau.
Import SourceSemantics Parameters.
Import QaEr Qt1 QJJ Qqv QNs QNJ Qtm QWM QCk QcUX.
Import ffi.
Import lemmas.
Import QBu QbU Qwr Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qii QVz Qa9U QaG Qa9e Qa9f QbD Qd9.
Import list.
Import QiT QoJ QVi Qav Qdy QG QbI Qfc Qap QaL Qat QaE QlR.

Import QgN QgH QcP QaK QaG Qa1 Qbg QdP Qbw QaU Qbq Qao QwJ Qa9f Q8L QgI Qce QbX Qbu Qaa QI2 Qud QaCt Qw0 QBG Qdi QD2 QbC QwM Qdn Qdk QbE QcUY QcUZ Qab QqR QjH Qju Qaka Qba Qgn QT0 Qoz QvI QcUa Qeh Qgy Qbv QyA QPK QacK Qde Qcn Qai QcUb Qau QfW.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcUN QPY QaA7 Qbn Qa9f QqR Qbw Qag QQ QT QdP QnP Q8L QgI Qdk QN QJ Qac Qab QZ Qak QaG QaK Qdd Qc0 Q8M Qaf Qam QY QU Qbg QcD.
Import SourceSemantics.
Import QcUP QcUT QcUU QcUS QcUV Qa9f QbX Qoz QaA9 Qqv QJJ Qf8 QaF QQ QG Qac Qab Qaa Qaj Qau QbZ Qao Qcn Qde QcUc QcUQ QdK Qik QvT Qjs Qai Qav QcUd.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YiSc input ctxt s0 k en entry ev msg addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YiRb en ->reached QG.entry_call start YaY en ->
reached YaY en Ycs entry ->Y8 en ->YF en ev ->scratchStart<=w2n ev ->YdS ev ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->Yd7(w2n addr)(globals en) ->
forall q u f xs b ls rt,reached Ycs entry q u ->YN q f xs ->YbpA f=true ->QZb.hash_site q f=true ->
QJ.entry_call u f xs b ls rt ->YeW b(set_locals ls(dec_clock u))addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(Yn _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ en _ _(proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(YfBp en entry ev msg Me Ev Cells Message Deleg)as(te&count&Te&Count&Pos).
destruct(Raw ev msg te count Ev Low(proj1 Cells)Message Ext Te Count Pos entry Deleg)as(Recipient&Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yg1O en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(YfkT input ctxt s0 k entry D At
(YiRY input ctxt s0 k entry ev D At Active Low(proj1 Cells)
(fun v V=>YbqJ start en v YvO M(Yae _ _ _ D)Depth Arena
(Yn _ _ _ _ _ _ Deleg V)eq_refl)Seed Inputs))as Tables.
intros q u f xs b ls rt Visit Here Other Mark Enter.
destruct(decide(f=strlit "keccak256"))as[->|Diff].
- pose proof(Yn _ _ _ _ _ _ At Visit)as All.
assert(Matched:YfX2 q=true)by exact Mark.
pose proof(Y7D _ YfX1 Q97.hash_tail start u q(proj1 Q97.hash_parents)eq_refl(proj1 M)All Matched)as ->.
destruct Here as[_ EqArgs];subst xs;exact(YfX8 input ctxt s0 k u b ls rt addr D All Enter High).
- exact(Yg56 input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order
(Yg57 entry(YP _ _(proj1 M)_ _ At)Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.

Theorem YiSd input ctxt s0 k lower en ev rec msg gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YiRb en ->reached QG.entry_call start YaY en ->lower<=clock en ->
Yjf ev rec[] ->scratchStart<=w2n rec ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
root_credit en ev rec gas ->YiST en ev rec gas.
Proof.
intros D start U P Raw Root Cut Geo Low Link Ext Credit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
pose proof Geo as(Fr&Gap&_);pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
pose proof Credit as((Ev&Cur&_) &_).
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Cells:YdS ev).
{ apply YkJ;rewrite<-(proj2 Me);apply(Ycf en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]. }
pose proof(YiS9 start en lower M(Qau.Yae _ _ _ D)U P Root Cut)as Arena.
assert(Up:forall a,List.In a(YbOD ev rec) \/a=(ev+n2w 112)%w ->w2n rec<=w2n a).
{ intros a[[<-|[<-|[<-|[]]]]| ->];rewrite Yq by lia;lia. }
assert(Body:forall site s args b ls rt,reached YaY en site s ->YN site(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->
b=Ycs/\reached YaY en Ycs(set_locals ls(dec_clock s))).
{ intros site s args b ls rt At Here Enter;pose proof(YP _ _ C _ _ At)as Cs.
pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycs,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->;split;[reflexivity|].
eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
split.
- intros site args Here s b ls rt r z At Live Enter Run Flow.
destruct(Body site s args b ls rt At Here Enter)as(-> &Inside).
set(st:=set_locals ls(dec_clock s))in*.
pose proof(Yn _ _ _ _ _ _ Root Inside)as Top.
refine(YiSZ start st ev rec gas M(Qau.Yae _ _ _ D)Top Geo Low _
st r z(reached_root _ _) (YyR s st ev rec gas eq_refl Live)Run _).
+intros p u f xs q loc sh Hit Call Class Mark Entry a InA.
pose proof(Up a(or_introl InA))as Ua.
destruct(YbpA f)eqn:Un.
*exact(YiSc input ctxt s0 k en st ev msg a D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia)
(Yg54 start en rec _(proj1 M)Root Cur Ua)p u f xs q loc sh Hit Call Un Mark Entry).
*assert(More:f<>strlit "keccak256")by(intros ->;discriminate Un).
refine(YiSU input ctxt s0 k st a D Top ltac:(lia)p u f xs q loc sh Hit Call Class Un Entry).
+destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
- intros site s args b ls rt At Here Enter.
destruct(Body site s args b ls rt At Here Enter)as(-> &Inside).
pose proof(Up _(or_intror eq_refl))as Ua.
refine(YiRc input ctxt s0 k en _ ev msg(ev+n2w 112)%w D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia)
(Yg54 start en rec _(proj1 M)Root Cur Ua)_).
intros i Li Eq;apply(f_equal w2n)in Eq;cbn[List.In]in Li.
repeat(destruct Li as[<-|Li];[rewrite !Yq in Eq by lia;lia|]);exact Li.
Qed.

 
End QcUe.

Module QcUf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qak Qaf QU QgN QaT Qfa QbD Qc5 QaN Qag QcI QcS Qa7 Qdn QbE QlR QaM.
Local Opaque Yi guestAst evaluate.
Import Lia.
Import QwM.
Open Scope N_scope.
Lemma YiSe {F}(v z:state 64 F):
child_run YbMr v YbMq z ->clock z+1<=clock v.
Proof.
intros E;unfold YbMr in E;inversion E;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? &Tick)end.
change(clock v-1+1<=clock v);lia.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? &Tick)end.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),?u)|-_=>pose proof(evaluate_clock _ _ _ _ H)as Le;
change(clock u<=clock v-1)in Le;change(clock u+1<=clock v);lia end.
Qed.
Theorem YiSf {F}(start x:state 64 F):code start=Yi ->
reached QG.entry_call start Ycg x ->exists s z,clock x+1<=clock s/\
reached QG.entry_call start prepared s/\evaluate(Yrz,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w.
Proof.
intros Code X;destruct snapshot_origins as((D&P) & (D1&P1) & (D2&P2)).
destruct(Yf8 _ _ _ D P QG.entry_call start x Ycg Code eq_refl eq_refl X eq_refl)
as(p&z&At&Edge& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAD _ _ _ _ Edge)as T1.
apply YbMz in Mark;subst p;unfold YbMq in Edge;inversion Edge;subst.
destruct(Yf8 _ _ _ D1 P1 QG.entry_call start z YbMq Code eq_refl eq_refl At eq_refl)
as(p&v&R&Step& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAD _ _ _ _ Step)as T2.
apply YbN0 in Mark;subst p;pose proof(YiSe _ _ Step)as Tick.
assert(Mem:Yy z=Yy v/\exists w,Ya z(strlit "snapshot")w).
{ unfold YbMr in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One|- _=>destruct(Ye9 a H)as[w ->];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(Yf5(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YP _ _ Code _ _ R)B)end. }
destruct(Yf8 _ _ _ D2 P2 QG.entry_call start v YbMr Code eq_refl eq_refl R eq_refl)
as(p&s&Prep&Before& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAD _ _ _ _ Before)as T3.
apply YbN1 in Mark;subst p;rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
exists s,z;split;[lia|auto].
Qed.
End QcUf.

Module QcUg.
Import QcUe QcUL QcUf.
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
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab Qmp QbZ QMH QPY Qdk QaK QaG QaE.
Import Parameters.
Import Qaa Q1W QvI QacJ QaZX Q8M QwM Qde Qai Qcz Qau Qav Qcn QaEy Qkg Qfc Qap Qer QdK Qik QcUM.
Theorem YiSg input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
setter_tables_from start(lower+1) ->YYW start lower ->lower<=clock x ->reached QG.entry_call start Ycg x ->
exists ev rec,Ypx x ev rec/\w2n rec+104<=w2n ev/\YdS ev/\
YH ev/\scratchStart<=w2n rec.
Proof.
intros D start Prior Saved Setters Rows Low At;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YR _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(YiSf start x C At)as(s&z&Clock&Site&Store&Same&w&V).
destruct(YbdY start s C Site)as(opening&u&frame&done_&ret&Earlier&Open&Enter&Run&Kind& (msg&Msg&Op) &InData&OutData&Path&Prep).
destruct(YbdW start opening msg C Open Op)as(proc&Time&Process&Ptr&_).
pose proof(YcSO start proc msg lower Map(YLH start lower Map Base Prior Saved)ltac:(lia)Process Ptr)as Extent.
pose proof(YcRU start opening root_open lower Map Base Prior Saved eq_refl Open ltac:(lia))as Arenas.
assert(A:Y8 frame)by(unfold Y8,YaL in*;rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(YeE input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Parent).
pose proof(YeE input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Cur.
destruct(Yd9D frame done_ parent(n2w 0)msg ret(path_mapped _ _ _ _ Map Enter)A Extent Parent Cur Kind Msg Run)
as(ev&rec&Returned&Active&Record&Gap&Cells&Value&Floor&Away).
assert(FA:YbQH frame).
{ destruct A as(h&fp&sp& (_&Fp&Sp) &_&_&Lo&Order&Hi&_).
exists fp,sp;auto 8. }
destruct(YbQI frame done_ ret(YP _ _ C _ _ Enter)FA Run)
as(allocated&Exact&Layout).
rewrite Returned in Exact;injection Exact as<-.
destruct(YaXd frame done_ parent(n2w 0)msg ret Parent Cur Kind Msg Run)as(c&r&prev&_&Ec&Rc&_&_&Tag&_).
rewrite Active in Ec;injection Ec as<-;rewrite Record in Rc;injection Rc as<-.
assert(Pub:Ypx u ev rec)by(exact(YbPh done_ u ev rec OutData(conj Active(conj Record Tag)))).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ Map Path).
assert(Foot:forall en,reached preparation u YaY en ->Yy en=Yy u ->
YbQc en ev rec/\YbpX en ev rec).
{ intros en Edge Eq;pose proof(YbPh u en ev rec Eq Pub)as Root;split.
- apply(YboW en ev rec msg(path_mapped _ _ _ _ Mu Edge)Root Cells);[|exact Away].
unfold Yj;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value.
- assert(AtOpen:Y8 done_)by exact(YGM frame done_ _(path_mapped _ _ _ _ Map Enter)A Run Logic.I).
assert(Entry:Y8 en).
{ unfold Y8,YaL in*;rewrite(f_equal snd Eq:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact AtOpen. }
assert(Pu:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
apply(YiSa input ctxt s0 k en lower D Setters ltac:(pose proof(YiRh _ _ _ _ _ _ Prep Edge);lia) (Rows u en Pu Tu Edge Eq ltac:(rewrite Prep;cbn[snd];lia))ev rec msg);try assumption.
2:{ unfold Yj;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
eapply Yn;[eapply reached_child;[exact Path|apply seq_left_run]|exact Edge]. }
pose proof(YbPh s z ev rec Same(YbpZ u s ev rec Mu Pub Gap Cells Foot Prep))as(E&R&K).
destruct(YbH z x _ _ _ _(Ydx z _ rec 24 R) (V:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
destruct(Ybj _ _ _ _ Store)as(_&G);exists ev,rec;split;[|exact(conj Gap(conj Cells(conj Layout Floor)))];unfold Ypx;rewrite G;split;[exact E|split;[exact R|]].
unfold Yj;rewrite Keep;[exact K|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End QcUg.

Module QcUh.
Import QcUe QcUL QcUf.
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
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QbE QgN QI2 QcZ Qab Qmp QbZ QMH QPY Qdk QaK QaG QaE.
Import Parameters.
Import Qaa Q1W QvI QacJ QaZX Q8M QwM Qde Qai Qcz Qau Qav Qcn QaEy Qkg Qfc Qnc Qda Qiw QLE QTJ Qjt QjU QaqR QaqS QY Qap Qd9 Qjy Qer QdK Qik QcC4.
Theorem YiSh input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
setter_tables_from start(lower+1) ->YYW start lower ->
lower<=clock x ->reached QG.entry_call start Ycg x ->
exists ev rec,
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\YgM x ev(rec+n2w 103)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YR _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(YiSf start x C At)as(s&z&Clock&Site&Store&Same&w&Snapshot).
destruct(YbdY start s C Site)
as(opening&u&frame&done_&ret&Earlier&Open&Enter&Run&Kind& (msg&Msg&Op) &InData&OutData&Path&Prep).
destruct(YbdW start opening msg C Open Op)as(proc&Time&Process&Ptr&_).
pose proof(YcSO start proc msg lower Map
(YLH start lower Map Base Prior Saved)ltac:(lia)Process Ptr)as Extent.
pose proof(YcRU start opening root_open lower Map Base Prior Saved eq_refl Open ltac:(lia))as Arenas.
assert(A:Y8 frame)by(unfold Y8,YaL in*;
rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(YeE input ctxt s0 k QG.entry_call
(Yh guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Parent).
pose proof(YeE input ctxt s0 k QG.entry_call
(Yh guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Cur.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(Yd9D frame done_ parent(n2w 0)msg ret Mf A Extent Parent Cur Kind Msg Run)
as(ev&rec&Returned&Active&Current&Gap&Cells&Value&Floor&Away).
assert(FA:YbQH frame).
{ destruct A as(h&fp&sp& (_&Fp&Sp) &_&_&Lo&Order&Hi&_).
exists fp,sp;auto 8. }
destruct(YbQI frame done_ ret(proj1 Mf)FA Run)as(allocated&Exact&Layout).
rewrite Returned in Exact;injection Exact as<-.
destruct(YcNF frame done_ parent(n2w 0)msg ret Mf Parent Cur Kind Msg Run)
as(other&linked&Other&_&Linked&_&_&Logs&AddressOrder).
rewrite Returned in Other;injection Other as<-;rewrite Current in Linked;injection Linked as<-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply YvQ;lia).
assert(Above:scratchStart<=w2n a)by lia.
pose proof(YGM frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(Ybpd frame done_ ret(proj1 Mf)Run)as(_&cursor&Key&Order).
rewrite Current in Key;injection Key as<-.
assert(OpenedOrder:Yd7(w2n a)(globals done_)).
{ destruct Order as(fp&sp&Fp&Sp&Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(StartLogs:YgM done_ ev a).
{ apply(Ye06 done_ ev a Logs);intros l data L Data;
pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:YgM u ev a).
{ apply(Ytv done_ u ev a Layout StartLogs);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
assert(PrepLogs:YgM s ev a).
{ refine(Ye0A u s ev a(proj1 Mu)Layout FromOpen _ Prep).
intros en result value Depth In Call.
assert(Dp:reached QG.entry_call start YaY en).
{ eapply Yn;[eapply reached_child;[exact Path|apply seq_left_run]|exact Depth]. }
assert(Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd In:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact Active. }
assert(Message:Yj en ev 112=panSem.Word msg).
{ unfold Yj;rewrite(f_equal fst In:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
assert(EnLogs:YgM en ev a).
{ apply(Ytv u en ev a Layout FromOpen);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
assert(EnArena:Y8 en)by(unfold Y8,YaL in*;rewrite G;exact DoneArena).
assert(EnOrder:Yd7(w2n a)(globals en))by(rewrite G;exact OpenedOrder).
intros cell Later Region.
pose proof(path_mapped _ _ _ _ Map Dp)as Men.
assert(Pu:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
refine(Ye0D en result ev msg value cell Men Ev Message Cells Extent _ _
(YiSb input ctxt s0 k en lower D Setters ltac:(pose proof(YiRh _ _ _ _ _ _ Prep Depth);lia) (Rows u en Pu Tu Depth In ltac:(rewrite Prep;cbn[snd];lia))ev msg a Dp Ev Message Extent Layout Cells Above EnLogs EnArena EnOrder cell Later Region)Call).
- lia.
- destruct Region as[Below| ->];[lia|rewrite YvQ by lia;lia].
}
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qjy.Ye0E u s(strlit "cur_cont")(proj1 Mu)
(proj2 active_writer_table)(proj2 ProofBatch0066.Qjy.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qjy.Ye0E u s(strlit "ev")(proj1 Mu)
(proj1 active_writer_table)(proj1 ProofBatch0066.Qjy.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Active. }
destruct(YbH z x(Yfn(strlit "cur_cont")24)(Var Local(strlit "snapshot"))
(rec+n2w 24)%w w(Ydx z _ rec 24 Curz)Snapshot Store)as(_&_&Keep).
destruct(Ybj _ _ _ _ Store)as(_&Globals).
exists ev,rec;rewrite Globals;split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|]]]]].
assert(After:YgM x ev a).
{ apply(Ytv s x ev a Layout PrepLogs);intros addr Later.
rewrite Keep.
- exact(f_equal(fun m=>m addr)(f_equal fst Same)).
- intro Eq;apply(f_equal w2n)in Eq;rewrite YvQ in Eq by lia;lia. }
exact After.
Qed.

Theorem YiSi input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
setter_tables_from start(lower+1) ->YYW start lower ->
lower<=clock x ->reached QG.entry_call start Ycg x ->
exists ev rec,
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
YgM x ev(rec+n2w 16)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
destruct(YiSh input ctxt s0 k x lower D Prior Saved Setters Rows Low At)
as(ev&rec&E&C&Fr&Floor&Gap&l&data&Older&Rest).
exists ev,rec;split;[exact E|split;[exact C|exists l,data;split;[|exact Rest]]].
destruct Fr as(_&Room&_);change scratchEnd with 2965299200 in Room.
rewrite YvQ in Older by(change(dimword 64)with 18446744073709551616;lia).
rewrite YvQ by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcUh.

Module QcUi.
Import Qbf.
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
Import QaEr Qt1 QJJ Qqv Qjq QaF QQ7 QdR QaBO.

Import QgB QyC Q8M Qabs Qjs QE7.

Import Qtm Q6a Qbk QcH QaV Qay Qacm.
Import Lia.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YiSj {F}(en t:state 64 F)rv:
evaluate(Yd3b,en)=(Some(panSem.Return rv),t) ->
clock t+1<=clock en.
Proof.
change(evaluate(Seq Skip(Seq Yd80 Yd81),en)=(Some(panSem.Return rv),t) ->clock t+1<=clock en).
rewrite Y6c;intro Run.
pose proof(YdBV _ _ _ _ _ _ Run)as NZ.
destruct(Ydq _ _ _ _ _(fun s z w E=>no_return_sound(Yd80,s)eq_refl _ _ E w eq_refl)Run)as(mid&Call&Rest).
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&p&ls&rt&v&u&_&_&Body&_& ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock u<=clock en-1)in T.
pose proof(evaluate_clock _ _ _ _ Rest)as L;change(clock t<=clock u)in L;lia.
Qed.

Lemma YiSk:no_return depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiSl {F}(en fin entry:state 64 F)rv:
code en=Yi ->evaluate(YaY,en)=(Some(panSem.Return rv),fin) ->
reached YaY en Ycs entry ->
clock fin+1<=clock(snd(evaluate(Ycs,entry))).
Proof.
intros C Run At.
destruct delegation_body_cut as(Closed&Init&End).
destruct(Yfm _ _ _ Closed _ _ _ _ C Init End At)as(site&x&Call&R&Sub).
rewrite depth_message_origin in R,Run;rewrite Y6c in Run.
destruct(Ya2 _ _ _ _ R)as[(<- &_)|(a&u&Edge&Tail)];[discriminate Call|];inversion Edge;subst.
- rewrite(YaT _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail)in Call;discriminate.
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&v&E&Path)];[discriminate Call|].
unfold YboU in E,Run;inversion E;subst.
destruct(Yd7x false _ _ _ _ _ _ _ Run)as(val1&z1&Read1&Body1& ->).
match goal with H:eval en _=Some _|- _=>rewrite H in Read1;injection Read1 as<- end.
rewrite depth_environment_shape in Path,Body1.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&v&Step&More)];[discriminate Call|];inversion Step;subst.
destruct(Yd7x false _ _ _ _ _ _ _ Body1)as(val2&z2&Read2&Body2& ->).
match goal with H:eval(set_var _ _ _)_=Some _|- _=>rewrite H in Read2;injection Read2 as<- end.
destruct(Ya2 _ _ _ _ More)as[(<- &_)|(q&v&Step' &Rest)];[discriminate Call|];inversion Step';subst.
+destruct(Ydq _ _ _ _ _(fun s z w E=>no_return_sound(depth_authorizations,s)YiSk _ _ E w eq_refl)Body2)as(after&Auth&Suffix).
pose proof(YiSj _ _ _ Suffix)as Tick.
pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Rest Sub))as B.
rewrite Auth in B;exact(N.le_trans _ _ _ Tick B).
+assert(Code:code v=Yi)by(match goal with H:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ H)C)end).
pose proof(YaT _ _ nested_delegation_excluded _ _ _ _ Code dispatch_suffix_excludes Rest)as No;rewrite No in Call;discriminate Call.
Qed.
End QcUi.

Module QcUj.
Import QcU9 QcUG QcUJ.
Import Lia.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QbNq QRO Qqv Qah Qce QaF Qag Qap QbZ QbM6 QbIM QbIJ QbPd QbI2 QbI3 Qtm QbI8 Qaa QJ Qao Qaf QG QWM QcR QbE8 QbEB QQ QN QT QbEC Qab Qau Qaj QyA Qam Qdk QY QJJ QbJN QC0.
Open Scope N_scope.
Local Opaque evaluate.

Import QaF6 Qav QxK Q7f QbX QZb QXp QbNq Qda QbZ QWM QNs QNJ Q6a QaL Qfa Qai QdQ QbPm QbPk QuT Qer QcUK QcUi QcU7 QaV QcU6.
Open Scope N_scope.
Definition YiSm {F}(start:state 64 F)lower:=forall prep en,
reached QG.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep YaY en ->Yy en=Yy prep ->
(exists rv fin,evaluate(YaY,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
YiRb en.

Theorem YiSn input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yg5R start(lower+1) ->Y9a start(lower+1) ->
YiQn start(lower+1) ->YiSm start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same(rv&fin&Result&Cut)ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
split.
2:{ pose proof(Yn _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(YiSl en fin entry rv
(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ At Step))Result Visit)as Bound.
assert(ClockEnd:lower+1<=clock fin+1)by lia.
destruct(YiQp entry(YiRC entry(lower+1) (N.le_trans _ _ _ ClockEnd Bound)
(Writers prep en entry At Step Same Visit)))as(Cat&Gate&J&Dt&W).
exact(YiRa input ctxt s0 k entry D(Yn _ _ _ _ _ _ At ToEntry)Cat Gate J Dt W). }
exact(Yg5K input ctxt s0 k prep en lower ev msg te count D U P
(Yg5T start(lower+1)M(Yae _ _ _ D)U P Catalog Create)
At Time Same Active Msg Te Cnt Pos).
Qed.
End QcUj.

Module Qln.
Import QcU9 QcUG QaM.
Import Lia.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QbNq QRO Qqv Qah Qce QaF Qag Qap QbZ QbM6 QbIM QbIJ QbPd QbI2 QbI3 Qtm QbI8 Qaa QJ Qao Qaf QG QWM QcR QbE8 QbEB QQ QN QT QbEC Qab Qau Qaj QyA Qam Qdk QY QJJ QbJN QC0.
Open Scope N_scope.
Local Opaque evaluate.

Import QaF6 Qav QxK Q7f QbX QZb QXp QbNq Qda QbZ QWM QNs QNJ Q6a QaL Qfa Qai QdQ QbPm QbPk QuT Qer QcUK QcUi QcU7 QaV QcU6.
Open Scope N_scope.
Import QcUj QcUL.
 
Definition Yii {F}(start:state 64 F)lower:=
YYW start lower/\YiSm start lower.

Lemma Yn1 {F}(start:state 64 F)low high:
low<=high ->Yii start low ->Yii start high.
Proof.
intros Le(Exit&Ret);split.
- intros prep en At Time Step Same E;exact(Exit prep en At ltac:(lia)Step Same ltac:(lia)).
- intros prep en At Time Step Same(rv&fin&Done&Last).
exact(Ret prep en At ltac:(lia)Step Same(ex_intro _ rv(ex_intro _ fin(conj Done(N.le_trans _ _ _ Le Last))))).
Qed.
Theorem YiSo input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yg5R start(lower+1) ->Y9a start(lower+1) ->
YiQn start(lower+1) ->Yii start lower.
Proof.
intros D start U P Cat Create Sites.
exact(conj(YiRd input ctxt s0 k lower D U P Cat Create Sites)
(YiSn input ctxt s0 k lower D U P Cat Create Sites)).
Qed.

 
Theorem YiSp input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Yg5R start(lower+1) ->Y9a start(lower+1) ->
(lower<=clock start ->YiQn start(lower+1)) ->Yii start lower.
Proof.
intros D start U P Cat Create Sites.
destruct(N.le_gt_cases lower(clock start))as[InRange|Past].
- exact(YiSo input ctxt s0 k lower D U P Cat Create(Sites InRange)).
- split;intros prep en At Time;pose proof(YaE _ _ _ _ At);lia.
Qed.
End Qln.

Module QcUk.
Import QcUJ Qer.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPY QaU Q8M Qqv QgI Qbg Qag QcD Qdk QnP QdP Qbw QQv Qbq QbZ Qap Qd9 QaG QaK Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque Yi guestAst.

Import QaqS QaF Qacl QdL QaA7 Qbn Qaj Qaa QaM Qai Qav QbT.

Import QaL Qf8 Q0x QNg Qk1 QmD QbAI QXp Qak2 Qe3 QdK Qik QZL QiW Qqv QJJ Qtm QaEr QaF3 QbZ QPK QJ Qao QnP QZ Qau Qack Qbq Qag.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZb Qe3 QXp Q0x QWM QcR QdK Qik Qap QAu QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai QaL Qdk QbX Qag Qaf Qqv QNs QNJ Qah Qce QVo QCi.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe3 QXp Q0x QWM QdK Qik Qap QAu QG QQ QT QN QJ Qau Qaj QU QY Qaa Qac QdG QnP Qf8 QJJ QCk Qu9 Qtm Qt1 QXB Q97 QI9 QAN QI3 Qao QQj Qmp QmD QU3 Qxv QCZ Qai QaL Qdk QbX Qag Qaf Qqv QNs QNJ Qah Qce QVo QCi Qab QZ QcR QbPd QZb.
Open Scope N_scope.
Import QnX QbPd QaAB QbK QPK QaF QA4 QCW Qe3 QaF6 Qav Qaz Qap QRO QiW QbF QbZ Qjy QdQ.
Example opening_arena_check:arena_check(Yqa YbQm(strlit "frame_new"))Yfs=true.
Proof. vm_compute;reflexivity. Qed.


Import QnX QoF QcUj.
Definition YiSq {F}(field:word 64->word 64->Prop)(start:state 64 F)lower:=forall prep en ev rec msg,
reached QG.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
reached preparation prep YaY en ->Yy en=Yy prep ->
(exists rv fin,evaluate(YaY,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
(forall a,a=(ev+n2w 112)%w \/field ev a ->YfBq en msg a).

Definition YiSr {F}:=@YiSq F Yevc.
Definition YiSs {F}:=@YiSq F YfBf.

Theorem YiSt input ctxt s0 k lower(field:word 64->word 64->Prop):
(forall ev a,field ev a ->YfBg ev a) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YiSq field start lower ->
forall s en fin ev rec v,
reached QG.entry_call start preparation s ->YF s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->
reached preparation s YaY en ->Yy en=Yy s ->
evaluate(YaY,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
forall a,field ev a ->memory fin a=memory en a.
Proof.
intros Class D start U P Setters Sites prep en fin ev rec v Site Ev Cur Fr Gap Inside Same Run Cut a Field.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
assert(Time:lower<=clock prep)by(pose proof(YaE _ _ _ _ Inside);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yd9C input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YF en ev)by(unfold YF in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yj en ev 112=panSem.Word msg)by(unfold Yj in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:YdS ev)by(apply YkJ;rewrite<-(proj2 Me);apply(Ycf en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Cut)))V Ext)as Auth.
assert(Init:Qack.word_locals start).
{ change(Qack.word_locals s0);eapply YfBk;[exact D|apply YdAn]. }
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(High:w2n ev<=w2n a).
{ destruct(YfBh _ _(Class ev a Field))as(i&Fits& ->);rewrite Yq by(cbn in Fits;intuition lia);lia. }
assert(Away:forall i,List.In i[48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ destruct(YfBh _ _(Class ev a Field))as(i&Fits& ->);intros j J Eq;apply(f_equal w2n)in Eq.
rewrite !Yq in Eq by(cbn in Fits,J;intuition lia);cbn in Fits,J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached YaY en p s ->YN p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/cell=a ->
YeW b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(YfBr input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite Yq by lia|];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
apply(YfBj en fin ev msg v a Me A V Cells Fr Ext(Class ev a Field));[| |exact Run].
- intros p x At;exact(proj1(YdAu QG.entry_call start p x(proj1 M)eq_refl Init(Yn _ _ _ _ _ _ Hit At))).
- intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold YC6 in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
+exact(YgR body(set_locals ls(dec_clock x))a(YP _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qbu.checked_callee _ _ _ _ _ _(YP _ _ C _ _ At)Enter)r z Body).
+pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ C _ _ At)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in*.
assert(R:reached YaY en YaI entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:Yj x ev 112=panSem.Word msg).
{ apply(Yboc en x ev msg site args C V);try assumption.
apply(Yboe en ev msg Me A Cells V Ext(proj1 Fr)).
intros;eapply Delegate;try eassumption;now left. }
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
pose proof(YdfW start prep en entry lower ev rec a M(Yae _ _ _ D)U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(Yn _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(pose proof(YiRf _ _ _ _ _ _ _ _ Run R Body);lia).
exact(YfBm input ctxt s0 k entry ev msg a r z D Global(eq_trans G A)Cells Msg Ext Floor Away
(YbqL entry a _(path_mapped _ _ _ _ Me R)Ord)
(Yd7H input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r(lower+1)a Setters Global Body Good End))Body Good).
Qed.

Theorem YiSu input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YiSr start lower ->YfBe start lower.
Proof. exact(YiSt input ctxt s0 k lower Yevc(fun ev a H=>or_introl H)). Qed.
Definition YiSv {F}(start:state 64 F)lower:=forall prep en ev rec msg,
reached QG.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
reached preparation prep YaY en ->Yy en=Yy prep ->
(exists rv fin,evaluate(YaY,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
forall a,a=(ev+n2w 112)%w \/YfBg ev a ->Yg46 en msg a.

Theorem YiSw input ctxt s0 k lower field:
(forall ev a,field ev a ->YfBg ev a) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YiSv start lower ->YiSq field start lower.
Proof.
intros Class D start Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Choice.
assert(Field:addr=(ev+n2w 112)%w \/YfBg ev addr)by(destruct Choice;[now left|right;now apply Class]).
pose proof(Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field)as Raw.
intros te count T Cnt Pos entry InDeleg site s f args b ls rt Site Call Sel Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root Depth)as Hit.
pose proof(Yn _ _ _ _ _ _ Hit InDeleg)as At.
destruct Layout as((Lo&Hi&Al) &Ev&_).
assert(Off:exists i,List.In i[112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|].
destruct(YfBh _ _ F)as(i&I&E);exists i;split;[now right|exact E]. }
destruct Off as(i&Off&Eq).
change(w2n ev+280<=2965299200)in Hi.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(High:scratchStart<=w2n addr)by(rewrite Eq,Yq by(cbn in Off;intuition lia);lia).
apply(YfXK Ycs entry b(set_locals ls(dec_clock s))addr
(YbK _ _ _ _ _ _ _ _ _ Site Call Enter)).
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ en _ _(YP _ _(proj1 M)_ _ Hit)depth_keeps_active InDeleg))as G.
assert(Active:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals en=globals prep)).
refine(YfXJ input ctxt s0 k entry ev addr D At(eq_trans G Active)High _ _).
- intros j J Bad;rewrite Eq in Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(cbn in Off,J;intuition lia).
cbn in Off,J;intuition lia.
- intros q u g xs body loc sh Visit Here SelG Diff E;destruct(YbpB g SelG)as[->|[->|Other]].
+exact(Ybp7 start u q xs body loc sh addr M(Yae _ _ _ D)(Yn _ _ _ _ _ _ At Visit)Here E High).
+exact(Ybp9 input ctxt s0 k entry q u xs body loc sh addr D At Visit Here E High).
+exact(Raw te count T Cnt Pos entry InDeleg q u g xs body loc sh Visit Here Other Diff E).
Qed.
Theorem YiSx input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
YiSm start lower ->YiSv start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field
te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Diff Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:YF en ev)by(unfold YF;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_&Hi&_);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:YdS ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite<-(proj2 Me);
exact(Yg1P en ev Me Record i ltac:(lia)Align)]. }
assert(Off:exists i,List.In i[112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|];destruct(YfBh _ _ F)as(i&I&E);exists i;split;[now right|exact E]. }
destruct Off as(i&Off& ->).
apply(YfXK Ycs entry b _ _(YbK _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(YiRc input ctxt s0 k en entry ev msg _ D(Raw prep en Root Time Depth Same Exit)At Deleg
(preparation_depth_arenas start prep en lower M(Yae _ _ _ D)U P Root Time Same)
Active(proj1 Record)Cells Msg Ext _ _ _).
- rewrite Yq by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(Yg54 start en rec _(proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite Yq by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End QcUk.

Module QcUl.
Import QcUj QcUJ QcUk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbZ Qtm QbPd Qau QcR QZ QaF Qaj QQ Qab Qai QRO QoF Qer Qaa QN QZb QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiSy input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
YiSm start lower ->YiSq(fun ev a=>a=(ev+n2w 136)%w)start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field
te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:YF en ev)by(unfold YF;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_&Hi&_);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:YdS ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite<-(proj2 Me);
exact(Yg1P en ev Me Record i ltac:(lia)Align)]. }
assert(Off:exists i,List.In i[112;136] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|Eq];[exists 112|exists 136];split;cbn;auto. }
destruct Off as(i&Off& ->).
apply(YfXK Ycs entry b _ _(YbK _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(YiRc input ctxt s0 k en entry ev msg _ D(Raw prep en Root Time Depth Same Exit)At Deleg
(preparation_depth_arenas start prep en lower M(Yae _ _ _ D)U P Root Time Same)
Active(proj1 Record)Cells Msg Ext _ _ _).
- rewrite Yq by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(Yg54 start en rec _(proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite Yq by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End QcUl.

Module QcUm.
Import QcUj QcUJ QcUk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPY QaU Q8M Qqv QgI Qbg Qag QcD Qdk QnP QdP Qbw QQv Qbq QbZ Qap Qd9 QaG QaK Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbu QG QN QT QbX Qdd Qc0 Qam.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque Yi guestAst.

Import QaqS QaF Qacl QdL QaA7 Qbn Qaj Qaa QaM Qai Qav QbT.

Import QaL Qf8 Q0x QNg Qk1 QmD QbAI QXp Qak2 Qe3 QdK Qik QZL QiW Qqv QJJ Qtm QaEr QaF3 QbZ QPK QJ Qao QnP QZ Qau Qack Qbq Qag.


 
Theorem YiSz input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YiSq(fun ev a=>a=(ev+n2w 136)%w)start lower ->
forall prep en ev rec,
reached QG.entry_call start preparation prep ->lower<=clock prep ->YF prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->
reached preparation prep YaY en ->Yy en=Yy prep ->
(exists rv fin,evaluate(YaY,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
Ye0B en(ev+n2w 136)%w.
Proof.
intros D start U P Setters Sites prep en ev rec Site Time Ev Cur Fr Gap Inside Same Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(Yd9C input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YF en ev)by(unfold YF in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yj en ev 112=panSem.Word msg)by(unfold Yj in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:YdS ev)by(apply YkJ;rewrite<-(proj2 Me);apply(Ycf en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same Exit V Ext)as Auth.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
set(a:=(ev+n2w 136)%w).
assert(Ha:w2n a=w2n ev+136)by(unfold a;rewrite Yq by lia;reflexivity).
assert(Away:forall i,List.In i[48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;rewrite Ha,Yq in Eq by(cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached YaY en p s ->YN p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/cell=a ->
YeW b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(YfBr input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite Yq by lia|rewrite Ha];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold YC6 in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
- exact(YgR body(set_locals ls(dec_clock x))a(YP _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qbu.checked_callee _ _ _ _ _ _(YP _ _ C _ _ At)Enter)r z Body).
- pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaI,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ C _ _ At)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in*.
assert(R:reached YaY en YaI entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:Yj x ev 112=panSem.Word msg).
{ apply(Yboc en x ev msg site args C V);try assumption.
apply(Yboe en ev msg Me A Cells V Ext(proj1 Fr)).
intros;eapply Delegate;try eassumption;now left. }
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
pose proof(YdfW start prep en entry lower ev rec a M(Yae _ _ _ D)U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(Yn _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(destruct Exit as(rv&fin&Run&Cut);pose proof(YiRf _ _ _ _ _ _ _ _ Run R Body);lia).
exact(YfBm input ctxt s0 k entry ev msg a r z D Global(eq_trans G A)Cells Msg Ext Floor Away
(YbqL entry a _(path_mapped _ _ _ _ Me R)Ord)
(Yd7H input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r(lower+1)a Setters Global Body Good End))Body Good).
Qed.
End QcUm.

Module QcUn.
Import QcUj QcUJ QcUk QcUm QcUe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRN QY QT QbZ Qda QaqS Qd9 Qau Qax Qce Qjt QZ QbF Qap QjU QfN QaF Qaj Qcs QbN QacJ QU8 QbI QQ QbT QaL Q1W QwM Qdk QbDT QLE Qnc Qk1 Qft QsJ Qab Qai QvI QaE QfO Qbn QPK QbBO Qer QcC4 Q48 QdK Qik QJ Qag Qqe Qkg Qb7 QmD Qfa Qfc QbEw Qaa QN QG Qat Qjy Qav.
Open Scope N_scope.
Local Opaque evaluate.

Local Opaque Yi guestAst.

Local Example prepare_heap_checks:YjS[]YaY=true/\YhI YaY=true/\
excludes_site YlQ Yl2 YaY=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Theorem YiT0 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YiSq(fun ev a=>a=(ev+n2w 136)%w)start lower ->
YiSm start lower ->
forall prep en fin ev rec cut v,
reached QG.entry_call start preparation prep ->lower<=clock prep ->YF prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->
reached preparation prep YaY en ->Yy en=Yy prep ->
scratchStart<=w2n cut ->w2n cut<w2n ev ->YgM en ev cut ->Y8 en ->Yd7(w2n cut)(globals en) ->
Yct en ev rec ->
(forall a,Yec en ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a/\w2n a<w2n ev)) ->
evaluate(YaY,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Yct fin ev rec/\(forall a,Yec fin ev a ->Yec en ev a) /\
memory fin(ev+n2w 88)%w=memory en(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep en fin ev rec cut v Site Time Ev Cur Fr Gap Inside Same Low Below Fresh Arena Order Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(Yd9C input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YF en ev)by(unfold YF in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yj en ev 112=panSem.Word msg)by(unfold Yj in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:YdS ev)by(apply YkJ;rewrite<-(proj2 Me);apply(Ycf en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(YiSz input ctxt s0 k lower D U P Setters Auth136 prep en ev rec Site Time Ev Cur Fr Gap Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))as Out136.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(YQ _ _ _ _ Run Me)as Mf.
assert(Keep:forall a,Yec en ev a ->memory fin a=memory en a).
{ intros a O.
assert(Cell:scratchStart<=w2n a/\w2n a<w2n ev+192/\Ye0B en a).
{ destruct(Where a O)as[->|[->|(Hi&Lo)]].
- rewrite Yq by lia;split;[lia|split;[lia|]].
apply(YiSb input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order);[rewrite Yq by lia;lia|right;reflexivity].
- rewrite Yq by lia;split;[lia|split;[lia|exact Out136]].
- split;[lia|split;[lia|]].
exact(YiSb input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order a Hi(or_introl Lo)). }
destruct Cell as(Sc&Bl&Calls).
exact(Ye0D en fin ev msg v a Me A V Cells Ext Sc Bl Calls Run). }
assert(O88:Yec en ev(ev+n2w 88)%w)
by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&P136&_);left;exists tab;split;[exact P136|left;reflexivity]).
split;[|split;[intros a O;exact(Y5G en fin ev rec a Pk Keep O)|exact(Keep _ O88)]].
apply(Ynl en fin ev rec Pk(YzT en fin Me Mf));[|exact Keep].
intros low L;destruct prepare_heap_checks as(Marks&Pure&No).
exact(YU5 YaY en fin low _ C Marks Pure No L Run I).
Qed.

 
Theorem YiT1 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YiSq(fun ev a=>a=(ev+n2w 136)%w)start lower ->
YiSm start lower ->
forall prep s ev rec cut,
reached QG.entry_call start preparation prep ->lower<=clock prep ->YF prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->
scratchStart<=w2n cut ->w2n cut<w2n ev ->
(forall en,reached preparation prep YaY en ->Yy en=Yy prep ->
YgM en ev cut/\Y8 en/\Yd7(w2n cut)(globals en)) ->
Yct prep ev rec ->
(forall a,Yec prep ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a/\w2n a<w2n ev)) ->
evaluate(preparation,prep)=(None,s) ->lower<=clock s ->Yct s ev rec/\(forall a,Yec s ev a ->Yec prep ev a) /\
memory s(ev+n2w 88)%w=memory prep(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep s ev rec cut Site Time Ev Cur Fr Gap Low Below Hyp Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
pose proof(YQ _ _ _ _ Run Mp)as Ms.
destruct(QaE.YaN YI preparation prep)as(cost&Work).
destruct(YBd prep s cost(proj1 Mp)Run Work)
as[(Same&_)|(en&z&value&i&Ce&In&Call&W&Out&Cost&Dom&Visit)].
- destruct(YfIX prep s ev rec Same Mp Ms Pk)as(A&B);split;[exact A|split;[exact B|exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Same))]].
- assert(Men:mapped en)by(split;[exact Ce|rewrite Dom;exact(proj2 Mp)]).
destruct(YfIX prep en ev rec In Mp Men Pk)as(Pen&Oen).
destruct(Hyp en Visit In)as(Fresh&Arena&Order).
destruct(YiT0 input ctxt s0 k lower D U P Setters Auth136 Rows prep en z ev rec cut value
Site Time Ev Cur Fr Gap Visit In Low Below Fresh Arena Order Pen(fun a A=>Where a(Oen a A))Call ltac:(pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Call);lia))as(Pz&Oz&Kz).
pose proof(YQ _ _ _ _ Call Men)as Mz.
destruct(YfIX z s ev rec Out Mz Ms Pz)as(Ps&Os).
split;[exact Ps|split;[intros a A;exact(Oen a(Oz a(Os a A)))|]].
rewrite(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Out:memory s=memory z)),Kz;exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst In:memory en=memory prep)).
Qed.

 
Theorem YiT2 input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YiSq(fun ev a=>a=(ev+n2w 136)%w)start lower ->
YiSm start lower ->YfBe start lower ->
lower+1<=clock x ->reached QG.entry_call start Ycg x ->
exists ev rec l,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\Yct x ev rec/\
(forall a,Yec x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n rec+104<=w2n a/\w2n a<w2n ev)) /\
YCn x ev rec l/\Yj x ev 88=panSem.Word l.
Proof.
intros D start U P Setters Auth136 Rows OpF Low At.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YR _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yae _ _ _ D).
destruct(YbdX start x C At)as(s&z&Clock&Site&Store&Same&w&Snapshot).
destruct(YbdY start s C Site)
as(opening&u&frame&done_&ret&Earlier&Open&Enter&Run&Kind& (msg&Msg&Op) &InData&OutData&Path&Prep).
destruct(YbdW start opening msg C Open Op)as(proc&Time&Process&Ptr&_).
pose proof(YcSO start proc msg(lower+1)Map
(YLH start(lower+1)Map Base U P)ltac:(lia)Process Ptr)as Extent.
pose proof(YcRU start opening root_open(lower+1)Map Base U P eq_refl Open ltac:(lia))as Arenas.
assert(A:Y8 frame)by(unfold Y8,YaL in*;
rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(YeE input ctxt s0 k QG.entry_call
(Yh guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Parent).
pose proof(YeE input ctxt s0 k QG.entry_call
(Yh guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Prev.
pose proof(YeE input ctxt s0 k QG.entry_call
(Yh guestFn_frame_open)frame(strlit "evm_empty")D Enter ltac:(cbn;auto))as EmptyFrame.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(Yd9D frame done_ parent(n2w 0)msg ret Mf A Extent Parent Prev Kind Msg Run)
as(ev&rec&Returned&Active&Current&Gap&Cells&Value&Floor&Away).
assert(FA:YbQH frame).
{ destruct A as(h&fp&sp& (_&Fp&Sp) &_&_&Lo&Order&Hi&_).
exists fp,sp;auto 8. }
destruct(YbQI frame done_ ret(proj1 Mf)FA Run)as(allocated&Exact&Layout).
rewrite Returned in Exact;injection Exact as<-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply YvQ;lia).
assert(Above:scratchStart<=w2n a)by lia.
assert(Below:w2n a<w2n ev)by lia.
pose proof(YGM frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(Ybpd frame done_ ret(proj1 Mf)Run)as(_&cursor&Key&Order).
rewrite Current in Key;injection Key as<-.
assert(OpenedOrder:Yd7(w2n a)(globals done_)).
{ destruct Order as(fp&sp&Fp&Sp&Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(YcNF frame done_ parent(n2w 0)msg ret Mf Parent Prev Kind Msg Run)
as(other&linked&Other&_&Linked&_&_&Logs&AddressOrder).
rewrite Returned in Other;injection Other as<-;rewrite Current in Linked;injection Linked as<-.
assert(StartLogs:YgM done_ ev a).
{ apply(Ye06 done_ ev a Logs);intros l data L Data;
pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:YgM u ev a).
{ apply(Ytv done_ u ev a Layout StartLogs);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
pose proof(YQ _ _ _ _ Run Mf)as Md.
assert(EmptyDone:Ybh done_).
{ pose proof(YeE input ctxt s0 k QG.entry_call _ u(strlit "evm_empty")D Path ltac:(cbn;auto))as(e&Ee).
exists e;rewrite<-(f_equal snd OutData:globals u=globals done_);exact Ee. }
destruct(YfAN input ctxt s0 k frame done_(n2w 0)msg ret D Enter Kind Msg Run DoneArena EmptyDone)
as(child&rec' &Ret' &Cur' &_&Full).
rewrite Returned in Ret';injection Ret' as<-;rewrite Current in Cur';injection Cur' as<-.
pose proof(Full ltac:(destruct Layout as(_&Roof&_);lia))as Pd.
destruct(YfT8 input ctxt s0 k frame done_(n2w 0)msg ret D Enter Kind Msg Run DoneArena EmptyDone)
as(child&rec' &Ret' &Cur' &Where).
rewrite Returned in Ret';injection Ret' as<-;rewrite Current in Cur';injection Cur' as<-.
destruct(YfAj frame done_ parent(n2w 0)msg ret Mf EmptyFrame Parent Prev Kind Msg Run)
as(child&rec' &l&Ret' &Cur' &L88&Pl).
rewrite Returned in Ret';injection Ret' as<-;rewrite Current in Cur';injection Cur' as<-.
destruct(YfIX done_ u ev rec OutData Md Mu Pd)as(Pu&Ou).
assert(Gu:globals u=globals done_)by exact(f_equal snd OutData).
assert(SiteU:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(ActU:YF u ev)by(unfold YF;rewrite Gu;exact Active).
assert(CurU:FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gu;exact Current).
assert(Hyp:forall en,reached preparation u YaY en ->Yy en=Yy u ->
YgM en ev a/\Y8 en/\Yd7(w2n a)(globals en)).
{ intros en Depth In.
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
split;[|split;[unfold Y8,YaL in*;rewrite G;exact DoneArena|rewrite G;exact OpenedOrder]].
apply(Ytv u en ev a Layout FromOpen);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(WhereU:forall c,Yec u ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n a<w2n c/\w2n c<w2n ev)).
{ intros c O;destruct(Where c(Ou c O))as[E|[E|(Lo&Hi)]];[left;exact E|right;left;exact E|right;right;lia]. }
destruct(YiT1 input ctxt s0 k lower D U P Setters Auth136 Rows u s ev rec a SiteU ltac:(lia)ActU CurU Layout Gap
Above Below Hyp Pu WhereU Prep ltac:(lia))as(Ps&Os&K88s).
assert(Ops:forall j,(j=8 \/j=232) ->memory s(ev+n2w j)%w=memory u(ev+n2w j)%w).
{ intros j J.
assert(Af:Yevc ev(ev+n2w j)%w)by(exists j;split;[destruct J as[-> | ->];cbn;tauto|reflexivity]).
destruct(YaN YI preparation u)as(jj&W).
destruct(YBd u s jj(proj1 Mu)Prep W)
as[(Eq&_)|(en&fin&v&cost&C' &SameE&Body&Grade&End&_&_&Inside)].
- now rewrite(f_equal fst Eq:memory s=memory u).
- assert(Cut:lower<=clock fin)by(pose proof(Ya6 _ _ _ _ _ _ _ _ Inside Prep Body);lia).
rewrite(f_equal fst End:memory s=memory fin),(OpF u en fin ev rec v SiteU ActU CurU Layout Gap Inside SameE Body Cut _ Af).
now rewrite(f_equal fst SameE:memory en=memory u). }
pose proof(path_mapped _ _ _ _ Map At)as Mx.
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
assert(Mz:mapped z).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dz&_&_&_&_&_&Cz&_).
split;[rewrite<-Cz;exact(proj1 Mx)|rewrite<-Dz;exact(proj2 Mx)]. }
assert(Sz:Yy z=Yy s)by exact Same.
destruct(YfIX s z ev rec Sz Ms Mz Ps)as(Pz&Oz).
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qjy.Ye0E u s(strlit "cur_cont")(proj1 Mu)
(proj2 active_writer_table)(proj2 ProofBatch0066.Qjy.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qjy.Ye0E u s(strlit "ev")(proj1 Mu)
(proj1 active_writer_table)(proj1 ProofBatch0066.Qjy.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Active. }
assert(WhereZ:forall c,Yec z ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n rec+104<=w2n c/\w2n c<w2n ev))
by(intros c O;exact(Where c(Ou c(Os c(Oz c O))))).
destruct(YfbE z x ev rec w Mz Mx Curz Snapshot Store Layout Gap Pz WhereZ)as(Px&Ox&Kx).
destruct(YfbD z x rec w Curz Snapshot Store)as(Gx&_).
assert(Mzs:memory z=memory s)by exact(f_equal fst Same).
assert(Mud:memory u=memory done_)by exact(f_equal fst OutData).
assert(F8:forall j,(j=8 \/j=232) ->memory x(ev+n2w j)%w=memory done_(ev+n2w j)%w).
{ intros j J;rewrite(Kx j ltac:(destruct J as[-> | ->];auto)),Mzs,(Ops j J),Mud;reflexivity. }
assert(F88:memory x(ev+n2w 88)%w=memory done_(ev+n2w 88)%w)
by(rewrite(Kx 88 ltac:(auto)),Mzs,K88s,Mud;reflexivity).
exists ev,rec,l;rewrite Gx.
split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|split;[exact Px|split]]]]]].
- intros c O;exact(WhereZ c(Ox c O)).
- split.
+intros base cap B8 B232;apply Pl;unfold Yj in*;[rewrite<-(F8 8(or_introl eq_refl));exact B8|rewrite<-(F8 232(or_intror eq_refl));exact B232].
+unfold Yj in*;rewrite F88;exact L88.
Qed.
End QcUn.

Module QcUo.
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
Import QGK QbVp QbVr QY QT Qah Qa3 QeZ Qd3 Qf4 Qce Qjt QZ QbF Qap QfN QaF QbI QaU QQ QsJ Qab Qj4 QdG Q48 Q5f QJ Qac Qag Qaa QN QG QbAB QlL Qxi Qgy Qad QaV QU8.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import Parameters.

Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)Ymy)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.


Theorem YiT3 input ctxt s0 k s t ev rec ret cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->
Ybh s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yct s ev rec ->
(forall a,Yec s ev a ->scratchStart<=w2n a) ->
(forall a,Yec s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall en,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
forall r z,evaluate(prologue,en)=(r,z) ->Yaf r ->clock t<=clock z ->
forall a,Yec s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Ywz en a) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
YgM s ev cut ->scratchStart<=w2n cut ->YgNC t ev/\
Yct t ev rec/\(forall a,Yec t ev a ->Yec s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w/\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w/\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run Fresh High.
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
pose proof(YaO _ _ _ _ Site)as Zt;rewrite Run,B in Zt;cbn[snd]in Zt.
specialize(Move en Site Entry rr z B Flow Zt).
destruct(YJD _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,YeC ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YQ _ _ _ _ B Men)as Mz.
pose proof(YQ _ _ _ _ Run Ms)as Mt.
destruct(YfIW input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))
(fun a A=>Move a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R]))B Flow)as(Pz&Oz&K8&K232&K88).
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
split.
2:{
split;[|split;[|split;[|split]]].
- apply(Ynl z t ev rec Pz(YzT z t Mz Mt));[|exact Keep].
intros low(h&H&L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(Y5G z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
}
assert(Fen:YgM en ev cut).
{ unfold YgM,Yj;rewrite Mem;exact Fresh. }
destruct(YgNI input ctxt s0 k en z rr ev rec cut D M Ren
ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen
(fun a A=>Move a(or_introl(Oen a A)))Fen High B Flow)
as(l&data&Lo&Buf&Header&Slot&Data&Size).
exists l,data;split;[exact Lo|split;[exact Buf|split;[exact Header|]]].
assert(HeaderKeep:forall i,List.In i[0;16] ->Yj t l i=Yj z l i).
{ intros i I;apply Keep;right;exists l;split;[exact Slot|exists i;split;[cbn in I|-*;tauto|reflexivity]]. }
rewrite !HeaderKeep by(cbn;auto);split;[|auto].
unfold Yj;rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl))));exact Slot.
Qed.
End QcUo.

Module QcUp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRN QY QT QbZ Qda QaqS Qd9 Qau Qax Qce Qjt QZ QbF Qap QjU QfN QaF Qaj Qcs QbN QacJ QU8 QbI QQ QbT QaL Q1W QwM Qdk QbDT QLE Qnc Qk1 Qft QsJ Qab Qai QvI QaE QfO Qbn QPK QbBO Qer QcC4 Q48 QdK QJ Qag Qqe Qkg Qb7 QmD Qfa Qfc QbEw Qaa QN QG Qat Qjy Qav.
Open Scope N_scope.
Local Opaque evaluate.

Local Opaque Yi guestAst.

Local Example prepare_heap_checks:YjS[]YaY=true/\YhI YaY=true/\
excludes_site YlQ Yl2 YaY=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 



 



 
End QcUp.

Module QcUq.
Import QcUL QcUg QcUh Qln QcUl QcUn QcUk QbNp QkT QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qp3 Qgu Qmi QaG QZ QaU QbF QaF Qa2 QbT Qaa QLE Quh QcZ Qxm QR2 QLR QgI Qah Qce QbX Qci QlL QgN Qam Q1g QzM Qd3 QQN QY QT Qd9 Qap Qak Qns Qai QdG QpQ Qew Qaf QJ Qac Qb7 QqR QN QG Qjy QXw QjH Q9U QbM0 QXp Q6a Qcy QnP Qdk QbZ Qjt QjU QiW QdK Qik QZL Qf8 QQ Qaj Qab Qao Qxv QkT Qj3 QoB Qj4 Qda.
Import Base.
Import panLang.
Import SourceSemantics.
Import QPD QT QCB QU Qan Qaj Q7e Q9T Qm5 QaC QQ QbT Qa8 Qe8 Qab Qai QdW Q45 Qaf Qao QJ Qbw Qaa QN QdF QG Qaz Qby Qam Q1R QnT Q98 QY Qap Qbn QaF QdG QzM Qj4 Qdh QcR Qda QAU Qcw Qag.
Import Parameters.
Import extra.
Import QQx Q4y Qbh Qew QdK Qik Qxv QZb Q2z QWM QNJ QNs QcR QbX Qtm Qqv QCk QJJ Qa6 Qau.

Import QmU Qer QXw Qq0 QdW QbDU QbAT QbAQ QxC Qd9 QjH Qvq Qe8 QmZ Qdv Qax Qjy QbAS Qai Qde Qb7 QqR Qda Qcy Qac QbT Qjt Qa2 Q6b Q1g QX7 QwJ QjU QZ Qj4 QaF QQ QlL Qd3 QbF QcH QaG QaV Qat QdP Qbw Qag QdG QV8 QG QJ Qaf QN QT Qao Qaa QaU Qbq QgI QR2 Qns Qap Qah Qce Qak Qj3 QY Q81 Qpo QbPu QLR.
Import list.
Import Q8m QgI QgC QzC QvP QYD Q79 QbAy QbAz QbB1 Q96 QbBB QxC Qvq Qos Qce Qah Qap QG QJ Qao Qaf QN QT Qaa QiA Qci QaO QaU QmZ SiteEm.
Import QR2 Qpo QbPp QbPq QbPr QbPs QbPt Qns QZ QpQ Qp3 Qq5 QqQ Qj4 QmU Qjy QjU QeC.

Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QOE QxV.
Local Opaque evaluate Yi guestAst.
Theorem YiT4 input ctxt s0 k cut x en r fin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
setter_tables_from start(cut+1) ->YYW start cut ->
Yiu start cut ->
cut<=clock x ->reached QG.entry_call start Ycg x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
evaluate(prologue,en)=(r,fin) ->Yaf r ->cut<=clock fin ->
forall cell,w2n rec<=w2n cell ->Ywz en cell.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiSg input ctxt s0 k x cut D U P Setters Auth Time At)
as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YP _ _ C0 _ _ Site).
destruct(Ye0H start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
destruct(Yj en ev 112)as[msg]eqn:Ptr.
intros cell Later.
destruct(classic(Yiw en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(Yays en fin ev msg r Even Ptr Run NoErr)as(D1&D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _(Yhsu en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->Yd7(w2n w)(globals en) ->Ywz en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia.
Qed.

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
Import SourceSemantics.
Import Parameters.
Import Q8T QbVs QbVp QY QT Qah Qce Qjt QZ QbF Qap QfN QaF Qaj Qh3 QbI QQ QaL QsJ Qab Qai QbBO Qj4 QdG Qaf QdK Qik Ql9 QJ Qac Qag Qiu Qb7 QmD QN QG Qjy Qam Qay Qaa QcUo QcUp QoF QnX QaU Qer QeC Qew.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QxV.
Local Opaque evaluate Yi guestAst.
Theorem YiT5 input ctxt s0 k x y ev rec cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Ycg x ->
evaluate(Qb7.start_call,x)=(None,y) ->
Ybh x ->YF x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yct x ev rec ->
(forall a,Yec x ev a ->scratchStart<=w2n a) ->
(forall a,Yec x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,Yec x ev a ->w2n rec<=w2n a) ->
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
setter_tables_from start(cut+1) ->YYW start cut ->
Yiu start cut ->
cut<=clock y ->
YgM x ev(rec+n2w 103)%w ->YgNC y ev/\
Yct y ev rec/\(forall a,Yec y ev a ->Yec x ev a) /\
memory y(ev+n2w 8)%w=memory x(ev+n2w 8)%w/\memory y(ev+n2w 232)%w=memory x(ev+n2w 232)%w/\
memory y(ev+n2w 88)%w=memory x(ev+n2w 88)%w.
Proof.
intros D start M At Call Empty Act Cur Fr Gap Rlow Pk Scr Out Bound U P Se Auth Sites Time Fresh.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YQ _ _ _ _ Call Mx)as My.
pose proof(evaluate_clock _ _ _ _ Call)as Le.
pose proof(Yet9 _ _ _ _ _ Call)as Tick.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last& [= <-] &L&Body&_& ->).
destruct(Qh3.YeQN)as(ps&Fn).
pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|exact Tick]]. }
assert(Act2:reached QG.entry_call start(Yh guestFn_frame_start)entry).
{ refine(reached_child _ _ Qb7.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
pose proof(path_mapped _ _ _ _ M Act2)as Men.
assert(MG:Yy entry=Yy x)by reflexivity.
destruct(YfIX x entry ev rec MG Mx Men Pk)as(Pen&Oen).
assert(High:scratchStart<=w2n(rec+n2w 103)%w).
{ rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
assert(Move:forall en,reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
forall r z,evaluate(prologue,en)=(r,z) ->Yaf r ->clock last<=clock z ->
forall a,Yec entry ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Ywz en a).
{ intros en Here Frame r z Run Good Z a A.
change(cut<=clock last)in Time.
refine(YiT4 input ctxt s0 k cut x en r z ev rec D U P Se Auth
Sites(N.le_trans _ _ _ Time Le)At Act Cur
(Yn _ _ _ _ _ _ Act2 Here)Frame Run Good(N.le_trans _ _ _ Time Z)a _).
destruct A as[Own|[-> | ->]];[exact(Bound a(Oen a Own))| |];
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YiT3 input ctxt s0 k entry last ev rec ret(rec+n2w 103)%w D M Act2 Empty Act Cur Fr Gap Rlow Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))Move Body Fresh High)
as(Log&Pl&Ol&K8&K232&K88).
split;[exact Log|].
pose proof(YQ _ _ _ _ Body Men)as Ml.
destruct(YfIX last(set_locals(locals x)last)ev rec eq_refl Ml My Pl)as(Py&Oy).
split;[exact Py|split;[intros a A;exact(Oen a(Ol a(Oy a A)))|split;[exact K8|split;[exact K232|exact K88]]]].
Qed.
Theorem YiT6 input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->Yii start lower ->
Yiu start(lower+1) ->
reached QG.entry_call start driver head ->lower+1<=clock head ->
YIg head.
Proof.
intros D start U P Setters Rows Sites At Time ev rec Ev Cur.
pose proof(proj1(Yn1 start lower(lower+1)ltac:(lia)Rows))as Auth.
pose proof(YiSy input ctxt s0 k lower D U P(proj2 Rows))as Auth136.
pose proof(YiSx input ctxt s0 k lower D U P(proj2 Rows))as Fields.
pose proof(YiSu input ctxt s0 k lower D U P Setters
(YiSw input ctxt s0 k lower _(fun ev a H=>or_introl H)D Fields))as OpF.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YR _ _ _ D)]).
destruct(YcMA _ _ C At)as(x&y&Cl&Cy&Xt&Call&End).
assert(Cx:=YP _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold YF in Ev;rewrite Eq in Ev,Cur.
rewrite(Yap _ _(proj1 active_writer_table)(Qb7.start_call,x)Cx eq_refl _ _ Call)in Ev.
rewrite(Yap _ _(proj2 active_writer_table)(Qb7.start_call,x)Cx eq_refl _ _ Call)in Cur.
destruct(YiT2 input ctxt s0 k x lower D U P Setters Auth136(proj2 Rows)OpF ltac:(lia)Xt)
as(ev' &rec' &l&Evx&Curx&Fr&Rlow&Gap&Px&Where&Pl&L88).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Evx in Ev;injection Ev as ->.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Curx in Cur;injection Cur as ->.
pose proof(YeE input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Scr:forall a,Yec x ev a ->scratchStart<=w2n a)
by(intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(Out:forall a,Yec x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a)
by(intros a A;destruct(Where a A)as[E|[E|(_&Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
destruct(YiSh input ctxt s0 k x(lower+1)D U P(YiT _ _ Setters)Auth ltac:(lia)Xt)
as(e&r&E&R&_&_&_&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Bound:forall a,Yec x ev a ->w2n rec<=w2n a)
by(intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
pose proof(YQ _ _ _ _ Call Mx)as My.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YiT5 input ctxt s0 k x y ev rec(lower+1)D M Xt Call Empty Evx Curx Fr Gap Rlow Px Scr Out Bound
U P(YiT _ _ Setters)Auth Sites ltac:(lia)Fresh)
as((q&data&Above&_&_&Handle&Ptr&Cap) &Py&Oy&K8&K232&K88).
destruct(YfIX y head ev rec End My Mh Py)as(Ph&Oh).
pose proof(f_equal fst End:memory head=memory y)as Mhy.
assert(Slot:Yj head ev 88=panSem.Word l)by(unfold Yj in*;rewrite Mhy,K88;exact L88).
exists l;refine(conj Ph(conj _(conj Slot(conj(fun a A=>Scr a(Oy a(Oh a A)))_)))).
- intros base cap B8 B232;apply Pl;unfold Yj in*;[rewrite<-K8,<-Mhy;exact B8|rewrite<-K232,<-Mhy;exact B232].
- unfold Yj in*;rewrite Mhy in Slot|- *.
rewrite Handle in Slot;injection Slot as<-.
split;[exact Cap|intros d Read;rewrite Ptr in Read;injection Read as<-;exact Above].
Qed.
End QcUq.

Module QcUr.
Import QcUk QY.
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
Import QG Qiy Ql9 Qai Qah Qce Qb7 Qcm QJ Qaf QT QN Qaj QbI Qau QQ Qap QdO QaL QaF Qaa Qac Qbe QaX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qro Qh9 Qcy Qa4 QbB QKL QkA QL9 Qk1 Qqm Qcg Qcz Qav Quj Qnc Qda QcO QwM Qg7 QI2 QgN QgH Qd4 Qam QZ Qak QQ QbF Qbn QPK Qab QbE QaG QaK.

Import Q0x QdK Qik QbM Qayi Qd8 QaiO QN6 Qdl QbT Qao QnP Qc5A Qde ProtectedGlobal Qa3 QaY Qat QaE Qdk.
Theorem YiT7 input ctxt s0 k lower x ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YiSs start lower ->
reached QG.entry_call start Ycg x ->YF x ev ->lower<=clock x ->
Yad x ev.
Proof.
intros D start U P Setters Auth Xt Ex Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YbdX start x(proj1 M)Xt)as(post&z&T&Ready&Store&Eq&w&Snap).
destruct(YbdY start post(proj1 M)Ready)as(open&s&op&fin&out&_&_&_&_&_&_&_&_&After&Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YeaV input ctxt s0 k lower s D U P Site ltac:(lia))
as(child&rec&Fr&Lo&Gap& (Ev&R&Empty&Stack) &Buf).
pose proof(YMw s post(YP _ _(proj1 M)_ _ Site)Run)as Keys.
destruct(Ybj _ _ _ _ Store)as(_&G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
unfold YF in Ex,Ev;rewrite KeysX,Ev in Ex by auto;injection Ex as<-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(YbH _ _ _ _ _ _(Ydx z _ rec 24 Cz) (Snap:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
assert(Bpost:Yad post child).
{ destruct(YaN YI preparation s)as(j&W).
destruct(YBd s post j(YP _ _(proj1 M)_ _ Site)Run W)
as[(Same&_)|(en&last&v&cost&C&Same&Body&Grade&End&_&_&Inside)].
- exact(Yen s post child Same Buf).
- apply(Yen last post child End).
apply(YiL en last child).
+exact(YbG _ _(@YmP _ _)_ depth_keeps_frame_floor en last _(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Site Inside))Body).
+intros i I;apply(YiSt input ctxt s0 k lower YfBf(fun ev a H=>or_intror H)
D U P Setters Auth s en last child rec v Site Ev R Fr Gap Inside Same Body).
*pose proof(Ya6 _ _ _ _ _ _ _ _ Inside Run Body);lia.
*exists i;split;[destruct I as[->|[->| ->]];cbn;auto|reflexivity].
+exact(Yen s en child Same Buf). }
apply(YiL z x child);[now rewrite G| |exact(Yen post z child Eq Bpost)].
intros i I;apply Keep;intro Bad;apply(f_equal w2n)in Bad;destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi.
unfold YmJ in I;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcUr.

Module QwU.
Import QcUL QcUg QcUh QcUk QcUr.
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

Import QrL QY QT Qah QbZ Qda Qci QdO Qd9 Qd3 QkA Qce Qjt QZ QlN QjU QaF QbM Qaj QmU QqQ Qiy QoB Qq5 QbI QaU QQ QbT QaL Qns Qdk Qk1 Qab Qai QaE Qbn QgI Qpo Qer Qj4 QdG QpQ Qew QqT Qeh Qj3 Qaf QdK Qik Ql9 QJ Qac Qiu Qb7 QmD Qcy Qaa QN QG Qat Qd8 QkT Qp3 QlL Qgy Qjy Qq0 Qam Qay QjH.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QxV.
Local Opaque evaluate Yi guestAst.
Theorem YIB input ctxt initial k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
setter_tables_from start(lower+1) ->YYW start lower ->
Yiu start lower ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
forall s,lower<=clock s+1 ->reached QG.entry_call start Yb5u s ->Yne s.
Proof.
intros D start Setters Auth Sites U P.
apply(YcMB input ctxt initial k lower D).
- intros x Time At;exact(YiSg input ctxt initial k x lower D U P Setters Auth Time At).
- intros x en fin r ev rec Cut Origin Site Frame Root Record Floor Gap Run End Time.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
assert(Re:Ypx en ev rec)by(change(Ypx(Yl en)ev rec);rewrite Frame;exact Root).
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YvQ;destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia. }
destruct(Yj en ev 112)as[msg]eqn:Ptr;destruct(classic(Yiw en msg))as[Quiet|Busy].
+destruct(Yd0a en fin r(YP _ _ C0 _ _ Site)Run)as[Ev Cur].
destruct Re as(E&C&T);split;[exact(eq_trans Ev E)|split;[exact(eq_trans Cur C)|]].
unfold Yj;rewrite(YfYn input ctxt initial k en ev msg(rec+n2w 16)%w r fin
D Site E Record ltac:(lia)ltac:(left;lia)Ptr Quiet Run End);exact T.
+destruct(YiSi input ctxt initial k x lower D U P Setters Auth Cut Origin)as(e&cursor&E&R&Fresh).
rewrite(proj1 Root)in E;injection E as<-;rewrite(proj1(proj2 Root))in R;injection R as<-.
assert(FreshEn:YgM en ev(rec+n2w 16)%w).
{ apply(Ytv x en ev _ Record Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
refine(YfTG input ctxt initial k lower x en r fin ev rec D U P FreshEn Cut Origin Site Frame Root Record Floor Gap Run End Time _(Y1m(rec+n2w 16)%w ltac:(lia))).
exact(Sites x en r fin ev rec msg Cut Origin Site Frame Root Record Floor Gap Run End Time Ptr Busy).
Qed.
Theorem YiT8 input ctxt s0 k cut x en r fin ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start cut ->YC QG.entry_call start cut ->
setter_tables_from start(cut+1) ->YYW start cut ->
Yiu start cut ->
cut<=clock x ->reached QG.entry_call start Ycg x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
evaluate(prologue,en)=(r,fin) ->Yaf r ->cut<=clock fin ->
Yg5Z ev a ->w2n ev<=w2n a ->
memory fin a=memory en a.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin Obs High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiSg input ctxt s0 k x cut D U P Setters Auth Time At)
as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Above:scratchStart<=w2n a)by lia.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YP _ _ C0 _ _ Site).
destruct(Yj en ev 112)as[msg]eqn:Ptr;destruct(classic(Yiw en msg))as[Quiet|Busy].
- exact(Yg6B input ctxt s0 k en ev msg a r fin D Site Even Fr Above Obs Ptr Quiet Run Flow).
- destruct(YiSi input ctxt s0 k x cut D U P Setters Auth Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YvQ;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:YgM en ev(rec+n2w 16)%w).
{ apply(Ytv x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ye0H start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
assert(Scopes:forall w,scratchStart<=w2n w ->Yd7(w2n w)(globals en) ->Ywz en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
refine(YfTI input ctxt s0 k en fin r ev(rec+n2w 16)%w a cut D Site Even Fr FreshEn ltac:(lia)ltac:(lia)High Run Flow TimeFin _ _).
+intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:Yd7(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
+intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yak _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YP _ _ Ce _ _ AtY).
assert(Target:b=Yg8)by(rewrite(Qci.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(Yg69 input ctxt s0 k site y args ls rt ev a o z D
(Qaa.Yn _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(Y1m a Above)Eval Good).
Qed.
Theorem YiT9 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
YfBe start lower ->setter_tables_from start(lower+1+1) ->YYW start(lower+1) ->
Yiu start(lower+1) ->
forall head,reached QG.entry_call start driver head ->lower+1<=clock head ->Y3Q head.
Proof.
intros D start U P Depth Setters Auth Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
apply(Yg6H input ctxt s0 k lower D U P).
- intros s t ev Site E Time Run a A;destruct(YaN YI preparation s)as(j&W).
destruct(YBd s t j(YP _ _(proj1 M)_ _ Site)Run W)
as[(Eq&_)|(en&fin&v&cost&C&Same&Body&Grade&End&_&_&Inside)].
+now rewrite(f_equal fst Eq:memory t=memory s).
+destruct(Yd9q input ctxt s0 k lower s D U P Site ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(child&rec&Ev&Fr&Cur&Lo&Gap).
unfold YF in E,Ev;rewrite Ev in E;injection E as<-.
assert(Cut:lower<=clock fin)by(pose proof(Ya6 _ _ _ _ _ _ _ _ Inside Run Body);lia).
rewrite(f_equal fst End:memory t=memory fin),(Depth s en fin child rec v Site Ev Cur Fr Gap Inside Same Body Cut a A).
now rewrite(f_equal fst Same:memory en=memory s).
- intros x y ev At E Time Call a A;pose proof(evaluate_clock _ _ _ _ Call)as Tick.
destruct(YV6 input ctxt s0 k lower x ev D U P At ltac:(lia)E)as(rec&Fr&Cur&Lo&Gap).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YeE input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
assert(Cells:YdS ev)by(apply YkJ;rewrite<-(proj2 Mx);apply(Ycf x ev _ Mx Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(Yevd ev rec a Fr Gap A))as Outside.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(Yet9 _ _ _ _ _ Call)).
pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct(classic(YjL x ev))as[Q|B].
+exact(proj2(YdAB en last ev rec ret Mx Empty E Cur Fr Gap Q Body)a Outside).
+assert(Entry:reached Ycg x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
assert(Keep:forall pen z rr,reached(Yh guestFn_frame_start)en prologue pen ->
Yl pen=Yl en ->evaluate(prologue,pen)=(rr,z) ->Yaf rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good.
pose proof(Ya6 _ _ _ _ _ _ _ _ Sub Body Do)as T.
destruct A as(i&Ii& ->).
assert(Hi:w2n ev<=w2n(ev+n2w i)%w)by(assert(Ib:i<=232)by(cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia).
refine(YiT8 input ctxt s0 k(lower+1)x pen rr z ev rec _ D U P Setters Auth Sites ltac:(lia)At E Cur
(Qaa.Yn _ _ _ _ _ _ At(Qaa.Yn _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(lower+1<=clock last)in Time;lia)_ Hi).
left;right;exists i;split;[cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];tauto|reflexivity]. }
exact(proj2(Y0e en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
Theorem YiTA input ctxt s0 k lower head ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YiSs start lower ->YYW start(lower+1) ->
Yiu start(lower+1) ->
reached QG.entry_call start driver head ->lower+1<=clock head ->YF head ev ->
Yad head ev.
Proof.
intros D start U P Setters Auth Rows Sites At Time Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YcMA _ _(proj1 M)At)as(x&y&Cl&Cy&Xt&Call&End).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
assert(E:YF x ev).
{ unfold YF in*;rewrite(f_equal snd End:globals head=globals y)in Active.
rewrite(Yap _ _(proj1 active_writer_table)(Qb7.start_call,x)(proj1 Mx)eq_refl _ _ Call)in Active;exact Active. }
pose proof(YiT7 input ctxt s0 k lower x ev D U P Setters Auth Xt E ltac:(lia))as Buf.
destruct(YV6 input ctxt s0 k lower x ev D U P Xt ltac:(lia)E)as(rec&Fr&Cur&Lo&Gap).
pose proof(YeE input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
apply(Yen y head ev End).
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(Yet9 _ _ _ _ _ Call)).
pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in*;change(Yad last ev).
destruct(classic(YjL x ev))as[Q|B].
- exact(YdeH en last ev rec ret Mx Empty E Cur Fr Gap Q Body Buf).
- assert(Entry:reached Ycg x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
apply(YiL en last ev);[exact(Yb6C(Yh guestFn_frame_start)en last _(proj1 Mx)ltac:(vm_compute;reflexivity)Body)| |exact Buf].
intros i I;set(a:=(ev+n2w i)%w).
assert(Outside:YeC ev rec a).
{ unfold a;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;unfold YmJ in I.
split;[intros off K Eq;apply(f_equal w2n)in Eq;cbn in K;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Keep:forall pen z rr,reached(Yh guestFn_frame_start)en prologue pen ->
Yl pen=Yl en ->evaluate(prologue,pen)=(rr,z) ->Yaf rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good;pose proof(Ya6 _ _ _ _ _ _ _ _ Sub Body Do)as T.
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
assert(Hi:w2n ev<=w2n a)by(unfold a;unfold YmJ in I;rewrite Yq by(pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);lia).
refine(YiT8 input ctxt s0 k(lower+1)x pen rr z ev rec a D U P(YiT _ _ Setters)Rows Sites ltac:(change(clock head+1<=clock last)in Cy;lia)Xt E Cur
(Qaa.Yn _ _ _ _ _ _ Xt(Qaa.Yn _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(clock head+1<=clock last)in Cy;lia)_ Hi).
right;exists i;split;[exact I|reflexivity]. }
exact(proj2(Y0e en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
End QwU.

Module Qvu.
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
Import QOu Q1S QbUm Qar QAZ QrP QaC QwZ Qfy QpL QhH QaR Qaq Qas Qad Qbp Qb6.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YDm(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yle s t ->
Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yi9 t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op(RT&item&address&inner& (Place&Prefix) &Gaps&Loc&High&Rows&Sep).
pose proof Prefix as((hp&H&A&Cap&_) &_).
pose proof Op as(G&D&Byte&K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold Yo;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|
now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(Yti s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- refine(YgLI s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp
Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _).
+unfold Yo;now rewrite G.
+intros;now rewrite G.
+intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(YyO s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner B L Op Rows).
Qed.

 
Theorem YiTB(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
88<=w2n log ->w2n log+YJ<=w2n tx ->
Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall item address inner,
Yoh s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ytb bs tx msg item ->
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner ->
(forall c k,YZ item c k ->YU log YJ c k) ->
(forall r,List.In r inner ->Yav(YZ item)r) ->
Yb6 s t bs tx msg fence first/\
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner/\
exists post,Yoh t ws post kb bs pl rows n bo arr tx log builder msg fence first/\
Ytb bs tx msg post/\forall hp,Yo s hp ->YpA hp item post) ->
Yi9 t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder Low After(RT&item&address&inner&Cache&Gaps&Loc&High&Rows&Sep)Read.
assert(Clear:forall r,List.In r inner ->Yav(YZ item)r).
{ intros q I b len c k Seg;exact(Sep q I b len c k(or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(Keep&Next&it&Pc&New&Grow).
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(H&_&_&_&Tx&Fence&Msg&Bound&_).
specialize(Grow hp H).
split;[exact(Keep X RT)|].
exists it,address,inner;refine(conj Pc(conj New(conj _(conj _(conj Next _))))).
- exact(Grow log YJ Low ltac:(vm_compute;discriminate)ltac:(lia)Loc).
- intros b len Part.
destruct RT as(h&_&_&_&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as<-.
destruct(Bounds b len Part)as(Min&Size&End).
exact(Grow b len Min ltac:(lia)End(High b len Part)).
- intros q I b len c k Part Seg.
destruct Part as[P|[P|P]].
+exact(Sep q I b len c k(or_introl P)Seg).
+exact(Sep q I b len c k(or_intror(or_introl P))Seg).
+pose proof(proj1(YCA s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
destruct(YIt s hp q c k Rq Seg)as(Lc&Width&End).
pose proof(proj1 Rq)as Base;change(2701131776<=w2n(Yx q))in Base.
assert(Apart:forall d size,YZ item d size ->YU c k d size).
{ intros d size Hit;destruct(Clear q I d size c k Hit Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia)ltac:(lia)End Apart b len P);[right|left];assumption.
Qed.
End Qvu.

Module QcUs.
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
Import QcM QhF QfJ Qar QAZ QrP Qd5 Qb9 Qfy QZH Qia QOK QeN Qkm QaR Qad QkP Qfn QmS QnZ Qas.
Open Scope N_scope.

 
Lemma YiTC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h os fs ws owns:
Ygl s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
Ygl t bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
Y7 s bs tx msg fence first owns ->
Y7 t bs tx msg fence first owns.
Proof.
intros(H&_&_&_&_&_&_&_&_&_&O&R&W&Group&_)
(Pt&Al&Max&Bl&Tx&Fence&Msg&Top&Bs&Ts&Ot&Rt&Wt&Gt&Unique&_)
(h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds').
unfold Yo in H';rewrite H in H';injection H' as<-.
assert(Os:os=os').
{ apply(Yvr s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Yvr s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(Yvr s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique Bounds'))))))))))))))).
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.

Theorem YiTD {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,YaC s ws item ->Ycd s ws bs ->Ytb bs tx msg item ->
YaC t ws item/\Ycd t ws bs) ->
YeP s t bs tx msg fence first ->
(forall address lo inner,
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(Ycp s bs tx msg fence first frames ->
forall p v,List.In(p,v)frames ->forall q,List.In q inner ->Yav(YcI s p)q) ->
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(Ycp t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcI t p b len ->
(Ycp s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcI s u b len) \/
(forall base,Yo s base ->w2n base<=w2n b)) ->
YfC bs pl rows n bo arr tx log buf msg fence first t next/\
(forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros builder((ws&item&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)
CC Move Rows Step.
destruct(CC ws item Cache Place Gaps)as(Live&Placed).
destruct(Y9u s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
assert(Same:forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
{ intros owns Own;destruct(Move owns Own)as(more&Rt&Sub).
exact(Yej t bs tx msg fence first owns more Rt Sub). }
split;[|exact Same].
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(Same _ Tables))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old&u&v&Hit&Prev0)|New].
- exact(High Old ws item Cache u v Hit b len Prev0).
- intros d size Seg _;right.
destruct Cache as(h&H&_&_&Min&Ready).
exact(N.le_trans _ _ _(proj2(proj2(YkU s h ws item Min Ready d size(or_intror Seg))))(New h H)). }
assert(Clear:Ycp s bs tx msg fence first frames ->
forall p v,List.In(p,v)frames ->forall q,List.In q inner ->Yav(YcI s p)q).
{ intros Res p v I q Hit b len c k Part Seg.
pose proof(proj1(YCA s bs pl rows n bo arr tx log builder msg fence first inner q Ext Hit hp old fresh warm Lay))as Rq.
refine(Apart hp q(proj1 Lay)Rq(Reg q Hit)b len c k(or_introl _)Seg).
split;[exact Res|exists p,v;auto]. }
destruct(Rows address lo inner Prev Clear)as(nextP& (rn&Data) &Floor).
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_&_&_&_& (top&os&fs&hot&Post) &_&Et&Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YCA t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q&_).
assert(q=r)by exact(Ya7 t top h q r Q Ready Eq);subst q.
pose proof(proj1(YCA s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(Res&p0&v&Hit&Rel)|(Above&w&it&Curr&S)].
- destruct(Step Res p0 v Hit b len Rel)as[Prev0|New].
+exact(Apart hp r(proj1 Lay)Rq(Reg r I)b len c k(or_introl Prev0)Seg).
+right;exact(N.le_trans _ _ _(YPB s hp r c k Rq Seg)(New hp(proj1 Lay))).
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
refine(Apart hp r(proj1 Lay)Rq(Reg r I)b len c k(or_intror _)Seg).
split;[exact Above|exists ws,item;auto].
Qed.

Theorem YiTE {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,YaC s ws item ->Ycd s ws bs ->Ytb bs tx msg item ->
YaC t ws item/\Ycd t ws bs) ->
YeP s t bs tx msg fence first ->
(forall address lo inner,
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(Ycp t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcI t p b len ->
Ycp s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcI s u b len) ->
YfC bs pl rows n bo arr tx log buf msg fence first t next/\
(forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros builder Head CC Move Rows Step.
refine(YiTD s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move(fun a l i R _=>Rows a l i R)_).
intros Res p r I b len Rel;left;exact(Step Res p r I b len Rel).
Qed.

Theorem YiTF {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,YaC s ws item ->Ycd s ws bs ->Ytb bs tx msg item ->
YaC t ws item/\Ycd t ws bs) ->
(forall hp os fs hot,Ygl s bs pl rows n bo arr tx log builder msg fence first hp os fs hot ->
Ygl t bs pl rows n bo arr tx log builder msg fence first hp os fs hot) ->
(forall address lo inner,
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(Ycp t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcI t p b len ->
Ycp s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcI s u b len) ->
(exists ws item,YaC s ws item/\YaC t ws item) /\
YfC bs pl rows n bo arr tx log buf msg fence first t next/\
(forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros builder Head CC Layout Rows Step.
split.
{ pose proof Head as((ws&item&Gap&Place&Cache&_) &_).
exists ws,item;exact(conj Cache(proj1(CC ws item Cache Place Gap))). }
refine(YiTE s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC _ Rows Step).
destruct Head as(_&_&_&address&lo&prior&Low&R&Fl&Apart).
destruct(Y9u s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
intros owns Own;exists owns;split;[|auto].
exact(YiTC s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm owns
Lay(Layout hp old fresh warm Lay)Own).
Qed.
End QcUs.

Module Q6Z.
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
Import QkP QcM QhF QfJ Qar QrP QnZ Qac Qfy QpL Qia QcUs QeN Qad.
Open Scope N_scope.

Definition Yq8 {F}(s t:state 64 F):Prop:=
forall hp ws item next,Yo s hp ->YaC s ws item ->YaC t ws next ->
YpA hp item next.

Lemma YiTG {F}(s t:state 64 F)ws item next:
YaC s ws item ->YaC t ws next ->
(forall hp,Yo s hp ->YpA hp item next) ->
Yq8 s t.
Proof.
intros A B Keep hp w i j H C D.
destruct(live_cache_unique s ws item w i A C)as(E&G);subst w i.
destruct(live_cache_unique t ws next ws j B D)as(_&Eq);subst j.
exact(Keep hp H).
Qed.

Lemma YiTH {F}(x a u y:state 64 F):
Yl a=Yl x ->Yl y=Yl u ->
Yq8 a u ->Yq8 x y.
Proof.
intros Entry End Move.
change(Yq8(Yl x)(Yl y));rewrite<-Entry,End;exact Move.
Qed.

Theorem YiTI {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,YaC s ws item ->Ycd s ws bs ->Ytb bs tx msg item ->
YaC t ws item/\Ycd t ws bs) ->
YeP s t bs tx msg fence first ->
(forall address lo inner,
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(Ycp t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcI t p b len ->
Ycp s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcI s u b len) ->
YfC bs pl rows n bo arr tx log buf msg fence first t next/\
Yq8 s t.
Proof.
intros builder Head CC Move Rows Step.
split;[exact(proj1(YiTE s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move Rows Step))|].
destruct Head as((ws&item&Gap&Place&Cache&_) &_).
refine(YiTG s t ws item item Cache(proj1(CC ws item Cache Place Gap))_).
intros hp H b len _ _ _ Clear;exact Clear.
Qed.
End Q6Z.

Module Qk6.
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
Import QcM Q1S Qar QrP QaC Q6Z Qfy QhH QaR Qaq Qas.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
 
Definition Ygu:Type:=(table_instance* (N*word 64))%type.
Definition Yse(tx:word 64)(tag:Ygu):N:=N.max(w2n tx) (fst(snd tag)).

Definition Ydp {F}(stamp:Ygu)(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb(X:word 64->N->Prop):=
let builder:=BuilderKeyBuffer buf in
Y7 s bs tx msg fence first X/\
exists item address inner,
Yoh s ws item kb bs pl rows n bo arr tx log builder msg fence first/\
Ytb bs tx msg item/\
(forall c k,YZ item c k ->YU log YJ c k) /\
(forall b len,X b len ->forall c k,YZ item c k ->YU b len c k) /\
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx stamp)inner/\
(forall q,List.In q inner ->Yav(fun b len=>X b len \/YnP ws item b len)q) /\ item=fst stamp/\ address=snd(snd stamp).

Section Fixed.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pack:=(fun x:state 64 F=>Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Pin:=(fun stamp(x:state 64 F)=>Ydp stamp x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma YXS x:Pack x ->exists stamp,Pin stamp x.
Proof.
intros(R&item&address&L&P&G&J&H&Rows&Sep).
exists(item,(0,address));split;[exact R|].
exists item,address,L;unfold Yse;cbn[fst snd];rewrite N.max_0_r;exact(conj P(conj G(conj J(conj H(conj Rows(conj Sep(conj eq_refl eq_refl))))))).
Qed.

Lemma Y6r stamp x:Pin stamp x ->Pack x/\YaC x ws(fst stamp).
Proof.
intros(R&item&address&L&P&G&J&H&Rows&Sep&Eq&_).
subst item;split;[|exact(proj1(proj2 P))].
split;[exact R|].
exists(fst stamp),address,L;refine(conj P(conj G(conj J(conj H(conj _ Sep))))).
destruct Rows as(reg&Data&Low).
exists reg;split;[exact Data|].
intros ptr Registered;exact(N.le_trans _ _ _(N.le_max_l _ _) (Low ptr Registered)).
Qed.

Lemma YiTJ x y:Pack x ->(forall stamp,Pin stamp x ->Pin stamp y) ->
Pack y/\Yq8 x y.
Proof.
intros Pre Keep;destruct(YXS x Pre)as(stamp&Initial).
destruct(Y6r stamp y(Keep stamp Initial))as(Post&End).
split;[exact Post|].
refine(YiTG x y ws(fst stamp) (fst stamp) (proj2(Y6r stamp x Initial))End _).
intros base Top b len Min Size Bound Clear;exact Clear.
Qed.
End Fixed.
End Qk6.

Module QmR.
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
Import QcM QfJ Q6Z Qvu Qk6 Qac QOu Q1S QbUm Qar QAZ QrP QaC QwZ Qfy QpL QhH QaR Qaq Qas Qad Qbp Qb6.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Pin.
Context(stamp:Ygu).
Local Abbreviation Pack:=(Ydp stamp).

Lemma Yyp(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yle s t ->
Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op(RT&item&address&inner& (Place&Prefix) &Gaps&Loc&High&Rows&Sep&Stable).
pose proof Prefix as((hp&H&A&Cap&_) &_).
pose proof Op as(G&D&Byte&K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold Yo;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|
now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(Yti s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _(conj Sep Stable)))))).
- refine(YgLI s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp
Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _).
+unfold Yo;now rewrite G.
+intros;now rewrite G.
+intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(YyO s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx stamp)inner B L Op Rows).
Qed.

Lemma pinned_frame(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yl t=Yl s ->
Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(Yyp s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(YfgA s s t Eq);repeat split;intros;reflexivity.
Qed.
End Pin.
End QmR.

Module Qni.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qir QZ6 QOu Qw3 QbmC QNC QbMS Qar QT Qah QU QbEV QeZ QaJ Qf5 QaC QaU QbES QQ Qbm QaE Qcu Qcg QJ Qac Qag QhH Qvu Qoy Qiu QmS QN Qat QEo Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiTK(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yl t=Yl s ->
Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yi9 t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(YDm s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(YfgA s s t Eq);repeat split;intros;reflexivity.
Qed.

Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).
Lemma YiTL(s u:S)op bs pl rows n bo arr tx log buf msg fence first ws kb X:
let Q:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,u) ->
(forall h t r,reached YA s(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(Yh(Yaz op),h)=(r,t) ->
Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t)) ->
Q u.
Proof.
intros Q M Before After K Fetch Call Step.
destruct(YaN YI YA s)as(j&W).
pose proof(YiO _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(Ya0 s(n2w op))=Yi)by exact(proj1 M).
destruct(Yhj s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached YA s(Yh(Yaz op))h/\
Yl h=Yl s/\evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfZr _ s _ z op rv C Cen Hop DL Run)|exact(YfZY _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(pinned_frame cacheTag t(set_locals(locals s)z)bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached YA s(Yh(Yaz op))h/\
Yl h=Yl s/\evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfZs _ s _ z op exn C Cen Hop DL Run)|exact(YfZZ _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YQ _(Ya0 s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)
as(RT&item&address&items& (Placed&Cache) &Gaps&Loc&High&Rows&Sep).
destruct(YhZ t entry ev rec(f_equal(@Yy _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Ytt entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(pinned_frame cacheTag last u bs pl rows n bo arr tx log buf msg fence first ws kb X Before After End).
split;[exact(YiS entry last bs tx msg fence first X RT D B Keys ltac:(intros;apply Words;lia))|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+apply(Yhb entry last ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Words;change(w2n Yz)with scratchStart in Max;lia.
+refine(YxQ ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first entry last _ _ D B _ Cache).
*intros key J0;apply Keys;apply in_or_app;now left.
*exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros q Bound;apply Words;lia.
+apply(Yfx1 bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(Yse tx cacheTag)items Before After entry last(Yh guestFn_frame_exception)_ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _((Yh guestFn_frame_exception),entry)(proj1 Mz)_ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros q Bound;apply Words;lia.
Qed.

Lemma YiTM(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->refund_path s t ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Path(RT&item&address&L& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
split.
{ clear -Path RT;revert RT.
induction Path as[x y(G&D&B&K)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J];intro R.
- apply(YiS x y _ _ _ _ _ _ R D B);[intros;now rewrite G|exact K].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(Ys5 stmt x y ev rec fuel r Check M Fr St Run Flow)as(_&Keys&Low).
refine(YiS x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YiS x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- exact(J(IH R)). }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(Yhb s t ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix Placed).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply(Ygyc s t Path);lia.
- exact(YGP s t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Path Prefix).
- exact(YGQ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows).
Qed.
End TrackCache.
End Qni.

Module QcUt.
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
Import QU QaJ Qdh Qc4 QaX Qb4 Qak Qjo QaE QaD Qa0 QJ Qac QN QAM Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YiTN {F} root(start s t:state 64 F):
code s=Yi ->reached root start YV s ->evaluate(YV,s)=(None,t) ->
(exists mid fin,reached root start Ybv mid/\evaluate(YfU,Ya5 s)=(None,mid) /\
Ya mid(strlit "done")(n2w 1) /\Yl mid=Yl s/\evaluate(Ybv,mid)=(None,fin) /\t=YcQ s fin(strlit "done")) \/
(exists pc u,let call:=Ybm(Ya5 s)pc in reached root start YA call/\
evaluate(YA,call)=(None,u) /\t=YjJ s u pc/\
eval s(Yba(strlit "ev")0)=Some pc/\forall j,~YbS s t j).
Proof.
intros C At E;destruct(YbMQ _ _ _ _ _ _ _ _ At E)as(x&fin& [= <-] &Sq&B& ->).
destruct(Ya4 _ _ _ _ B)as(mid&Left&Right).
assert(Visit:reached root start YfU(Ya5 s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YbMR _ _ _ _ Visit Left)as[(D&Data)|(pc&u&Pc&Path&Call& ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(YaN YI YA(Ybm(Ya5 s)pc))as(n&N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahS(Ybm(Ya5 s)pc)u n C Call N);
unfold Ybm,Ya5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcQ,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YaN YI Ybv last)as(j&J);destruct(YahR _ _ _ Dl Right J)as(-> &_).
exists pc,u;split;[exact Path|split;[exact Call|split;[reflexivity|split;[exact Pc|]]]].
intros j0(m&final&k&Sel&Done&_).
lazymatch type of Left with evaluate(_,_)=(None,?mid0)=>change(evaluate(YfU,Ya5 s)=(None,mid0))in Left end;rewrite Left in Sel;injection Sel as<-.
change(Ya last(strlit "done")(n2w 1))in Done.
unfold Ya in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.
End QcUt.

Module QcUu.
Import Qc4 QaE Qat QbUz Qcu Qb4D Qbp Qad Qcg Qar QkU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QpV QhB Qd1 QU Qxs QaJ QaX Qbe Qb4 QcO QaC Qps QbB Qa4 QQ QaL Qcm Qab QaD Qaf QJ Qac Qiv Qb5H QN QcUt Qc4 Qjo Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Section PrefixFloor.
Context {F:Type}(head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf address msg fence first:word 64)(low:N)(Live:state 64 F->Prop).
Let P:state 64 F->Prop:=Yg1 bs pl rows n bo arr tx log buf address msg fence first low.

 
Lemma YiTO(a out:state 64 F) (op:word 8):
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped a ->Ycj a ->YeJ a op ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,out) ->P a ->P out.
Proof.
intros Before After M(ev&rec&Fe&Small&Gap&Stack)Price Fetch Call LiveA.
pose proof LiveA as(_& (_&_&_&_&_&_& (hp&_&_&_&Hp&Al&Hi&_) &_) &_).
destruct(YFu a out ev rec hp op Price Fetch M Fe Small Gap Stack Hp Hi Call)as(_&K&W).
pose proof(YgLd a out ev rec op M Fe Stack Price Fetch Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YetL a out hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first low LiveA _
(J QkU.journal_key ltac:(cbn;tauto)) (J(strlit "journal")ltac:(cbn;tauto))
(J(strlit "journal_cap")ltac:(cbn;tauto))Before After).
constructor;[exact Hp|unfold Yo;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
Qed.

Definition YiTP {G}(x y u:state 64 G)pc:=
y=YjJ(dec_clock x)u pc/\
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc/\
forall j,~YbS(dec_clock x)y j.

Definition YiTQ:=
forall x y,live_history Live head x ->QbB.driver_prefix head x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->
Yao Yar y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,YbS(dec_clock x)y j ->P y) /\
(forall pc u,let a:=Ybm(Ya5(dec_clock x))pc in
reached driver head YA a ->evaluate(YA,a)=(None,u) ->
Yl y=Yl u ->lower<clock u ->YiTP x y u pc ->P a -> ~Yevn a ->
forall op:word 8,eval a Yaq=Some(ValWord(w2w op)) ->
Ycj a -> ~YeJ a op ->P u).

Theorem YiTR:
mapped head ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
w2n tx+72<=w2n address ->P head ->(forall a,Live a ->Ycj a) ->YiTQ ->
forall z,live_history Live head z ->Yao Yar z=true ->lower<clock z ->P z.
Proof.
intros M Low Before After Addr Seed Placed Steps z History On Time.
assert(Frame:forall x y:state 64 F,Yl y=Yl x ->P x ->P y)
by(intros x y E;exact(YY4 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(Frame head(Yc4 head)eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
specialize(IH Enabled ltac:(lia)).
destruct(Steps x y Previous Past Enabled Run On Time Lx(Ly On)IH)as(Child&Dispatch).
destruct(Qcm.YeQ x Enabled)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as At.
destruct(YiTN driver head _ _(YP _ _(proj1 M)_ _ At)At Run)
as[(mid&fin&Site&Sel&Done&E&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+destruct(YaN YI Ybv mid)as(j&W).
apply(Child(12+j)).
exists mid,fin,j;exact(conj Sel(conj Done(conj E(conj End(conj W(conj eq_refl(or_introl eq_refl))))))).
+set(a:=Ybm(Ya5(dec_clock x))pc)in*.
pose proof(Frame x a eq_refl IH)as Pa.
eapply(Frame out);[reflexivity|].
apply(Yew1 bs pl rows n bo arr tx log buf address msg fence first low Before After a out
(path_mapped _ _ _ _ M Site)Body Pa).
intro Miss.
destruct(YRK a out Body)as(op&Fetch).
assert(Stack:Ycj a).
{ destruct(Placed x Lx)as(ev&rec&Fr&Small&Gap&S).
exists ev,rec;exact(conj Fr(conj Small(conj Gap(YhZ x a ev rec eq_refl S)))). }
destruct(classic(YeJ a op))as[Price|Rest].
*exact(YiTO a out op Before After(path_mapped _ _ _ _ M Site)Stack Price Fetch Body Pa).
*exact(Dispatch pc out Site Body eq_refl Time(conj eq_refl(conj Pc NC))Pa Miss op Fetch Stack Rest).
Qed.
End PrefixFloor.
End QcUu.

Module QxL.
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
Import QaA QgG QEh Qir Qb4I Qol QbUp QEl QeE Qar QY Qah QrX QaJ Qap QaT Qmz QayU QwN QEe QaC Qbk Qme Qd5 QQ Qab Qmt Qcg QJ QcJX Qia QcUs QeN Qkm QaR QN Qaq QG Qaz Qby Qfg Qad QbDb QnZ QcM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example counter92:YRz(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yy4 input ctxt s0 k s bs tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n tx ->
w2n(YE bs)+64<=w2n log.
Proof.
intros D start M Site Bs Ts J BT.
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YCd input ctxt s0 k st _ s bs tx D Visit From Bs Ts BT)as(j&Fit&_&Name).
destruct(proj1 journal_globals_fixed)as(Stable&All).
rewrite(proj2(Yak _ _ All _ _ _ _(proj1(path_mapped _ _ _ _ M Visit))Stable From))in J.
rewrite J in Name;injection Name as<-;exact Fit.
Qed.

Theorem YiTS input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 92)) ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
evaluate(YA,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
(Ycp t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcI t p b len ->
Ycp s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcI s u b len) ->
(exists ws item,YaC s ws item/\YaC t ws item) /\
YfC bs pl rows n bo arr tx log buf msg fence first t next/\
(forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_&_&_&ad&low&prior&_& (rn&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key&_).

pose proof Head as(_&_&_&z&l0&pri&_& (r0&ll&_&_& (h0&o&rr&_&_&_& (_&_&_&_&_&_&Name&_) &_) &_) &_).
pose proof(Yy4 input ctxt s0 k s bs tx log D M0 Site Bs Ts Name BT)as KeyGap.
change(w2n hp<=scratchStart)in Max.
destruct(YJZ input ctxt s0 k s D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached YA s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylp input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)YA s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6l input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia)ltac:(lia)Call)as(_&G&Mem).
pose proof(YRC s t _ M Fetch counter92 Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->YgLM bs log a ->memory t a=memory s a).
{ intros a Low End Safe;specialize(Safe Key KeyGap);apply Mem;[unfold YSv;lia|lia]. }
assert(Pt:Yo t hp)by(unfold Yo;rewrite G by(cbn;tauto);exact H).
refine(YiTF s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ _ _ Step).
- intros ws item Cache Place Gaps.
pose proof(Yk2 s ws bs item Cache Place)as(_&Span).
destruct Cache as(h&H0&A0&Cap&L0&R).
pose proof(Yc0 s hp h H H0)as Eq;subst h.
pose proof(proj2(Yhxq input ctxt s0 k s ws kb D Site(proj1 R)Kb))as Bottom.
split.
+exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(Yis s t hp hp ws item R(N.le_refl _)_ Dom Byte _).
*exact(Yap _ _(proj1 ws_pointer_after_init) (YA,s) (proj1 M)eq_refl _ _ Call).
*intros c len q Seg Fit;apply Mem.
-- unfold YB,YSv in*;destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof R as(_&_&_&Room&Ready).
pose proof(YtL _ _ _ Ready _ _ Seg).
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(YkU s hp ws item L0 R c len Seg)as(_&_&End).
unfold YB in Fit;lia.
+destruct Place as(l&u&Min&P).
pose proof P as(tab&b&i&v&c&S&Bound&_).
pose proof R as(_& (_&Slot) &_&Room&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yrg s t ws bs l u tab P S);[now rewrite E|].
intros;apply Mem;[unfold YSv;lia|lia].
- intros h os fs hot Layout;pose proof(Yc0 s hp h H(proj1 Layout))as Eq;subst h.
refine(YqN s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp os fs hot Layout Pt A(conj(N.le_refl _)Max)_ _ Dom Byte _).
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+intros q Cell;apply W.
*exact(YHS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
*exact(Ys0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
*intros K1 K2.
destruct Cell as[I|[I|[I|(r&c&len&I&Seg&Fq)]]];unfold YB in*;try lia.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_).
destruct(proj1 Group r I)as(_&Away).
assert(Region:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YE bs)64)
by(left;apply QgG.active_key_region).
specialize(Away _ _ c len Region Seg);unfold YU in Away;lia.
- intros addr lo inner Rows.
refine(YgLN s t bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first lo inner Before After G J Dom Byte _ Rows).
intros top x Ptr;pose proof(Yc0 s hp top H Ptr)as Eq;subst top;exact(W x).
Qed.
End QxL.

Module QQ2.
Import Qc4 QaE Qat.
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
Import QTS QbUq QbUr QbUv Qb4I QbUp QpV QiF Qar QhB Qd1 Qah QU QrX QaJ QaX Qbe Qb4 QayU QwN QEe QaC QbB Qd5 Qa4 QQ QaL Qab Qcu QJ Qac QcUu Qiv QxL Qb5H Qaa QN QhQ QG Qaz Qby Qfg Qad QbDb QcTe Qdr QaR Qbj QaI QZ QY Qas Qaq QaA QgG Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YiTT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
Y7 s bs tx msg fence first owns ->
(forall b k,YS bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall top a,Yo s top ->w2n bs<=w2n a ->w2n a+8<=w2n top ->YOB bs a ->
YgLM bs log a ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&_&_&Gr&_)
Sub Dom Byte W.
change(w2n hp<=scratchStart)in Max.
refine(YiPa s t bs tx hp os Dom Byte Bl _ _).
- intros i J;unfold Yj;apply(W hp _ H);unfold YOB,YgLM;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros q I.
destruct(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))as(Q&Clear).
split;[exact Q|];intros b k a Seg Cell.
destruct Q as(Lo&_&Wide&Live).
destruct(YcA s hp _ _ _ _ Live Lo Wide b k Seg)as(B&Size&End).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;unfold Ybq;right;right;right;right;right;auto. }
assert(Key:owns(YE bs)64).
{ apply Sub;left;exact(active_key_region bs pl rows n bo arr tx log builder). }
pose proof(Clear _ _ b k Pre Seg)as Low.
pose proof(Clear _ _ b k Key Seg)as Away.
unfold YB in Cell;unfold YU in Low,Away.
change(w2n(n2w 88:word 64))with 88 in Low.
apply(W hp _ H);unfold YOB,YgLM;lia.
Qed.

Lemma Y5o {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
Y7 s bs tx msg fence first owns ->
(forall b k,YS bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=scratchStart ->YOB bs a ->
YgLM bs log a ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros Rt Sub Dom Byte W.
refine(YiTT s t bs pl rows n bo arr tx log builder msg fence first owns Rt Sub Dom Byte _).
destruct Rt as(hp&os&fs&ws&H&A&Max&_).
intros top a P Low End;unfold Yo in H,P;rewrite H in P;injection P as<-.
change(w2n hp<=scratchStart)in Max;apply W;lia.
Qed.
End QQ2.

Module Qux.
Import QEl QQ2 Qdr Qk6 Qas Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qir QZ6 QOu Qw3 QbmC QNC QbMS Qar QT Qah QU QbEV QeZ QaJ Qf5 QaC QaU QbES QQ Qbm QaE Qcu Qcg QJ Qac Qag QhH Qvu Qoy Qiu QmS QN Qat QEo Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cells.
Context(tag:Ygu)(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pin:=(fun x:S=>Ydp tag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma YiTU(x y:S)hp:
Pin x ->Yo x hp ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->
Qdr.account_snapshot x y bs tx.
Proof.
intros(_&item&address&inner& (Placed&Cache) &_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_)H Dom B Keep.
destruct(Yk2 x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
refine(YiTT x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom B _).
intros h a Ph Low End _ _;unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-;apply Keep;lia.
Qed.

Lemma Y1w(x y:S):
Pin x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
Qdr.account_snapshot x y bs tx.
Proof.
intros(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_)Dom B Keep.
refine(Y5o x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom B _).
intros a _ End _ _;exact(Keep a End).
Qed.

Lemma YiTV(x y:S):
Pin x ->refund_path x y ->Qdr.account_snapshot x y bs tx.
Proof.
intros Seed Path.
assert(E:memaddrs y=memaddrs x/\be y=be x).
{ clear Seed;induction Path as[u v(_&D&B&_)|stmt u v ev rec fuel r Check M Fr St Run Flow|stmt u v r Run Keys Low|u v w A IH C J].
- exact(conj D B).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);auto.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);auto.
- exact(conj(eq_trans(proj1 J)(proj1 IH))(eq_trans(proj2 J)(proj2 IH))). }
exact(Y1w x y Seed(proj1 E)(proj2 E)(Ygyc x y Path)).
Qed.
End Cells.
End Qux.

Module QcUv.
Import Qux Qdr.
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
Import Qbfx QbiQ Qb6 QbiT QDI QbUm Qar QY QT QU Qcx QZ Qap QbA4 QaF QaC QQ QwZ QJ QCo QhH Qvu QN Qbp Qct Qae QmR Qk6 Qas Q6Z QcM QfJ.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygu).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma YiTW(x y:T)bs pl rows n bo arr tx log buf msg fence first ws kb X hp stop:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
table_heap_frame x y hp stop ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros BL LT F Keys(R&item&address&L& (Placed&Prefix) &Gaps&Loc&High&Rows&Saved).
pose proof F as[H T0 Al Span _ _ D B W].
split;[exact(Yti x y bs tx msg fence first X hp stop R F)|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Saved))))).
- exact(YgLI x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp stop
Placed Prefix H T0 Al Span Keys D B W).
- refine(Yww x y hp stop bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(Yse tx cacheTag)L Rows F _ BL LT).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];discriminate.
Qed.

Definition YiTX(en:T)child message bs pl rows n bo arr tx log buf msg fence first ws kb X:=
forall x y rv hp len key,
reached Qcx.finish_body en(Yh guestFn_set_code)x ->
table_heap_frame en x hp(Yab hp(len+n2w 8)%w) ->mapped x ->YF x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
Yj x child 160=panSem.Word(n2w 0) ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->
Yj x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->
Yb6 en x bs tx msg fence first ->Yaw x ->
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,Ydp cacheTag y bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X/\account_snapshot x y bs tx.

Lemma YiTY(en mid:T)child message bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped en ->YF en child ->YH child ->Yaw en ->
returned_deposit en en mid child message ->
Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YiTX en child message bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,Ydp cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X/\account_snapshot en mid bs tx.
Proof.
intros BL LT M A Fr Links Ret Seed Publish.
pose proof(proj1 Seed)as R.
pose proof R as(hp&os&fs&warm&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(YgrN en en mid child message hp M A H Cap Ret)
as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YYY en c x child _ _ Fr Fee Heap)as Step.
destruct(YgrJ en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }

assert(Pass:Yb6 en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(Y5Y en x bs tx msg fence first _ _ Q Q
(fun _ _ I=>or_introl I)Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x)k=FLOOKUP(globals en)k).
{ intros k Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence||reflexivity. }
pose proof(YiTW en x bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto))Zero Code Len Addr Cell Msg Small Bound Pass
(Yty en x bs tx msg fence first X _ _ R Step Links)Body Sx)as(ws1&kb1&Sy&Sxy).
exists ws1,kb1;split.
2:{ refine(Yci en x mid bs tx _
(Yci x y mid bs tx Sxy
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X y mid Sy D B
(fun a _=>f_equal(fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
destruct Step as[Ptr P Alx Span Bs Ts Dx Bx W0].
exact(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X en x _ Seed Ptr Dx Bx
(fun a _=>W0 a)). }
refine(Yyp cacheTag y mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X BL LT _ Sy).
exact(conj(f_equal snd MG)(conj D(conj B(fun a _=>f_equal(fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
Qed.
End TrackCache.
End QcUv.

Module Qqy.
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
Import QaA QcM QbkH Qw3 QEl Qar QrX QaC QkU Qme Qd5 Qmt QhH QOK Qbj QaR QN Qaq Qad Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque Yi evaluate.
Import ListNotations.

Lemma YiTZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h top os fs ws owns:
w2n h<=w2n top ->
Ygl s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
Ygl t bs pl rows n bo arr tx log builder msg fence first top os fs ws ->
Y7 s bs tx msg fence first owns ->
Y7 t bs tx msg fence first owns.
Proof.
intros Grow(H&_&_&_&_&_&_&_&_&_&O&R&W&Group&_)
(Pt&Al&Max&Bl&Tx&Fence&Msg&Top&Bs&Ts&Ot&Rt&Wt&Gt&Unique&_)
(h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds').
unfold Yo in H';rewrite H in H';injection H' as<-.
assert(Os:os=os').
{ apply(Yvr s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Yvr s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(Yvr s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists top,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique _))))))))))))))).
2:{ intros b len I;specialize(Bounds' b len I);lia. }
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.

Lemma YKo(x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
Yo x hp ->Yo z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem
(RT&item&address&items& (Placed&Cache) &Gaps&Loc&High&Rows&Sep).
destruct(Yk2 x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&Apart).
pose proof(Yc0 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
assert(Post:Ygl z bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ refine(YqN x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Lay T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(YHS x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(Ys0 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split;[exact(YiTZ x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm X(proj1 Span)Lay Post RT)|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(Yhb x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Low End;apply Mem;lia.
- pose proof Cache as((h&H&_&_&Base&Ready) &Clear&Buf&_).
pose proof(Yc0 x hp h P H)as E;subst h.
split.
+exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yis x z hp stop ws item Ready(proj1 Span) (Keys(strlit "ws")ltac:(cbn;tauto))D B0 _).
intros b len a R C.
destruct(YkU x hp ws item Base Ready b len R)as(_&_&End).
unfold YB in C.
apply Mem;[|lia].
destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Fit&Re).
pose proof(YtL x hp item Re b len Seg);lia.
+refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;exact(conj Post Apart).
- pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
refine(YguW x z bs pl rows n bo arr tx first log _ address builder msg fence first(Yse tx cacheTag)hp old fresh warm items
Rows Lay After D B0 _ Bs Ts _(ex_intro _ stop(conj T(conj Al Span)))).
+intros k I;apply Keys;cbn in I|-*;tauto.
+pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[Tx|[M|(r&b&len&I&Seg&Cell)]]]|J];apply Mem;
try solve[unfold YB in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);
destruct(YcA x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold YB in Cell;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End TrackCache.
End Qqy.

Module QRU.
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
Import Q9L Qir Ql7 QcM Qjg QhF QbTd Qw3 QbbX Qcw QY QT Qah QU QRe Qan QaJ Qaj QQ QbT QsN QnT QVn Qab Qai Qmt Qaf QJ Qcd Qnx Qaa QMI QaI QaR QMy QN Qaq QG Qad Qxe QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiTa input ctxt initial k main sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->
reached QG.entry_call start main sys ->
reached main sys(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ya9 start ws ->w2n YG<=w2n bs ->
forall key,(account_key_phase true s tx key/\YeS s bs key \/
Ye2 s tx 8 20 key/\Ye2 s bs 72 20 key) ->Ya s(strlit "addr")key ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd s ws bs ->Ycd t ws bs/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Origin Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YEF s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yam s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
pose proof Placed as(l&r&Min&tab&_&_&_&_&Slot&Below&_).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold QY.Yj in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qaj.YR guestAst _ initial D)).
assert(W:YGj(Yh guestFn_get_account_optional)s
(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Origin after_block_read en
(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(Y1U en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf5w en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(Yfwu ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
assert(Done:Yam t bs pl rows n bo arr tx log builder msg fence first/\
Y7 t bs tx msg fence first O/\frozen O ws s t).
{ destruct Mode as[(Kp&Kb)|(Kp&Kb)].
- exact(Yfwt ws(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_frozen(Yh guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run). }
destruct Done
as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
split.
{ apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
refine(YO2 t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YgJZ s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next&N&Grow&_).
unfold Yo in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yis s t hp stop ws item C Grow _ Dom B _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtL s hp item Ready b len Seg);lia.
Qed.

Theorem YiTb input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ya9 start ws ->w2n YG<=w2n bs ->
forall key,(account_key_phase true s tx key/\YeS s bs key \/
Ye2 s tx 8 20 key/\Ye2 s bs 72 20 key) ->Ya s(strlit "addr")key ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd s ws bs ->Ycd t ws bs/\YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys.
exact(YiTa input ctxt initial k YA sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D(fun p u=>YhyO input ctxt initial k sys p u D Sys)Sys).
Qed.
End QRU.

Module QWg.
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
Import Qjl QbJ QaB Q06 QbTe Qw3 Q1S QbjJ Qbbf QDI QT QU Qbib Qau Qan QrP QaJ QaC QQ QbT QsN QnT Qc5 Q47 Qab Qai QbL QJ Qcd Qac QRU Qfd QgB Qnx Qaa QN Qqd QG QRe Qah QdE QcB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqn Ygf panLang.Skip).

Theorem YiTc input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first/\Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n bs ->
Ya9 start ws ->
(account_key_phase true s tx key/\ YeS s bs key \/
Ye2 s tx 8 20 key/\Ye2 s bs 72 20 key) ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Origin Map Sys Path U P Tables B After Sponge Work Mode Addr Run Time.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E(Pl&Rows);exact(conj(Yrd a b ws item kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(YcN a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E Rows)). }
assert(Optional:forall en last v,reached(Yh guestFn_get_account)s(Yh guestFn_get_account_optional)en ->Yl en=Yl s ->
(forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
assert(ModeE:account_key_phase true en tx key/\YeS en bs key \/
Ye2 en tx 8 20 key/\Ye2 en bs 72 20 key).
{ destruct Mode as[(Phase&Block)|(Phase&Block)].
- left;exact(conj(account_key_phase_frame true s en tx key E Phase)(Yif s en bs key E Block)).
- right;exact(conj(YnC s en tx 8 20 key E Phase)(YnC s en bs 72 20 key E Block)). }
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct GE as((Place&Cache) &Rows).
split.
- exact(YiTa input ctxt s0 k main sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Origin Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P Get ltac:(lia)Work Sponge key ModeE(Ad _ Addr)Cache Place).
- destruct ModeE as[(Tx&Bs)|(Tx&Bs)].
+exact(YgJe input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D(Qaa.Yn _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)Rows).
+exact(YgaR input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D(Qaa.Yn _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)Rows). }
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
rewrite YvS in Visit,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd1 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaD empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(YjD _ _ _ _ End))).
destruct(Yqd _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s Ygf b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqn Ygf panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as((Place&Cache) &Rows).
pose proof Rows as(_& (_&_&_&_&_& (hp&os&fs&warm&H&A&Hi&BT&TF&FM&MF&FH&_) &_) &_).
pose proof(Qaa.Yn _ _ _ _ _ _ Root At)as Site.
destruct(Ygrb start b u hp Map(Yae _ _ _ D)
Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
split.
{ destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
split.
- refine(Yhb b u ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros;apply Keep;lia.
- exact(Ygsb b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Cache H Pt Al Span
(Ygao b u(path_mapped _ _ _ _ Map Site)Empty)Dom By Keep). }
exact(Yww b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Rows Alloc
(fun k I=>Ygao b u(path_mapped _ _ _ _ Map Site)Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After).
Qed.

Theorem YiTd input ctxt s0 k lower sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first/\Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
let main:=YA in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n YG<=w2n bs ->
Ya9 start ws ->
(account_key_phase true s tx key/\ YeS s bs key \/
Ye2 s tx 8 20 key/\Ye2 s bs 72 20 key) ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys.
exact(YiTc input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb
D(fun p u=>YhyO input ctxt s0 k sys p u D Sys)Map Sys).
Qed.
End QWg.

Module QcUw.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEh QgZ QeE Qah Qau Qaj Qa9 QaC Qca QQ Qa8 Qc8 Qaf QJ QaI QN QG Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiTe input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yem d ->reached Yem d body en ->
Yam en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
w2n(YE bs)+64<=w2n log/\Yaj bs tx/\FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) /\
w2n bs+80<=w2n log/\w2n log+YJ<=w2n tx/\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbE)).
Proof.
intros D start Visit Path R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof R as(h&old&fresh&warm&_&_&Limit&Positive&Tlo&Fence&Msg&Bound&B&T&_).
destruct(YCd input ctxt s0 k d _ en bs tx D Visit Path B T Positive)as(j&Low&High&Name).
destruct journal_globals_fixed as((Stable&JK) & (Fixed&CK)).
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
rewrite(proj2(Yak _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(YAH start d M(Qau.Yae _ _ _ D)Visit)as(buf&actual&stop& (_&_&Cap&_) &_).
destruct(Qca.initialized_block_key_address input ctxt s0 k d D Visit)as(base&BG&K).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Path)),BG in B.
injection B as ->.
destruct initialized_tail_checked as(_&_&_&_&StableKey&Keeps&_).
pose proof(YlF bs ltac:(lia)).
split;[exact Low|]. split;[split;lia|]. split;[rewrite(proj2(Yak _ _ Keeps _ _ _ _ Cs StableKey Path));exact K|].
split;[lia|]. split;[exact High|].
rewrite(proj2(Yak _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.
End QcUw.

Module QcUx.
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
Import Qjl Qhh QXq QbkG Qya QDX Qbex QbeN Qw3 QHK Qef QCe Qb6 QZF QEl QeE Qar QT QCB QU QcLE Qan QaJ Qaj Qu4 QQ QbT QsN QnT Qab Qai QJ Qcd Qac Qag QcR8 QWg Qni QhH Qqy Qnx Qaa QN Qaq QdF QG Qaz QcUw Qir Qah Qa9 QlK QdE QcB Qjb Qh8 Qmz Qbk QaT Qaf.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).

Theorem YiTf sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yem d ->reached Yem d nonce s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(YP _ _(proj1 Map)_ _ Root)as C.
assert(Origin:forall p u,reached Yem d p u ->
FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC boot))YaH).
{ intros p u Route.
assert(Stable:keeps_key YaH YsP Yem=true)by(vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y20 input ctxt initial k d D Root). }
pose proof Seed as(_&i0&a0&l0& (_& (h0&_&_&_&_& (Ws&_)) &_) &_).
rewrite(proj2(Yak _ _(proj1 ws_pointer_after_init)_ d _ s C(proj2 ws_pointer_after_init)Rd))in Ws.
destruct(Y5l input ctxt initial k d D Root)
as(h_init&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
destruct(YiTe input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J)as(High&Order&_&Before&After&_).
pose proof(YiKB s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z/\Key z/\Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yb9 s g _ _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Yb6 g z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YZ6 input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YYJ input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yb9 g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)
as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
split;[exact(Keep sel RT)|].
pose proof(YiKB g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca/\ YeS g bs ca \/
Ye2 g tx 8 20 ca/\Ye2 g bs 72 20 ca).
{ destruct(Ywd bs tx msg fence first g ca Kg(proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(YfZ g bs tx ca(proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(YoN g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(YiTc input ctxt initial k lower Yem d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)items ca val ws item kb
D Origin Map Root(Yn _ _ _ _ _ _ Rd At)U P(conj Place Rows)Before After Floor Work Mode Arg Get ltac:(lia))as(Post&Next).
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
unshelve epose proof(YghX s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz).
pose proof(Yr0 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yb9 z u _ _ _ _ _ _(fun X H=>proj1(Yxt z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yak _ _ JK _ _ _ _ C StableJ Path)),
<-(proj2(Yak _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(YiTe input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)
as(_&_&Buf&_&_&Cap).
assert(Bu:Ydp cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(YKo cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
apply(pinned_frame cacheTag last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End).
assert(ReadTx:Yow tx ca \/Ycb u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm&Idx&Floors&All).
destruct(YgzJ u last bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ M At)Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)
as(_&_&_&_&Move&_&Early).
split;[exact(Move sel RT)|].
assert(Gap:YtM log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Yk2 u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YguV bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)boot u last v ca inner ws item kb
Map(Yn _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A Ku Body)as(Rend&Cend).
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhb u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.



End TrackCache.
End QcUx.

Module QcUy.
Import QayZ.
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
Import QaA QY QT QU QFX QZ QQ QcTe Qdr Qkk Qoh Qbj QaI QN Qaq Qas QaQ Qbt QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Lemma YiTg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(access:bool)sp tab ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp(if access then message_access_rows else tx_rows) ->
Yj s(if access then msg else tx)(record_offset sp)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
Qdr.account_snapshot s t bs tx.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)
Sp Field M T Body.
assert(Binding:exists item,List.In item(fresh++warm) /\tab=Yx item).
{ destruct access.
- destruct(Ybl _ _ _ _ sp Warm Sp)as(pre0&item&rest0&Eq0&Sl&_).
exists item;split;[apply in_or_app;right;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0.
- destruct(Ybl _ _ _ _ sp Tx Sp)as(pre0&item&rest0&Eq0&Sl&_).
exists item;split;[apply in_or_app;left;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0. }
destruct Binding as(item&It& ->).
assert(In:List.In item((old++fresh)++warm))by(rewrite<-app_assoc;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s/\be t=be s/\
forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,YZ item c k ->YU b len c k) ->
YB b len a ->memory t a=memory s a).
{ destruct Body as[(key&value&K&V&Run)|Run];
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:Yav(fun x n=>x=b/\n=len)item).
{ intros x nn c k(-> & ->);apply Apart. }
exact(Ykj s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End
(proj1(Yfg _ _)A b len(conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(YvG s t item hp ret Ready(proj1 M)T Run).
intros(c&k&Seg&C);pose proof(Apart c k Seg);unfold YB,YU in*;lia. }
destruct Effect as(D&B&Keep).
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YB b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>proj2(proj1 Group item In)b len c k Ob)Cell). }

refine(Y25 s t bs tx hp old D B Block _ _).
- intros i J;unfold Yj;apply(Owned bs 80);[left;left;left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
assert(Ne:Yx item<>Yx r).
{ rewrite<-app_assoc in ND;exact(not_eq_sym(YeYp old(fresh++warm)r item ND Old It)). }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>Peer b len c k Seg)Cell).
Qed.

Lemma YiTh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->
Yj s tx(record_offset sp)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
Qdr.account_snapshot s t bs tx.
Proof.
exact(YiTg s t bs pl rows n bo arr tx log builder msg fence first false sp tab ret).
Qed.
End QcUy.

Module QcUz.
Import QcUy Qdr.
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

Theorem YiTi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->
evaluate(YdX(record_offset row)name,s)=(None,t) ->Qdr.account_snapshot s t bs tx.
Proof.
intros G Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t(record_offset row)name tx(Yx item)key(proj1 M)TG Slot Key Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
refine(YdZ s fin t bs tx Exit _).
refine(Yci s en fin bs tx
(YdZ s s en bs tx Entry(Yjj s bs tx))_).
refine(YiTh en fin bs pl rows n bo arr tx log builder msg fence first row _ rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Member SlotE Me T _).
left;exists key,(n2w 1);auto.
Qed.
End QcUz.

Module QcV0.
Import QVm QFp Qbj QT.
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
Import QbA Qbd QY QZ QOA Qbb Qac Qb9 QayZ QaI QN QR8 Qaq Qas Qkj QboA QaQ QaW Qcj QBg QDA Qdr QaA QSK QuD Qcp Qoh Qad Qa5 Qbt QQ QU QJ QpK Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YiTj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yj s bs 72=Word(Yx r) ->YaP s hp r ->
(YJF(Yx r)(array_order(table_arrays_at r))(YcZ(table_arrays_at r))key hp(Yau r) \/YII hp r key) ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Qdr.account_snapshot s t bs tx.
Proof.
intros(h&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&_&_&Bl&Tx&_&Group&ND&Bounds)
Ptr Slot Tr Rel M T K V Run.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YAU _ _ _ Bl YaF ltac:(apply in_or_app;right;now left))
as(q&I& (_&Field) &_).
change(Yj s bs 72=Word(Yx q))in Field.
rewrite Slot in Field;injection Field as Addr.
assert(InQ:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=q)by exact(Ya7 s hp hp r q(proj1 Tr)(proj1(proj1 Group q InQ))Addr).
subst q.
assert(Keep:forall b k a,YS bs pl rows n bo arr tx log builder fence first b k ->
YB b k a ->memory t a=memory s a).
{ intros b k a Own Cell;destruct(Bounds b k Own)as(Low&Size&End).
exact(Ykj s t hp r key value ret(proj1 Tr)Ptr Lim M T K V Run b k a Low Size End
(proj1(Yfg _ _)(proj2(proj1 Group r InQ))b k Own)Cell). }
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
split.
- refine(YiP9 s t bs tx hp old fresh warm Bl Tx
(fun item J=>proj1(proj1 Group item(in_or_app _ _ _(or_introl J))))ND Fit _).
intros b k a[(-> & ->)|[(-> & ->)|(item&J&Ne&_&Seg)]]Cell.
+apply(Keep bs 80);[left;left;left;auto|exact Cell].
+apply(Keep tx 72);[left;right;auto|exact Cell].
+change(Yx item<>theWord(Yj s bs 72))in Ne;rewrite Slot in Ne.
assert(A:List.In item((old++fresh)++warm))by(apply in_or_app;now left).
destruct(proj1(proj1 Group item A))as(Base&_&Str&Live).
destruct(YcA s hp _ _ _ _ Live Base Str b k Seg)as(Low&Size&End).
apply(Ykj s t hp r key value ret(proj1 Tr)Ptr Lim M T K V Run b k a Low Size End);[|exact Cell].
exact(proj1(Yfg _ _)(proj2 Group r item InQ A(not_eq_sym Ne))b k Seg).
- assert(Field:Yj t bs 72=Word(Yx r)).
{ rewrite<-Slot;unfold Yj;apply(Keep bs 80);[left;left;left;auto|].
unfold YB;rewrite Yq by lia;lia. }
assert(Shape:YaP t hp r \/exists nodes order stop,Yo t stop/\aligned 3 stop/\YaP t stop(relocated_row r hp nodes order)).
{ destruct Rel as[Public|Resident].
- exact(YdGB s t hp r key(Word value)ret Tr Ptr Al Lim Public M T K V Run).
- exact(YeKh s t hp r key value ret Tr Ptr Al Lim Resident M T K V Run). }
destruct Shape
as[Same|(ns&ord&stop&_&_&Grown)].
+exact(YiP2 s t bs tx hp hp r r(proj1 Tr)Slot(proj1 Same)Field ltac:(lia)eq_refl(or_introl eq_refl)).
+exact(YiP2 s t bs tx hp stop r(relocated_row r hp ns ord) (proj1 Tr)Slot(proj1 Grown)Field ltac:(lia)eq_refl(or_intror(N.le_refl _))).
Qed.
End QcV0.

Module QcV1.
Import Qnx QVm Qa5 QaH.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qeb QaB Qcw QT QU QOs QUm Qg6 QQ QnT QMe Qab Qgr QiL QJ Qac QaI QN QaQ QWF Qae.

Open Scope N_scope.

Import QcV0 QcUz Qdr QsN Qno QZ Qcp QuD Qaij Qas Qaq QY QaA QaW Qad.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.

Lemma YiTk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
(YeS s bs key \/Ye2 s bs 72 20 key) ->
mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Qdr.account_snapshot s t bs tx.
Proof.
intros Tables Phase M K Run.
assert(Ready:exists hp item,Yo s hp/\Yan s bs 72(Yx item) /\
YaP s hp item/\ (YJF(Yx item)(array_order(table_arrays_at item))
(YcZ(table_arrays_at item))key hp(Yau item) \/YII hp item key)).
{ destruct Phase as[Phase|(hp&item&P&S&R&Size&Rel)].
2:{ exists hp,item;exact(conj P(conj S(conj R(or_intror Rel)))). }
destruct Phase as[((hp&item&P&S&R&Size) &Above&Fit)|(hp&item&P&S&R&Size&Rel)].
- exists hp,item;split;[exact P|split;[exact S|split;[exact R|left;right;rewrite Size;auto]]].
- exists hp,item;exact(conj P(conj S(conj R(or_introl(or_introl Rel))))). }
destruct Ready as(hp&item&Ptr&Slot&Row&Rel).
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
destruct(YoQ s t bs(Yx item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yx item))
by(change(Yj(Yl en)bs 72=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
refine(YdZ s fin t bs tx Exit _).
refine(Yci s en fin bs tx
(YdZ s s en bs tx Entry(Yjj s bs tx))_).
exact(YiTj en fin bs pl rows n bo arr tx log builder msg fence first hp item key(n2w 1)rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Pe Field
(Yh3 s en hp item Entry Row)Rel Me T Key V Body).
Qed.

Theorem YiTl {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start block_lookup_tail s ->
R s ->YeS s bs key ->Ya s(strlit "addr")key ->
(forall x y v,reached root start after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Qdr.account_snapshot x y bs tx) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Qdr.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yph _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(YdZ s s t bs tx Frame(Yjj s bs tx)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycl s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(ProofBatch0080.QsN.Yf5i s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(Y7g mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(YdcL mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(Ycl marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
refine(YdZ s done_ t bs tx Exit _).
refine(Yci s before done_ bs tx _(Witness before done_ ret AtWitness Tb Read)).
refine(YdZ s marked before bs tx Next _).
refine(Yci s mark marked bs tx
(YdZ s s mark bs tx Entry(Yjj s bs tx))_).
exact(YiTk mark marked bs pl rows n bo arr tx log builder msg fence first key value
Tm(or_introl(ProofBatch0080.QsN.Yf5i s mark bs key Entry Phase))Mm Key Write).
Qed.

Local Definition optional_tail:=YmO(Yh guestFn_get_account_optional).

Theorem YiTm {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->
R s ->account_key_phase true s tx key ->YeS s bs key ->Ya s(strlit "addr")key ->
(forall x y v,reached root start after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Qdr.account_snapshot x y bs tx) ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Qdr.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaD(YdX 8 "addr")optional_tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(ProofBatch0080.QsN.Yf5j s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YDr s u key Addr Mark)as Au.
pose proof(YiTi s u bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl)Ms Addr Mark)as Su.
destruct(Yx3 _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(YdZ s u t bs tx Same Su).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycl u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
pose proof(ProofBatch0080.QsN.Yf5j mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(ProofBatch0080.QsN.Yf5i u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
refine(YdZ s last t bs tx Exit _).
refine(Yci s marked last bs tx _
(YiTl root start marked last key value bs pl rows n bo arr tx log builder msg fence first Map AtBlock Rmark BlockZ
(YDr mark marked key AddrM MarkM)Witness Read)).
refine(Yci s mark marked bs tx(YdZ s u mark bs tx Entry Su)_).
exact(YiTi mark marked bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Rm(or_introl eq_refl)Mm AddrM MarkM).
Qed.
End QcV1.

Module QVt.
Import QbbV Qnx QcUz QaQ QHK Qef QgL Qad QcV1 QQ2 Qdr QaA QZ Qgr Qcw.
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
Import Qjl QbV4 QbTc QbMa QT QU Qan QrP Qaj QaC QOd QQ QbT QsN QnT Q47 Qab Qai QJ Qaa Qbj QaI QMy QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Theorem Y7c input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
forall key,(account_key_phase true s tx key/\YeS s bs key \/
Ye2 s tx 8 20 key/\Ye2 s bs 72 20 key) ->Ya s(strlit "addr")key ->
Qdr.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Key Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(All:R t/\Qdr.account_snapshot s t bs tx).
2:{ exact(proj2 All). }
refine(YLL input ctxt initial k(Yh guestFn_get_account)s s t ret
(fun u=>R u/\Qdr.account_snapshot s u bs tx)
D Visit(reached_root _ _)(conj RM(Yjj s bs tx))_ _ _ _ Run).
- intros u v E(A&B);exact(conj(Ycl u v _ _ _ _ _ _ _ _ _ _ _ _ E A)
(YdZ s u v bs tx E B)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(A&Snap)Fr.
split;[exact(YH0 u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|].
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Yci s u v bs tx Snap
(YiTT u v bs pl rows n bo arr tx log builder msg fence first owns A(fun _ _ W=>W)Dom Byte _)).
intros top addr Ptr _ End _ _;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact(Keep addr End).
- intros en last v At Fr Ad(A&Snap)Opt.
assert(Witness:forall x y rv,reached(Yh guestFn_get_account)s after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y/\Qdr.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(YU7 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)|].
refine(YiTT x y bs pl rows n bo arr tx log builder msg fence first owns Rm(fun _ _ W=>W)Dom Be _).
intros top addr Ptr Low End _ _;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact(Keep addr Low End). }
destruct Key as[(Kp&Kb)|Resident].
2:{ refine(Y77 bs pl rows n bo arr tx log builder msg fence first _ s Ms
(fun z=>Qdr.account_snapshot s z bs tx)_ _ _ _ en last key v At A
(YnC s en tx 8 20 key Fr(proj1 Resident))
(YnC s en bs 72 20 key Fr(proj2 Resident)) (Ad key Ka)Opt Snap).
- intros x y _ E Old;exact(YdZ s x y bs tx E Old).
- intros x y addr Rx _ Mx _ Bind Write Old.
exact(Yci s x y bs tx Old
(YiTi x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr Rx(or_introl eq_refl)Mx Bind Write)).
- intros x y addr rv Rx _ Mx B Bind Write Old.
exact(Yci s x y bs tx Old
(YiTk x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx(or_intror B)Mx Bind Write)).
- intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry&Sxy).
exact(conj Ry(Yci s x y bs tx Old Sxy)). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(Yif s en bs key Fr Kb)as Block.
split.
+exact(Yf5l _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block(Ad key Ka)
(fun x y rv W Q E=>proj1(Witness x y rv W Q E))Opt).
+exact(Yci s en last bs tx Snap
(YiTm _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block(Ad key Ka)
(fun x y rv W Q E=>proj2(Witness x y rv W Q E))Opt)).
Qed.

Theorem YiTn input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
forall key,Ycv bs tx msg fence first s key ->Ya s(strlit "addr")key ->
Qdr.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge Ix key Key Ka.
refine(Y7c input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge(proj1 Ix)key _ Ka).
destruct(Ywd bs tx msg fence first s key Key(proj2(proj2 Ix)))as[Sep|Resident];[left|now right].
assert(Mode:Yd5 s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(YoN s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
exact(YfZ s bs tx key(proj2(proj2 Ix))Mode).
Qed.
End QVt.

Module QcV2.
Import QVt Qux Qdr QcV1.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import ListNotations.
Import QaA Qbbp Qbbu Qbbs Qbbv Qbbw Qbmr Qw3 Qb6 Qbc0 Qfn Qbc4 Qbbz QEl Qb9J Qar QT QU QRe Qan QaJ QaF Qaj QaC QgL Quo QQ QbT Qab Qai QJ Qcd Qgr Qac Qni QhH Qqy Qnx Qaa QN Qnw QG Qad QdE QcB.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).

Theorem YiTo sel ws kb main sys input ctxt s0 k(s t:S)sp key ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->
reached QG.entry_call start main sys ->reached main sys deploy_checks s ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ye2 s bs 72 20 key ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D start builder Origin Sys Visit Work Before After U P Run Low Sp Floor Sponge Key Bk Ix Seed.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgbW _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ split;[|exact(YdZ s s t bs tx Eq(Yjj s bs tx))]. exact(pinned_frame cacheTag s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Seed). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycl s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf5z x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G&hp&H&Fit).
pose proof(YnC s x bs 72 20 key Ex Bk)as Bx.
pose proof(Ygb6 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(Yfo s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct Work as(Front&_&_&nib&Nib&Below).
pose proof(eq_trans(Origin _ a(Yn _ _ _ _ _ _ Visit Ra))Nib)as Now.
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YwR ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold YwR;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&warm2&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yo in H,HH;rewrite H in HH;injection HH as<-.
destruct(pinned_frame cacheTag s x bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Ex Seed)
as(RT&item&address&items& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
destruct(Yk2 x ws bs item(proj1 Prefix)Placed)as(LowWs&Top).
assert(Mid:Ydp cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ split.
- set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/sel b len).
pose proof(Yid x bs tx msg fence first O sel R RT)as Joined.
destruct(Ygb2 x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)
ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity))as(Y&_).
exact(Yej y bs tx msg fence first sel Both Y(fun _ _ I=>or_intror I)).
- exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+apply(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros cell A;apply(Ygzz ws x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark LowWs Top cell);lia.
+exact(Ygb5 x y key r bs pl rows n bo arr tx log builder msg fence first ws item kb Mx R Bx Kx Mark Prefix).
+exact(Ygb9 x y key r bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address(Yse tx cacheTag)items Mx R Bx Kx Mark Before After Rows). }
destruct(YgbN input ctxt s0 k a b lower ws hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)
Front Now Below Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct Out as[H0 H1 Al0 Span Keys Dom Byte Keep _].
split.
2:{ pose proof(Yci s x y bs tx(YdZ s s x bs tx Ex(Yjj s bs tx))
(YiTk x y bs pl rows n bo arr tx log builder msg fence first key r R(or_intror Bx)Mx Kx Mark))as Sy.
exact(YdZ s b t bs tx Et(Yci s a b bs tx
(YdZ s y a bs tx Ea Sy)
(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel a b hp
(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid)H0 Dom Byte Keep))). }
apply(pinned_frame cacheTag b t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Et).
refine(YKo cacheTag a b hp stop bs pl rows n bo arr tx log buf msg fence first ws kb sel H0 H1 Al0 Span Dom Byte _ Before After Keep
(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid)).
intros name N;apply Keys;unfold YgbE;cbn[List.map List.In]in N|-*;tauto.
Qed.
End TrackCache.
End QcV2.

Module QC1.
Import Qdr Qux.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiV Qeo Qbg QxJ Qar QyK Qe2 QT Qog Qa3 QU Q8J Qap QaK QaG QbU Q0y QaC QT3 QD5 Qbq QpP QbNF Qkb Qsu Qyx QQ QqE Qhz Qab Q3O Qao Qbw Qag Q7G QcRD QcRF QcOK QhH Qvu Qqy Qkw QhT QN Qa2 QEo Qad Qam Qay Qae.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma YiTp:
forallb(fun k=>forallb(preserves_key k 7)Y2M)Yrn=true.
Proof. vm_compute;reflexivity. Qed.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Let builder:=BuilderKeyBuffer buf.
Local Abbreviation Live:=(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Bundle:=(fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Definition Yq9(x:S):=Live x/\Bundle x/\account_snapshot a x bs tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.

Lemma YiTq(x z:S):
YH ev ->w2n rec+104<=w2n ev ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i(184::Yjv) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->
Yq9 x ->qbb o ev rec z ->Yq9 z.
Proof.
intros Fr Gap G D B Keep(L&Ix&Snap)Iz.
split;[exact(YiKI a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap G D B Keep L Iz)|].
split.
2:{ refine(Yci a x z bs tx Snap
(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z Ix D B _)).
intros q H;apply Keep;intros i I;apply Yp5;[exact Fr|cbn[Yjv List.In]in I;intuition lia|lia]. }
refine(Yyp cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(conj G(conj D(conj B _)))Ix).
intros q H;apply Keep;intros i I;apply Yp5;[exact Fr|cbn[Yjv List.In]in I;intuition lia|lia].
Qed.

Lemma YiTr(x z:S):
YH ev ->w2n rec+104<=w2n ev ->Yy z=Yy x ->
memaddrs z=memaddrs x ->be z=be x ->Yq9 x ->Yq9 z.
Proof.
intros Fr Gap E D B L.
exact(YiTq x z Fr Gap(f_equal snd E:globals z=globals x)D B
(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(Ypa o x z ev rec E(proj1(proj1 L)))).
Qed.

Lemma YiTs(x z:S)dst val r:
YH ev ->w2n rec+104<=w2n ev ->Yvn[64;72;184]dst val=true ->
Yq9 x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaW r ->Yq9 z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1 L))as Ix.
pose proof(YfzO x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
refine(YiTq x z Fe Gap(proj2(Ybj _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Yjv]in In|-*;tauto.
Qed.

Lemma YiTt(x z:S)r:
mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yq9 x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaW r ->Yq9 z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(YfzN x z o ev rec r Mx Fe Gap(proj1(proj1 L))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YDu HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YAd _(Ym7 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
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
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YiTq x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Yjv List.In]in I|-*;tauto.
Qed.
Lemma YiTu root(h:S)site f args:
mapped h ->YH ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund") ->
YN site f args ->YcE root h Yq9 site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 L))as Ix.
pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Free:forall q,(forall i,List.In i(184::Yjv) ->q<>(ev+n2w i)%w) ->
forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Yjv List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(YfzM root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiTq x z Fr Gap
(YfZU c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YGl c z ev _ YbNy r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(Yfz8 root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YfZT Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiTq x z Fr Gap
(YfZV c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YGl c z ev _[strlit "min"]r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.

Lemma YiTv root(h:S)site f args:
mapped h ->YH ev ->w2n rec+104<=w2n ev ->
YcH f=true ->YN site f args ->YcE root h Yq9 site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At(L&BundleX&Snap)Enter Run Flow.
split;[exact(YiKN a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1 L)))as Sx.
destruct(YDi root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof BundleX as((hp&_&_&_&Ptr&Al&Max&_) &_).
assert(Pt:Yo z hp).
{ unfold Yo;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact Ptr. }
split.
2:{ refine(Yci a x z bs tx Snap
(YiTU cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z hp BundleX Ptr D B _)).
intros q _ End;apply Low;change(w2n Yz)with scratchStart in Max;lia. }
refine(YKo cacheTag x z hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Pt Al
(conj(N.le_refl _)Max)D B _ Before After _ BundleX).
- intros key I.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&_&Found&_);rewrite(proj1 Mx)in Found.
exact(Ybx key 7 f((proj1(forallb_forall _ _))((proj1(forallb_forall _ _))YiTp key I)f(YA3 f Check))
vs p ls rt Found(set_locals ls(dec_clock x))z r(proj1 Mx)Run).
- intros q _ End;apply Low;change(w2n Yz)with scratchStart in Max;lia.
Qed.
Lemma YiTw(s t:S)stmt r writers:
Yj3 YKc(YFe writers)stmt=true ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yq9 s ->
(forall site f args,writers f=true ->YN site f args ->
Yhx stmt s Yq9 site f args) ->
evaluate(stmt,s)=(r,t) ->YaW r ->Yq9 t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>YiTr x z Fe Gap)as T.
refine(YEc stmt s Yq9(fun p=>YKc p||arithmetic_read_only(arithmetic_reader 5)p)
(YEy(YFe writers))M(fun x z _=>T x z)_ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(T x z(Ydk _(YbQ 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YKc in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfZL in Rc;subst q.
exact(YiTt x z r0 Mx Fe Gap Full Body Fl).
+destruct q;try discriminate Sp.
exact(YiTs x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Ytg;exact(reader_invocation stmt s Yq9 f Ar T M site args Here). }
unfold YFe in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+apply Ytg.
exact(YiTv stmt s site f args M Fe Gap Stack Here).
+apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytg;exact(reader_invocation stmt s Yq9 _ Ar T M site args Here).
+apply bool_decide_spec in Cg;apply Ytg.
exact(YiTu stmt s site f args M Fe Gap(or_introl Cg)Here).
+apply bool_decide_spec in Credit;apply Ytg.
exact(YiTu stmt s site f args M Fe Gap(or_intror Credit)Here).
+exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
End TrackCache.
End QC1.

Module QcV3.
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
Import QaA QbbV Qcw QT QU Qan Qaj QOd QQ QbT QsN QnT Qab Qai QJ QQ2 QcV1 QcUz Qdr Qnx Qaa QaI QMy QN QG QaQ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiTx input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YG<=w2n bs ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
forall key,(account_key_phase true s tx key/\ YeS s bs key \/
Ye2 s tx 8 20 key/\Ye2 s bs 72 20 key) ->
Ya s(strlit "addr")key ->
Yam t bs pl rows n bo arr tx log builder msg fence first/\
Qdr.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Mode Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Witness:forall x y rv,reached(Yh guestFn_get_account_optional)s after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y/\Qdr.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(YU7 input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)|].
refine(YiTT x y bs pl rows n bo arr tx log builder msg fence first owns Rm(fun _ _ W=>W)Dom Be _).
intros top addr Ptr Low End _ _;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact(Keep addr Low End). }
destruct Mode as[(Phase&Block)|(Tx&Bl)].
- split.
+exact(Yf5l _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms
(reached_root _ _)RM Phase Block Ka(fun x y rv W Q E=>proj1(Witness x y rv W Q E))Run).
+exact(YiTm _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms
(reached_root _ _)RM Phase Block Ka(fun x y rv W Q E=>proj2(Witness x y rv W Q E))Run).
- refine(Y77 bs pl rows n bo arr tx log builder msg fence first _ s Ms
(fun z=>Qdr.account_snapshot s z bs tx)_ _ _ _ s t key ret(reached_root _ _)RM
Tx Bl Ka Run(Yjj s bs tx)).
+intros x y _ E Old;exact(YdZ s x y bs tx E Old).
+intros x y addr Rx _ Mx _ Bind Write Old.
exact(Yci s x y bs tx Old
(YiTi x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr Rx(or_introl eq_refl)Mx Bind Write)).
+intros x y addr rv Rx _ Mx B Bind Write Old.
exact(Yci s x y bs tx Old
(YiTk x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx(or_intror B)Mx Bind Write)).
+intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry&Sxy).
exact(conj Ry(Yci s x y bs tx Old Sxy)).
Qed.
End QcV3.

Module QcV4.
Import Qdr QcUy QVt QaQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbJ QbVy QYG QHK QbfV Qef Qar QT Qke Q8J QcMW Qnk Qan QaJ QbF Qap Qbr QaF Qaj QaC QgL Qbq Qsz QQ Qa8 QsN QnT Qab QA1 Qai Qao QJ Qcd QcOL QC1 Q7G QWg QcPN Qni QhT Qnx Qaa QN Qa2 QG Qam.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma YiTy sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YF h ev ->Ybh h ->
YdR h bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
YN site(strlit "get_account")args ->
Yhx(before_mark gc_m1 YbB)h
(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(L&Seed&Snap)Enter Body Fl.
split;[exact(YiK4 input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_&_&_&Index&_).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Yi8F h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkH h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8G h x ev Fr Clear)as Outer.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ylm bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YrZ a u h x z gc_m1 YbB site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yim x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ylm bs tx msg fence first h c addr
(Yuy h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 Decl)|exact(YR guestAst _ s0 Decl)]).
assert(Mode:account_key_phase true c tx addr/\ YeS c bs addr \/
Ye2 c tx 8 20 addr/\Ye2 c bs 72 20 addr).
{ destruct(Ywd bs tx msg fence first c addr Kc(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(YfZ c bs tx addr(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(YoN c bs pl rows n bo arr tx log builder msg fence first addr Ic KeyLow)|now left]. }
destruct(YiTd input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)items addr rv ws item kb
Decl M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Lz)as(Post&Next).
split.
2:{ exact(Yci a x z bs tx Snap(Yci x c z bs tx
(YdZ x x c bs tx eq_refl(Yjj x bs tx))
(Y7c input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor(proj1 Ic)addr Mode Addr))). }
split.
+exact(proj1(YiFg sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr(Ywd bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic sel RT)).
+exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.

Lemma YiTz sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
evaluate(before_mark gc_m1 YbB,h)=(r,t) ->YaW r ->
Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YiTw cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h t _ r YYI
(proj1 YiCu)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold YYI in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(YiTy sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End TrackCache.
End QcV4.

Module QcV5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qef Qch Qsk QjP QyK Qke Q8J Qan QaJ Qap Qbr QaC QaU QCd Qbq QaN QQ Qa8 Qab Qai Qao QJ Qcd Qac Qag QcOL QC1 QcV4 QcOK QhT QN QG QRT.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Local Abbreviation Live:=(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).

Lemma creation_registered_stage(en:S)p mark c yes b(s t:S)r arm:
mapped en ->YH ev ->w2n rec+104<=w2n ev ->
prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaW v ->Live y) ->
Yj3 YKc(YFe arm)yes=true ->
(forall u,reached YbB en yes u ->forall site f args,arm f=true ->YN site f args ->
Yhx yes u Live site f args) ->
reached YbB en p s ->evaluate(p,s)=(r,t) ->Yaf r ->
Live t \/exists m last,reached YbB en b m/\Live m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\
reached YbB en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgF _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDo _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YQ _ _ _ _ Exec Ms)as Mp.
refine(YiTr cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre u Fr Gap
(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaW v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiTw cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YiTr cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap
(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.

Lemma YiU0 sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached YbB h YgH m/\P m/\evaluate(YgH,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
refine(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ h t r
(fun _=>false)M Fr Gap C1 _(proj1(proj2 YiCu))_(reached_root _ _)Run Flow).
- intros y v;exact(YiTz cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.

Lemma YiU1 sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall m,reached YbB h YgH m ->
Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->
forall site f args,YNh f=true ->YN site f args ->
Yhx(before_mark gc_m2 YgH)m
(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site f args) ->
(forall x,reached YbB h gc_col x ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx gc_col x
(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached YbB h YcR m/\P m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(YiU0 sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct YiCu as(_&_&K&J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 YgH,m)=(v,y) ->YaW v ->
Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel y).
{ intros y v;exact(YiTw cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m y _ v YNh
K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ m last r
YO4 M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YO4 in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Body&Final)].
- left;exact(YiTr cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap
(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End TrackCache.
End QcV5.

Module QcV6.
Import Qdr QcUy QVt QaQ.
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
Import ListNotations.
Import QaA QbJ QUv Qhh Qw3 Qb6 Qblj QbN3 QEl Qar QY QT QU Qke QcLf QcLe QcLg Qly Qap Qbr QaC QgL Quo Qsz QQ QgD QR1 Qbn QjV Qao Qac Qbgb QC1 QcRC QcRB Qni QhH QhT Qjh QN Qaq Qas Qa2 QaQ Qad Qcp.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiU2 sel ws kb(s t:S)ev bs pl rows n bo arr tx log buf msg fence first ca:
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Yj s msg 152 ->YjK s msg 152 ->
Ya s(strlit "contract_address")ca ->Ycb s bs tx msg fence first ca ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YtF,s)=(None,t) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros builder Before After M Fr Ev Link Tr K Created I Run Seed.
pose proof(proj1(creation_warm_packet sel s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run))as Pass.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi4n s t ev(Yx r)ca M K Ev(conj D(eq_trans Link Slot))Run)
as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yx r))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(YhG s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi4l en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
pose proof(pinned_frame cacheTag s en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Entry Seed)
as(_&item&address&inner& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
split.
2:{ refine(YdZ s fin t bs tx Exit(Yci s en fin bs tx
(YdZ s s en bs tx Entry(Yjj s bs tx))_)).
exact(YiTg en fin bs pl rows n bo arr tx log builder msg fence first true
(Build_record_table 152 20 24 4) (Yx r)rv Rm(or_introl eq_refl)SlotE Me Tab
(or_introl(ex_intro _ ca(ex_intro _(n2w 1)(conj Key(conj V SetCall)))))). }
apply(pinned_frame cacheTag fin t bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Exit).
split.
- exact(Yg7 t fin _ _ _ _ _ sel(eq_sym Exit)(proj1(Pass sel(proj1 Seed)))).
- exists item,address,inner;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+destruct(Yk2 en ws bs item(proj1 Prefix)Placed)as(Low&Top).
destruct(Yi4m en fin bs tx msg fence first r hp ca(n2w 1)rv
(YS bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)
Me Rm(or_introl SlotE)Re H Query Tab Key V SetCall)as(_&Keep&_).
apply(Yhb en fin ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Bound End;apply(Keep(n2w 88)(w2n bs+80-88)q ltac:(left;left;do 5 right;auto));unfold Qaq.YB;change(w2n(n2w 88:word 64))with 88;lia.
+exact(YgnU en fin ws item kb bs pl rows n bo arr tx log builder msg fence first
warm_fields(Build_record_table 152 20 24 4)r hp ca(n2w 1)rv
Prefix(or_introl eq_refl)SlotE Re H Al Lim Query Me Tab Key V SetCall).
+exact(YfyN en fin bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)inner r hp ca(n2w 1)rv
Me After Rows(or_introl SlotE)Re H(or_intror Query)Tab Key V SetCall).
Qed.

Lemma YiU3 sel ws kb(a e o s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yj s ev 168=Yj s msg 152 ->YjK s msg 152 ->
Ya s(strlit "contract_address")ca ->Ycb s bs tx msg fence first ca ->
YN site(strlit "warm_address")args ->
Yhx(before_mark gc_m2 YgH)s
(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "warm_address")args.
Proof.
intros builder Before After M Fr Gap Link Tr K Created Here x p ls rt r z Route(L&Seed&Snap)Enter Body Fl.
split;[exact(YiKH a e o s ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
M Fr Gap Link Tr K Created Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(Ix&Quiet&Words&Idx&Pack).
assert(E:x=s/\args=QUv.YnO).
{ change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(u&_&L)]];[contradiction Here| |].
- destruct(YeQF _ _ _ _ _ _ L)as[[-> ->]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
exact(Y18(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YiKG s z p ls rt rv M Enter Body)as(t&Run&Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(YiU2 sel ws kb s t ev bs pl rows n bo arr tx log buf msg fence first ca Before After M Fr Ev Link Tr K Created Idx Run Seed)as(Pin&Step).
exact(conj(pinned_frame cacheTag t z bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(eq_sym Exit)Pin)
(YdZ a t z bs tx(eq_sym Exit)(Yci a s t bs tx Snap Step))).
Qed.
End TrackCache.
End QcV6.

Module QoY.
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
Import Qir QZ6 QDo QOu Qw3 Q1S QbMS QDI Qar QT Qah QU QRn QeZ Qf4 Qce QrP QaJ QbF Qap QaF QaC QaU QQ Qbm Qab QaE Qcg Qao QJ QaV Qac Qoy Qiu QN Qas QGL QbEt Qa2 Qat Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(L:list table_instance).
Definition YzP(x:state 64 F):=
Ybw x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\
Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first.
Local Abbreviation Step:=YzP.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.

Lemma YiU4(x y:state 64 F):Yle x y ->Step x ->Step y.
Proof.
intros(G&D&B&W) (Rows&Place&Cache).
split.
- pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yww x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _ _ Before After).
+constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;change(w2n hp<=scratchStart)in Max;lia.
+intros;now rewrite G.
- split.
2:refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B W Cache);
intros;now rewrite G.
refine(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
pose proof Cache as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply W;lia.
Qed.

Lemma YLp(x y:state 64 F):Yl y=Yl x ->Step x ->Step y.
Proof.
intros Eq;apply YiU4;apply(YfgA x x y Eq);repeat split;intros;reflexivity.
Qed.






End Layout.
End QoY.

Module QcV7.
Import QcV3 Qdr QQ2 QaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbJ Qbg QUv Qhh Qb6 Qbbf Qar QT QU Qke Q8J QcLh QcMY QcLf QcLg Qnk Qly Qan QaJ Qap Qbr Qaj QaC QgL QaU Quo Qsz QQ QbT Qab Qai QjV Qao QJ Qcd Qac QcRI QcRA QC1 QcV5 QcV6 QoY QRU Qni QhT Qjh Qaa QN QkE Qa2 QG.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem created_alive_rows_placed input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
let builder:=BuilderKeyBuffer buf in
let C:=@YzP HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock z ->w2n YG<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\account_snapshot en z bs tx.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya6 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(Yim en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Yk3 x bs tx msg fence first target
(Yb9 en x _ _ _ _ _ _(Ya1 en x _ _ _ _ _ eq_refl)Mode)(proj2(proj2 I)))as(Kp&Kb).
destruct(YiTx input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge(proj1 I)target(or_intror(conj Kp Kb))eq_refl)as(Ry&Sxy).
assert(Mid:C y).
{ destruct(YLp bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows&Place&Cache).
split.
- exact(YgaR input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(YiTb input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia)Layout Sponge target(or_intror(conj Kp Kb))eq_refl Cache Place). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ refine(Yci en x _ bs tx
(YdZ en en x bs tx eq_refl(Yjj en bs tx))_).
refine(Yci x y _ bs tx Sxy _).
lazymatch goal with|- account_snapshot y ?st bs tx=>refine(YdZ y last st bs tx eq_refl _)end.
refine(Y5o y _ bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)Ry(fun _ _ W=>W)Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data). }
apply(YiU4 bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Lemma YiU5 sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YgH s ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Y9b s ev bs tx msg fence first ca ->
YN site(strlit "is_account_alive")args ->
Yhx(before_mark gc_m2 YgH)s
(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle&Snap)Enter Body Fl.
split;[exact(YiKT input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u s x z gc_m2 YgH site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YgA _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y6S s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YhN(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfo w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 w en bs tx msg fence first ca(Ya1 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeV w ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
destruct(YiKF(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp
D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass&High).
destruct(pinned_frame cacheTag w en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Bundle)
as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
destruct(created_alive_rows_placed input ctxt s0 k a en z e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(Yse tx cacheTag)ca ws item items
D Site Rp U P Lz Floor Before After Work Index Addr Cx(conj Rows Place)Body)as((Next&Post) &Step).
split;[|exact(Yci a w z bs tx Snap
(Yci w en z bs tx(YdZ w w en bs tx eq_refl(Yjj w bs tx))Step))].
split;[exact(proj1(Pass sel RT))|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma YiU6 sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->Y5C h ev bs tx msg fence first ->
Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjK h msg 152 ->
Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall m,reached YbB h YgH m ->
Y9b m ev bs tx msg fence first ca ->
Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->
forall site args,YN site(strlit "account_deployable")args ->
Yhx(before_mark gc_m2 YgH)m
(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args) ->
(forall x,reached YbB h gc_col x ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx gc_col x
(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached YbB h YcR m/\P m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
refine(YiU1 cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yi8L input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YNh in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Link&T&Arg&C&_).
exact(YiU3 cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
Before After Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(YiU5 sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site(Yn _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End TrackCache.
End QcV7.

Module QcV8.
Import QVt Qux Qdr QcV1.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbJ QbbT QbZW QUv Qhh Qbbp Qb6 Qar QT QU Qke QcLq QcLx QcLh QcMY QcLf QcLg Qly Qan QcA QaJ Qap QSs Qbr QaF Qaj QaC QgL QaU Quo Qsz QQ QbT Qa8 Qe8 Qab Qai Qbn QjV Qaf Qao QJ Qcd Qac QcV2 QcRJ QcRM QC1 QcV7 QWg QcPN Qni QhH Qbz QhT Qfd Qnx Qjh Qaa QN QkE Qa2 QG QdE QcB QRe.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_snapshot sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->
Ycb en bs tx msg fence first target ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Qdr.account_snapshot en z bs tx.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
pose proof(Yn _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.

pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yb9 en e bs tx msg fence first target
(Ya1 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi61 input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yfo en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfo mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yb9 e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YT4 mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(YKC e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(Yfo en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(Yk3 e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
destruct(pinned_frame cacheTag en e bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
destruct(YiTc input ctxt s0 k lower main sys e mid bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)items target value ws item kb
D Origin Map Sys(Yn _ _ _ _ _ _ Sub ReadSite)U P(conj Place Rows)Before After Sponge Work(or_intror(conj Tx Bl))eq_refl Get ltac:(lia))as(Placed&Next).
pose proof(YiFg sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
assert(Px:Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(YiTo cacheTag sel ws kb main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Sys(Yn _ _ _ _ _ _ Sub Post)Work Before After U P Tail ltac:(lia)Sx Floor Sponge Key
(YnC mid x _ _ _ _ eq_refl Bk)Ixx Px)as(Last&Snap).
split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Last)|].
pose proof(Y7c input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge(proj1 Ie)target(or_intror(conj Tx Bl))eq_refl)as Read.
exact(YdZ en last z bs tx Frame(Yci en x last bs tx
(YdZ en mid x bs tx eq_refl(Yci en e mid bs tx
(YdZ en en e bs tx eq_refl(Yjj en bs tx))Read))Snap)). }
apply(pinned_frame cacheTag mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl).
split;[exact(proj1(P1 sel RT))|].
exists item,address,items;exact(conj Placed(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.

Theorem YiU7 sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->
Ycb en bs tx msg fence first target ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ydp cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
exact(proj1(deploy_snapshot sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed)).
Qed.

Lemma YiU8 sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YgH s ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Y9b s ev bs tx msg fence first ca ->
YN site(strlit "account_deployable")args ->
Yhx(before_mark gc_m2 YgH)s
(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle&Snap)Enter Body Fl.
split;[exact(YiKZ input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u s x z gc_m2 YgH site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite Yga4,Yga8 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y6S s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Yi4n s w ev(Yaa(memory s)ev 168)ca M K0 Ev
(conj(Ycf s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Warm)
as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw),
(YV4 en endw _(proj1 Me)RunW _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKV input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P(Yn _ _ _ _ _ _ Site Hit)(YQ _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Call(YQ _ _ _ _ Warm M)).
destruct(Yi5T ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKW q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfo x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 x en bs tx msg fence first ca(Ya1 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeV x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(deploy_snapshot sel ws kb YA a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D(fun p u=>YhyO input ctxt s0 k a p u D Site)Site Rp Work Before After U P Body Lz Sp Lo Floor Order Addr Cx Index
(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin&Step).
exact(conj Pin(Yci a x z bs tx Snap
(Yci x en z bs tx(YdZ x x en bs tx eq_refl(Yjj x bs tx))Step))).
Qed.

Lemma YiU9 sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->Y5C h ev bs tx msg fence first ->
Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjK h msg 152 ->
Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall x,reached YbB h gc_col x ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx gc_col x
(Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=Yq9 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached YbB h YcR m/\P m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_).
refine(YiU6 cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r
D Work Before After U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(YiU8 sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site(Yn _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
Qed.
End TrackCache.
End QcV8.

Module QcV9.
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
Import Qhh QbkG Qbl5 QDX Qbmy Qw3 Qbep QbmW QEl Qar QT QU QcLF QcLE QaJ Qaj QaC QQ Qab QJ QhH Qaa QN Qaq QdF QG Qaz.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).

Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiUA(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")addr ->Ycb s bs tx msg fence first addr ->
evaluate(Yh guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->
Ydp cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Ydp cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run(R&item&address&L& (Placed&Cache) &Gap&J&High&Rows&Sep).
destruct(YSf s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run)as(_&Move&_).
split;[exact(Move sel R)|].
destruct(Ygvv s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yse tx cacheTag)L ws item kb addr ret
M Before After I A K Rows Cache Run)as(Next&Post).
exists item,address,L;refine(conj(conj _ Post)(conj Gap(conj J(conj High(conj Next Sep))))).
pose proof(proj1(Yk2 s ws bs item(proj1 Cache)Placed))as Base.
apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;exact(Yh0H s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run cell ltac:(lia)Top).
Qed.



End TrackCache.
End QcV9.

Module QTm.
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
Import Qhh Qef Qar QT QU Qan Qa9 QaC QgL QdE QkU QQ Qa8 QcB Qai QJ Qcd QcUx QcV8 QcV9 Qk6 QhH Qqy QN QdF QG Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiUB(x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
Yo x hp ->Yo z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
Yi9 x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yi9 z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem Seed.
exact(proj1(YiTJ bs pl rows n bo arr tx log buf msg fence first ws kb X x z Seed
(fun stamp=>YKo stamp x z hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X P T Al Span D B0 Keys Before After Mem))).
Qed.

Lemma YiUC(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:
let builder:=BuilderKeyBuffer buf in
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Ya s(strlit "addr")addr ->Ycb s bs tx msg fence first addr ->
evaluate(Yh guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->
Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yi9 t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run Seed.
exact(proj1(YiTJ bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed
(fun stamp=>YiUA stamp s t bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel M Before After I A K Run))).
Qed.

Lemma YiUD sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yem d ->reached Yem d(Yh guestFn_increment_nonce)s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yi9 t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key R T U P Map Tbl Addr Ke Jo Sp Run End Seed.
exact(proj1(YiTJ bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed
(fun stamp=>YiTf stamp sel ws kb input ctxt initial k d s t ca lower bs pl rows n bo arr tx log buf msg fence first ret D R T U P Map Tbl Addr Ke Jo Sp Run End))).
Qed.

Lemma YiUE sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)YaH=FLOOKUP(globals(YcC start))YaH) ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->
Ya9 start ws ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->
Ycb en bs tx msg fence first target ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Yi9 en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yi9 z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look Seed.
exact(proj1(YiTJ bs pl rows n bo arr tx log buf msg fence first ws kb sel en z Seed
(fun stamp=>YiU7 stamp sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look))).
Qed.
End QTm.

Module QcVA.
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
Import Q8T QT QbY QaC QkU QQ Qcm QQJ Qeh Qac Qni QcUv QHC Qia QhH Qqy QIp Qcy QN Qbp QTm Qk6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

 
Lemma YiUF(head:T)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yne(Yc4 head) ->YIg head ->
Yi9 head bs pl rows n bo arr tx log buf msg fence first ws kb X ->
forall ev rec tail,YaK(Yc4 head)ev rec tail ->
YfC bs pl rows n bo arr tx log buf msg fence first(Yc4 head) ((ev,rec)::tail).
Proof.
intros Before After Root Fields B ev rec tail Chain.
refine(YiLa(Yc4 head)bs pl rows n bo arr tx log buf msg fence first((ev,rec)::tail)ws kb X(YiTK head(Yc4 head)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl B)_).
intros p r I b len Alloc.
pose proof(Yi1N head b Root Fields ev rec tail Chain p r I b len Alloc);lia.
Qed.

Lemma YiUG(post launch en:T)hp bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
table_heap_frame post launch hp hp ->Yfov post launch ->
Yl en=Yl launch ->
Yi9 post bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yi9 en bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Frame(Gl&_)In Old.
apply(YiTK launch en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After In).
refine(proj1(YiTJ bs pl rows n bo arr tx log buf msg fence first ws kb X post launch Old _)).
intros tag Seed.
exact(YiTW tag post launch bs pl rows n bo arr tx log buf msg fence first ws kb X hp hp
Before After Frame(fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Seed).
Qed.
End QcVA.

Module QuQ.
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
Import ListNotations.

Import QaA QeC QcM Qjg QhF QfJ Qar Qxs Qb5M QaC QaL Qcm Qai Qb4C Qer Qew QdK QJ QtQ Qfy QcKT QqW Qie Qia QcT1 QaI Qb4y Qaq Qas QG Qad QcL QcVA QhH.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Theorem YiUH {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first address ws item frames:
YcV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YF4 s tx log address ->
YbU s bs ws item ->sourceBase<=w2n ws ->Ycd s ws bs ->
w2n bs+80<=w2n log ->
YfC bs pl rows n bo arr tx log buf msg fence first s frames.
Proof.
intros Active Seed W Low Place Before.
pose proof(YkU s bs ws item Low W)as Fit.
pose proof(Fit ws 40(or_introl(conj eq_refl eq_refl)))as(_&_&Bound).
destruct(Yevw s bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf)msg fence first Active ltac:(lia) (N.le_refl _)Seed)
as(hp&os&fs&ws0&J&Cap&Dir&Targets&Layout&Owners&Ext&Reg).
assert(Rt:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(exists hp,os,fs,ws0;exact Layout).
pose proof(Yi1J s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item W Low Place Rt)as Cache.
split;[exact Cache|].
assert(Old:forall u r,YaC s u r ->forall c k,YZ r c k ->w2n c+k<=w2n bs).
{ intros u r C c k Seg.
pose proof Layout as(H&Al&Max&BT&TF&FM&MF&FH&_).
assert(Live:YaC s ws item).
{ exists hp;refine(conj H(conj Al(conj Max(conj Low _)))).
exact(Yis s s bs hp ws item W ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
pose proof(proj2(live_cache_unique s ws item u r Live C))as E.
subst r;exact(proj2(proj2(Fit c k(or_intror Seg)))). }
split;[intros u r C c k Seg;right;specialize(Old u r C c k Seg);lia|split].
- intros _ u r C p v I b len Rel c k Seg High.
pose proof Layout as(_&_&_&BT&TF&FM&_).
specialize(Old u r C c k Seg);lia.
- exists address,(w2n tx),nil;split;[lia|split].
+exists(n2w 0),nil;exact(conj J(conj Cap(conj Dir(conj Targets(conj Rt(conj Owners(conj Ext Reg))))))).
+split;[apply YetG|intros h r H R(src& [] &_)].
Qed.

 
Definition storage_entry {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
let s:=Yc4 head in
(exists address ws item,
YcV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YF4 s tx log address/\
YbU s bs ws item/\sourceBase<=w2n ws/\Ycd s ws bs) \/
(exists(old:state 64 F)ws item kb hp oldTx oldMsg address,
YaC old ws item/\Yo old hp/\w2n hp<=w2n tx/\
YbF s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ycd s ws bs/\Ytb bs oldTx oldMsg item/\
(forall b len,YZ item b len ->YU log YJ b len) /\
YjT s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)) \/
(exists ws kb X,Yi9 head bs pl rows n bo arr tx log buf msg fence first ws kb X) \/
YhP bs pl rows n bo arr tx log buf msg fence first s.
End QuQ.

Module QcVB.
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
Import QTS QbUq QbUr Qir Qb4I Qol QEl Qar QY Qah QrX QaJ Qap QwN QaC Qd5 QQ Qab Qcg QJ Qia QcUs QeN Qkm QaR QN Qaq QG Qad QnZ QcM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiUI input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 64)) ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
evaluate(YA,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
(Ycp t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcI t p b len ->
Ycp s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcI s u b len) ->
(exists ws item,YaC s ws item/\YaC t ws item) /\
YfC bs pl rows n bo arr tx log buf msg fence first t next/\
(forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_&_&_&ad&low&prior&_& (rn&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgLO start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)
as(St&G&Mem).
pose proof(YRC s t _ M Fetch YgLQ Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,YOB bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B Below;apply Mem;[exact B|lia]).
assert(Pt:Yo t hp)by(unfold Yo;rewrite G by(cbn;tauto);exact H).

assert(Keep:forall h os fs hot,Ygl s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first h os fs hot ->
Ygl t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first h os fs hot).
{ intros h os fs hot R;pose proof(Yc0 s hp h H(proj1 R))as Eq;subst h.
exact(YgLP s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp os fs hot
R Pt A(conj(N.le_refl _)Max)ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)Dom Byte W). }
refine(YiTF s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ Keep _ Step).
- intros ws item Cache Place Gaps.
pose proof(Yk2 s ws bs item Cache Place)as(_&Span).
destruct Cache as(h&H0&A0&Cap&L0&R).
pose proof(Yc0 s hp h H H0)as Eq;subst h.
split.
+exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(Yis s t hp hp ws item R(N.le_refl _)_ Dom Byte _).
*exact(Yap _ _(proj1 ws_pointer_after_init) (YA,s) (proj1 M)eq_refl _ _ Call).
*intros c len q Seg Fit;apply W.
-- unfold YB,YOB in*;destruct Seg as[(-> & ->)|Seg];[lia|].
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(YkU s hp ws item L0 R c len Seg)as(_&_&End).
unfold YB in Fit;lia.
+destruct Place as(l&u&Min&P).
pose proof P as(tab&b&i&v&c&S&Bound&_).
pose proof R as(_& (_&Slot) &_&Room&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yrg s t ws bs l u tab P S);[now rewrite E|].
intros;apply W;[left|];lia.
- intros address lo inner Rows.
exact(YgLS s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner hp old fresh warm
Before After G J Dom Byte W Lay(Keep hp old fresh warm Lay)Rows).
Qed.
End QcVB.

Module QcVC.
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
Import QbDa QcM Qol QfJ Qar QY QbEZ Qb8n QAZ Qb4v QrX Qxs QtN QaC QkU Qmt Qb9 Qia QeN Qkm QqP Qbj QaI QaR Qas Qad Qae QnZ.
Open Scope N_scope.

 
Theorem YiUJ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first address prior hp stop:
Yrl s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->
Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
memaddrs t=memaddrs s ->be t=be s ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yrl t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\
forall h r,Yo t h ->Ybe t h r ->Yf1 prior(Yx r) ->
Ybe s hp r.
Proof.
intros(rn&L&N&Cap&Dir&Targets& (h&old&fresh&warm&Lay) &Hist&Ext&Cover)
Ptr Top Al Span Bs Ts J Log C Dom Byte Before After Keep.
pose proof(Yc0 s hp h Ptr(proj1 Lay))as E;subst h.
assert(W:Yeut s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm)
by exact(conj N(conj Cap(conj Dir(conj Targets(conj Lay(conj Hist(conj Ext Cover))))))).
assert(Post:Yeut t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L stop old fresh warm).
{ apply(YfaC s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm stop
Before After W Top Al Span Bs Ts J Log C Dom Byte).
intros b len x R(Low&End).
destruct(YfaB s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm W b len R)as(_&_&Bound).
apply Keep;[|lia].
pose proof Lay as(_&_&_&BT&TF&_).
destruct R as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&S)]]]];try lia.
pose proof(Yf4O s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm L q b len Lay Ext I S);lia. }
destruct Post as(Nt&Ct&Dt&Tt&Lt&Ht&Et&Vt).
split.
- exists rn,L;refine(conj Nt(conj Ct(conj Dt(conj Tt(conj _(conj Ht(conj Et Vt))))))).
exists stop,old,fresh,warm;exact Lt.
- intros h r P R Reg.
destruct(Cover _ Reg)as(q&I&Eq).
destruct(YCA t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L q Et I stop old fresh warm Lt)as(Q&_).
assert(q=r)by exact(Ya7 t stop h q r Q R Eq);subst q.
exact(proj1(YCA s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L r Ext I hp old fresh warm Lay)).
Qed.

Theorem YiUK {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next hp base:
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
Yo s hp ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
base<=w2n bs ->(forall ws item,YaC s ws item ->base<=w2n ws) ->
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(Ycp t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcI t p b len ->
(Ycp s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcI s u b len) \/
w2n hp<=w2n b) ->
(exists ws item,YaC s ws item/\YaC t ws item) /\
YfC bs pl rows n bo arr tx log buf msg fence first t next/\
(forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros((ws&item&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)
Ptr Kh Bs Ts Dom Byte Front Work Words Ws J L C Before After Step.
pose proof Cache as(h&H&Al&Max&BaseWs&W).
pose proof(Yc0 s hp h Ptr H)as Same;subst h.
assert(Top:Yo t hp)by(unfold Yo;rewrite Kh;exact Ptr).
pose proof(Work ws item Cache)as Bottom.
assert(Runtime:forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
{ intros owns Own.
apply(YfUD s t bs tx msg fence first owns _ base Own Tables
(or_introl(Yka bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first))Front Kh Bs Ts Dom Byte).
intros q P;pose proof(Yc0 s hp q Ptr P)as Eq;subst q;exact Words. }
pose proof(YkU s hp ws item BaseWs W)as Fit.
assert(Live:YaC t ws item).
{ exists hp;refine(conj Top(conj Al(conj Max(conj BaseWs _)))).
apply(Yis s t hp hp ws item W(N.le_refl _)Ws Dom Byte).
intros b len a Seg(Begin&End);specialize(Fit b len Seg);apply Words;[|lia].
destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof W as(_&_&_&Span&Ready).
pose proof(YtL s hp item Ready b len Seg);lia. }
split;[exists ws,item;auto|split;[|exact Runtime]].
split.
{ exists ws,item;refine(conj Gaps(conj _(conj Live(Runtime _ Tables)))).
destruct Place as(l&u&Min&P).
pose proof P as(tab&b&k&v&c&S&Bound&_).
pose proof W as(_& (_&Slot) &_&Span&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yrg s t ws bs l u tab P S);[now rewrite E|].
subst tab;destruct(Fit(Yx item)88(or_intror(or_introl(conj eq_refl eq_refl))))as(_&_&End).
intros;apply Words;lia. }
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel c k Seg New.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old&u&v&Hit&Prev)|Above].
- exact(High Old ws item Cache u v Hit b len Prev c k Seg New).
- right;pose proof(Fit c k(or_intror Seg));lia. }
destruct(YiUJ s t bs pl rows n bo arr tx log buf msg fence first address prior hp hp
R Ptr Top Al(conj(N.le_refl _)Max)Bs Ts J L C Dom Byte Before After ltac:(intros;apply Words;lia))as(Rt&Back).
exists address,lo,prior;refine(conj Low(conj Rt(conj Fl _))).
intros h r Ht Ready Registered b len c k Alloc Seg.
pose proof(Back h r Ht Ready Registered)as Rq.
pose proof Rq as(Base&Width&Wide&Contents).
pose proof(YcA s hp _ _ _ _ Contents Base Wide)as Bounds.
destruct Alloc as[(Res&p0&v&Hit&Rel)|(Above&w&it&Curr&S)].
- destruct(Step Res p0 v Hit b len Rel)as[Old|New].
+exact(Apart hp r Ptr Rq Registered b len c k(or_introl Old)Seg).
+right;destruct(Bounds c k Seg)as(_&_&Bound);lia.
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
apply(Apart hp r Ptr Rq Registered b len c k);[right;split;[exact Above|exists ws,item;auto]|exact Seg].
Qed.
End QcVC.

Module QcVD.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbUv Qir QcM Qb4I QbUx QfJ Qi4 QiF QY Qah Qau Qfb Qb3 QrX QaJ Qap QbM QayU QoC QQ Qbm QJ QcJX Qia QN QhQ QdB QG Qad Qav Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.

Theorem YiUL input ctxt s0 k(s t:state 64 HostMemory.HostMemory) (op:word 8)ev rec hp
bs pl rows n bo arr tx log buf msg fence first frames:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
(Ykf op \/Ymr s(w2n op)) ->
mapped s ->Y8 s ->Yay s ev rec ->(Ymr s(w2n op) ->Yad s ev) ->
eval s Yaq=Some(ValWord(w2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yo s hp ->w2n hp<=w2n Yz ->
evaluate(YA,s)=(None,t) ->
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall key,List.In key YlS ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") /\
(forall key,List.In key Qb4I.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
exists base,base<=w2n bs/\(forall ws item,YaC s ws item ->base<=w2n ws) /\
(forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros D start Ms Site Kind M Arena X Buffer Fetch Fr Gap Ptr Lim Call((ws&item&_& (lo&hi&_&tab&b&i&v&c&Gas&Bound&_) &Cache&_) &_).
pose proof Cache as(_&_&_&_&_&Name& (_&Slot) &_&Span&_).
unfold Yj in Slot;rewrite Gas in Slot;injection Slot as Eq;subst tab.
destruct(YJZ input ctxt s0 k s D Site)as(block&kb&_&_&Key&_).
destruct(Yhxq input ctxt s0 k s ws kb D Site Name Key)as((Front&_& (digits&Origin&Room) &_) &_).
assert(Each:forall w q,YaC s w q ->w2n ws<=w2n w).
{ intros w q Curr;destruct(live_cache_unique s ws item w q Cache Curr)as(-> & ->);lia. }
pose proof(Yap _ _(proj1 ws_pointer_after_init) (YA,s) (proj1 M)eq_refl _ _ Call)as Ws.
assert(Small:w2n ws<=w2n bs)by lia.
pose proof(YcD s ev rec X)as Floor.
destruct Kind as[Ar|Mem].
- assert(Low:YhA start ws).
{ intros d H;pose proof(Yc0 _ digits d Origin H)as Eq;subst d;exact Room. }
destruct(YgLY input ctxt s0 k s t op ws D Ms Site Ar Fetch Call Low
(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Floor(conj Gap(proj1 X)))))))as(_&Keys&_&J&W).
split;[intros key I;apply Keys,in_or_app;now left|].
refine(conj Ws(conj J(ex_intro _(w2n ws)(conj Small(conj Each _))))).
change(w2n Yz)with scratchStart in Lim;intros;apply W;lia.
- pose proof(YRP start s Ms(Yae guestAst _ s0 D)Site)as Rdy.
destruct(YgFf input ctxt s0 k s t _ ev rec hp D Site Mem Rdy M Arena X(Buffer Mem)Fetch Fr Floor Gap Ptr Lim Call)as(_&Keys&W).
pose proof(YRC s t _ M Fetch(YgLb s _ Mem)Call)as J.
refine(conj Keys(conj Ws(conj J(ex_intro _(w2n ws)(conj Small(conj Each _)))))).
intros;apply W;lia.
Qed.
End QcVD.

Module QcVE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi7 QeC Qi4 QiF Qar Qau QgA Qh7 Qfb Qet Qan QaJ QZ Qc4 QaX Qbe Qb4 QfN Qak QbY QaF QbM Qaj QcO QaC QkU QbB Qa4 QQ QaL QbP Qab QjZ Qai Qcz QaE Qcu QqG Qer Qew QdK QJ Qac Qag QtQ QxL QcVB QcL2 Q7N QqW Q0o Qpu QlZ Qie QuQ Qia QcVC QcVD QeN Qkm Qaa QaR QN QG Qat Qba QoN Qav Qiv QyB QnZ QcM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiUM input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
((Ykf op \/Ymr a(w2n op)) \/w2n op=64 \/w2n op=92) ->w2n YG<=w2n bs ->
Y8 a ->(forall ev,YF a ev ->Ymr a(w2n op) ->Yad a ev) ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,u) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yrk start bs pl rows n bo arr tx log buf msg fence first x ->
(exists ws item,YaC x ws item/\YaC y ws item) /\
YhP bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Kind Front Arena Buffer Fetch Call Before After(Full&Old&Owned&Order&Store).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Full as((ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_) &Pack).
pose proof(proj1 Exec)as(E&Cur&_).
assert(Cx:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(Pack ev rec tail Cx)as((l&X) &_).
assert(Ca:YaK a ev rec tail).
{ pose proof(f_equal(@globals 64 _)Entry:globals a=globals x)as G.
unfold YaK;rewrite G;exact(conj E(conj Cur(Yip x a ev rec _(f_equal(@memory 64 _)Entry)Spill))). }
pose proof(Yhg x a root stack ev rec tail l Nest(f_equal(@Yy _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj2(proj1(Yia start x bs tx msg fence first Full Old Owned))ev rec tail Cx)as R.
pose proof(Yko x a bs tx msg fence first _(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)R)as Ra.
destruct(YAN x a bs tx msg fence first Entry Owned)as(owns&Rt&_).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&_).
pose proof(YEm x a Entry Order)as Ord.
destruct(YaM _ _ _ Nest)as((Fe&Gap&_) &_).
pose proof(proj1 Xa)as Sx.
specialize(Buffer ev(proj1 Ca)).
pose proof(Yh2 bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx))as Sa.
assert(Class:(((Ykf op \/w2n op=64) \/w2n op=92) \/Ymr a(w2n op)))by tauto.
pose proof(Yyo x a msg Entry Old)as Floor.
pose proof(fun Q=>Yi2s input ctxt s0 k a u root stack ev rec tail l op bs tx msg fence first owns Q
D Site Class Front Buffer Arena Fetch Ma Nest Xa Ca Rt Call Floor)as Step.
destruct(Step _(conj(YiLX a ev rec tail Ca)Ord))as(Keep&Xu&Obs&Backward&_).
pose proof(YiLY a u ev rec tail root stack Ca Nest(proj1(proj1 Xu))Obs)as Cu.
assert(Back:Ycp u bs tx msg fence first((ev,rec)::tail) ->
forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcI u p b len ->
Ycp a bs tx msg fence first((ev,rec)::tail) /\
exists x0 y0,List.In(x0,y0)((ev,rec)::tail) /\YcI a x0 b len).
{ intros _ p r I b len Rs;exact(conj Ra(Backward ev rec tail Cu p r I b len Rs)). }
assert(Both:(exists ws item,YaC a ws item/\YaC u ws item) /\
YfC bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\
(forall region,Y7 a bs tx msg fence first region ->Y7 u bs tx msg fence first region)).
{ destruct Kind as[Kind|[Block|Transient]].
2:{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Block in Fetch.
exact(YiUI input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _
D M Site Fetch Fe(YcD a ev rec Sx)Gap(proj1 Sx)Call Before After Sa Back). }
2:{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Transient in Fetch.
exact(YiTS input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _
D M Site Fetch Fe(YcD a ev rec Sx)Gap(proj1 Sx)Call Before After Sa Back). }
destruct(YiUL input ctxt s0 k a u op ev rec hp bs pl rows n bo arr tx log buf msg fence first _ D M Site Kind Ma Arena Sx Buffer Fetch Fe Gap Hp Hi Call Sa)
as(Keys&Ws&J&base&Low&Work&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YiUK a u bs pl rows n bo arr tx log buf msg fence first _ _ hp base Sa Hp
(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))
Dom Byte Low Work Words Ws
(J journal_key ltac:(cbn;tauto)) (J(strlit "journal")ltac:(cbn;tauto)) (J(strlit "journal_cap")ltac:(cbn;tauto))
Before After _).
intros C p r I b len Rs;left;exact(Back C p r I b len Rs). }
destruct Both as((ws&item&LiveA&LiveU) &Both).
split.
{ exists ws,item;change(YaC(Yl x)ws item/\YaC(Yl y)ws item).
rewrite<-Entry,End;exact(conj LiveA LiveU). }
exact(YiRk start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Time Nest Spill Launch Xu Obs(proj1 Both)).
Qed.

Lemma YiUN start(x y:S)bs pl rows n bo arr tx log buf msg fence first:
Yl y=Yl x ->clock y<=clock x ->
Yrk start bs pl rows n bo arr tx log buf msg fence first x ->
YhP bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Same Time(Full&Old&Owned&Order&Store).
intros e r rest(A&B&Ch).
rewrite(f_equal(@globals 64 _)Same:globals y=globals x)in A,B.
exact(Yh2 bs pl rows n bo arr tx log buf msg fence first x y _ Same
(Store e r rest(conj A(conj B(Yip y x e r _(eq_sym(f_equal(@memory 64 _)Same))Ch))))).
Qed.

Definition YiUO(a:S)(op:word 8):=
Ykf op \/w2n op=64 \/w2n op=92 \/
(Ymr a(w2n op) /\forall ev,YF a ev ->Yad a ev).

Lemma YiUP a op:YiUO a op ->
((Ykf op \/Ymr a(w2n op)) \/w2n op=64 \/w2n op=92) /\
(forall ev,YF a ev ->Ymr a(w2n op) ->Yad a ev).
Proof.
unfold YiUO;intro H;split;[tauto|].
intros ev Act Mem.
destruct H as[Ar|[B|[T|(_&Ready)]]];[| | |exact(Ready ev Act)].
- assert(Fit:w2n op<=9 \/w2n op=74).
{ destruct Ar as[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];lia. }
destruct Mem as[Eq|[(Eq&_)|[Eq|[([|] &Eq)|(Eq&_)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq&_)|[Eq|[([|] &Eq)|(Eq&_)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq&_)|[Eq|[([|] &Eq)|(Eq&_)]]]];cbn in Eq;lia.
Qed.

Section Prefix.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=Yrk start bs pl rows n bo arr tx log buf msg fence first.
Definition YiUQ(Live:S->Prop):=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<=clock y ->source_work YI YV(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x ->
(YbS(dec_clock x)y j ->YhP bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
~YbS(dec_clock x)y j ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,u) ->Yl y=Yl u ->
~YeJ a op ->~YiUO a op ->YhP bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

Theorem YiUR input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YiUQ start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
YiRm start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At U P Front Before After Rest x y j Past On Run Next Low W Lx History Ly Old.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(classic(Yl y=Yl x))as[Same|Diff].
{ pose proof(YiUN start x y bs pl rows n bo arr tx log buf msg fence first Same ltac:(lia)Old)as Done.
split;intros;exact Done. }
destruct(Rest x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean&Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No.
destruct(classic(YiUO a op))as[Placed|R].
- destruct(YiUP a op Placed)as(Kind&Buffer).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Ymq start x Yca lower M(Yae _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
exact(proj2(YiUM input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op
D Site eq_refl End ltac:(lia)Kind Front Arena Buffer Fetch Call Before After Old)).
- exact(Other pc u op NC Pc Site Fetch Call End No R).
Qed.
End QcVE.

Module Qtx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeC Qi4 QfY Qar Qan QaJ Qc4 QaX Qbe Qb4 Qak QaF QbM Qaj QaM QcO QaC QbB Qa4 QQ QaL Qcm Qab Qai QaE Qcu Qer Qew QdK QnH QJ Qac QtQ Qov Qiv QqW Q0o Qie QuQ QcVE Qcf QN QG Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prefix.
Context {F:Type}(start head:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=Yrk start bs pl rows n bo arr tx log buf msg fence first.
Definition YiUS(Live:state 64 F->Prop):=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<=clock y ->source_work YI YV(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yl y<>Yl x ->
(YbS(dec_clock x)y j ->YhP bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
~YbS(dec_clock x)y j ->eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,u) ->Yl y=Yl u ->
~YeJ a op ->reached driver head YA a ->List.In(w2n op)Yfw ->YhP bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

 
Definition YiUT(head:S)lower(Live:S->Prop):=
forall x,QbB.driver_prefix head x ->Yao Yar x=true ->
lower<=clock x ->Live x ->live_history Live head x ->
forall a(op:word 8),Yl a=Yl x ->
reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->Ymr a(w2n op) ->
forall ev,YF a ev ->Yad a ev.

Theorem YiUU(start head:S)cut bs pl rows n bo arr tx log buf msg fence first Live:
mapped start ->Ykb head cut Live ->
YiUT head(cut+1+1)Live ->
YiUS start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->
YiUQ start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros M Fuel Buff Writers x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(Writers x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean&Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No Rest.
assert(Time:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(Qcm.YeQ x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
assert(LocalSite:reached driver head YA a)
by exact(YlR _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
apply(Other pc u op NC Pc Site Fetch Call End No LocalSite).
apply(Yi31 a op);[|exact No|].
- intros[[[Ar|B]|T]|Mem];apply Rest;unfold YiUO.
+now left.
+right;now left.
+right;right;now left.
+right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia)Lx History a op eq_refl LocalSite Fetch No Mem)].
- intros Range;exact(YGa start a x(proj1 M)Site eq_refl
(Fuel x Past On Time History a op eq_refl LocalSite Fetch(or_introl Range))).
Qed.




 
End Qtx.

Module QcVF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qid QbRQ Qjj Qbid Qb8 QY QbBV Qly QcA Qbe QaF QaM QbBe QcO QbBn QbB Qa4 QaL Qab QJ Qaa QaI QN QwO QG QbRR QbBW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma YiUV(head:S)bs pl rows n bo arr tx log builder msg fence first:
Yam head bs pl rows n bo arr tx log builder msg fence first ->
(forall child,YF head child ->Ybg head child msg) ->
forall bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
YlU bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head ->
YlU bs pl rows n bo arr tx log builder msg fence first head.
Proof.
intros R Links bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(ev&rec&a&b&Fr&Lo&Gap&Stack&_&Rows&_).
exists ev,rec,a,b;exact(conj Fr(conj Lo(conj Gap(conj Stack(conj R(conj Rows(Links ev(proj1 Stack)))))))).
Qed.

Theorem YiUW input ctxt s0 k lower head bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YmD start lower ->Yhig start lower ->reached QG.entry_call start driver head ->
Yam head bs pl rows n bo arr tx log builder msg fence first ->
(forall child,YF head child ->Ybg head child msg) ->
forall pre,QbB.driver_prefix head pre ->Yao Yar pre=true ->lower<=clock pre ->
YlU bs pl rows n bo arr tx log builder msg fence first pre.
Proof.
intros D start Awh CB At R Links pre Past On Time.
assert(Th:lower<=clock head)by(pose proof(YaE _ _ _ _(Yck head pre Past));lia).
destruct(Awh head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&_).
pose proof(YiUV head _ _ _ _ _ _ _ _ _ _ _ _ R Links _ _ _ _ _ _ _ _ _ _ _ _ Seed)as Root.
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgC0 start head C0 At)as(x&y&_&Cy&Rx&Sy&Fr).
pose proof(YpS bs pl rows n bo arr tx log builder msg fence first head y(eq_sym Fr)Root)as Ly.
destruct(CB x y Rx Sy ltac:(lia)bs pl rows n bo arr tx log builder msg fence first Ly head At Fr Th)as(Fin&Oth).
apply(YpS bs pl rows n bo arr tx log builder msg fence first(dec_clock pre)pre eq_refl).
refine(YI5 bs pl rows n bo arr tx log builder msg fence first head lower Mh Root Fin _ pre Past On Time).
intros s t op At' Fetch Res Run Low L.
pose proof(Yn _ _ _ _ _ _ At At')as Site.
destruct(classic(w2n op=231 \/w2n op=232))as[Sw|Nsw].
{ exact(YfJH s t(w2n op)_ _ _ _ _ _ _ _ _ _ _ _ Sw Fetch(path_mapped _ _ _ _ Mh At')L Run). }
destruct(classic(List.In(w2n op)YfJa))as[Ar|Nar].
{ exact(YfJc input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site Ar Fetch L Run). }
destruct(N.eq_dec(w2n op)92)as[E|N92].
{ exact(YfJy input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)64)as[E|N64].
{ exact(leaf64 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)74)as[E|N74].
{ exact(leaf74 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
destruct(N.eq_dec(w2n op)8)as[E|N8].
{ exact(leaf8 input ctxt s0 k s t op bs pl rows n bo arr tx log builder msg fence first D Site E Fetch L Run). }
apply(Oth s t op At' Fetch);[|exact Res|exact Run|exact Low|exact L].
pose proof(YfJL s op Res)as R0.
apply YgC1;[exact R0| | |rewrite N2Nat.id;exact Nar|rewrite N2Nat.id;exact N92|rewrite N2Nat.id;exact N64|rewrite N2Nat.id;exact N74|rewrite N2Nat.id;exact N8];
intro E;apply Nsw;apply(f_equal N.of_nat)in E;rewrite N2Nat.id in E;cbn in E;tauto.
Qed.
End QcVF.

Module QuG.
Import QkC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QaA Qid QbRQ Qjj QkP Qi4 QfY Qef Qfn Qdg QY Qau Qb3 QaJ Qc4 QaX Qbe Qb4 Qak Qaj QaM QcO Quo QbB Qa4 QQ QaL QbP Qjo Qai Qcz QaE Qcu QJ QcOf QcPZ Qkt QPH Qrt QRv Qaa QaI QaR QN QdF QG Qat Qaz QcMx Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qb8C QcVF QwO Qb8 QdC Qhh Qm5 Qmh Qj1 QbY.
Definition YiUX {F}(start head:state 64 F)cut bs tx msg fence first(Live:state 64 F->Prop) :=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->Live y ->cut<=clock y ->source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Ynr bs tx msg fence first x ->
YbS(dec_clock x)y j ->YiEn x ->YeP x y bs tx msg fence first.
End QuG.

Module QcVG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkP QbkY Qb6 QY Qet QnZ QbY QqH QbP QjZ Qzg Qac Qag Q7N Q0o Qpu QlZ QHC QaR QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Lemma YiUY(s t:S)ev rec tail l bs tx msg fence first hp more:
YaK s ev rec tail ->YMz s more ->
Y7 t bs tx msg fence first more ->
xinv ev rec tail l t ->
Yguq s t bs tx msg fence first ev hp ->
exists X,Y7 t bs tx msg fence first X/\
(forall b len,more b len ->X b len) /\
forall h d c,Yj t ev 88=panSem.Word h ->Yj t h 0=panSem.Word d ->
Yj t h 16=panSem.Word(n2w c) ->c<dimword 64 ->w2n d<scratchStart ->X d(8*c).
Proof.
intros C Old Rt(_& ((tab&keys&nodes&ord&max&size&stride&_&_&_&
(q&data&n&cap&Slot& (Data&_&Cap) &_&_&_&_&Room&_) &_) &_) &_)
(_&Vector).
assert(Small:cap<dimword 64)by(pose proof(w2n_lt q);lia).
destruct(Vector q data cap Slot Data Cap Small)as[(A&D&K)|(_&_&fresh&Post&Yes)].
- exists more;split;[exact Rt|split;[auto|]].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as<-;rewrite Data in Word;injection Word as<-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
apply(Old ev rec tail C ev rec(or_introl eq_refl));right;exists q,cap;auto 8.
- exists(fun b len=>more b len \/fresh b len);split.
+exact(Yid t bs tx msg fence first more fresh Rt Post).
+split;[auto|].
intros h d c Name Word Count Low Heap.
rewrite Slot in Name;injection Name as<-;rewrite Data in Word;injection Word as<-.
rewrite Cap in Count;injection Count as Eq;rewrite !N.mod_small in Eq by assumption;subst c.
now right.
Qed.

Theorem YiUZ(s t:S)ev rec tail l root stack bs tx msg fence first hp:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yo s hp ->
Yr5 s msg ->YrT s bs tx msg fence first ->Yt6 s ->
YeP s t bs tx msg fence first ->
Yguq s t bs tx msg fence first ev hp ->
rj_inv s ev rec tail l bs tx msg fence first t ->
Yr5 t msg/\YrT t bs tx msg fence first/\Yt6 t.
Proof.
intros C N(_& (_&Tl&_) &_)Ptr Floor(owns&R&Old)Order Move Headers
(Xt& (del&Dt&DC) &Obs).
pose proof Headers as(Del&Log).
pose proof R as(h&_&_&_&H&_&_&_&_&_&MF&FH&_&_&_&_&_&_&_&Bounds).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(Back:forall b len,YcI t ev b len ->
YcI s ev b len \/w2n hp<=w2n b).
{ intros b len[D|(q&c&S0&Data&Size&Small&Heap&Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Log q b c S0 Data Size Small)as[(A&V&Z)|(Above&_)];[left;right;exists q,c;auto 8|now right]. }
pose proof(proj1(proj1 Xt))as St.
split.
- refine(Yi1W s t ev rec tail root stack(Yi1V msg)C N Tl Floor St Obs _).
intros b len Item;destruct(Back b len Item)as[A|Fresh].
+exact(Floor ev rec tail C ev rec(or_introl eq_refl)b len A).
+unfold Yi1V;lia.
- split.
+destruct(Move owns R)as(more&Rt&Sub).
assert(P:YMz s more).
{ intros e c rest K p r I b len Item;exact(Sub b len(Old e c rest K p r I b len Item)). }
destruct(YiUY s t ev rec tail l bs tx msg fence first hp more C P Rt Xt Headers)
as(X&RX&InX&Vec).
exists(fun b len=>X b len \/del b len);split.
*exact(Yid t bs tx msg fence first X del RX Dt).
*refine(Yi1W s t ev rec tail root stack(fun b len=>X b len \/del b len)C N Tl _ St Obs _).
-- intros e c rest K p r I b len Item;left;exact(InX b len(P e c rest K p r I b len Item)).
-- intros b len[D|(q&c&S0&Data&Cap&Small&Low& ->)].
++right;exact(proj1(DC ev rec(or_introl eq_refl)b len D)).
++left;exact(Vec q b c S0 Data Cap Small Low).
+refine(Yi1T s t ev rec tail root stack C N Tl Order St Obs _ _).
*intros Big q d A D Cap.
destruct(Log q d 1 A D Cap ltac:(reflexivity))as[(A0&D0&C0)|(_&Size&_)];[exact(Big q d A0 D0 C0)|lia].
*intros b len Item;destruct(Back b len Item)as[A|Fresh];[now left|right].
intros p r I a n W;pose proof(Bounds a n(Old ev rec tail C p r(or_intror I)a n W));lia.
Qed.

Theorem YiUa(start x a u y:S)root stack ev rec tail l bs tx msg fence first hp:
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yuw start x ->Yr5 x msg ->YrT x bs tx msg fence first ->Yt6 x ->
xinv ev rec tail l a ->Yo a hp ->
YeP a u bs tx msg fence first ->
Yguq a u bs tx msg fence first ev hp ->
rj_inv a ev rec tail l bs tx msg fence first u ->
Yuw start y/\Yr5 y msg/\YrT y bs tx msg fence first/\Yt6 y.
Proof.
intros Begin End Time Chain Nest Full Floor Own Order Xa Ptr Move Headers J.
assert(C:YaK a ev rec tail).
{ destruct Chain as(E&R&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(Yip x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
destruct(YiUZ a u ev rec tail l root stack bs tx msg fence first hp C Nest Xa Ptr
(Yyo x a msg Begin Floor)(YAN x a bs tx msg fence first Begin Own)
(YEm x a Begin Order)Move Headers J)as(New&Owned&Ord).
destruct J as(Xu&_&Obs).
split.
- refine(Yi2y start x y ev rec tail l Full Chain Time _
(Yhg u y root stack ev rec tail l Nest(f_equal(@Yy _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(Yl y)p=memory(Yl x)p);rewrite End,<-Begin;exact(Obs p L).
- exact(conj(Yyo u y msg End New)(conj(YAN u y bs tx msg fence first End Owned)
(YEm u y End Ord))).
Qed.
End QcVG.

Module QcVH.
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
Import QjA QbXX QbXa QbYJ Qbkd QDo QbXM QbXL QbYI QbkM Qbka Qbkc QbXZ QbhQ QbhS Qef Qb6 QHg QbhY Qiz QY QT Qah Qce Qan QaJ QZ QfN QaF Qaj QcL4 QaC QQ Qa8 QbP Qab Qai Qao QJ QaV Qac Qpu Qaa QmS QN QdF Qa2 QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YiUb input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
YjH s bs tx msg fence first ev ->Yi1O s ev ->
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yo s hp ->Ygut s z ev l hp bs tx msg fence first.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YJv input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YCw h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvP Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.

pose proof(Ygud input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCw h x site args At Here))as Rel.

destruct(Prefix _(or_introl(or_introl eq_refl)))as(Tables&Cov&_).
destruct(Cov hp Hp)as(cursor&Ptr&Grow&_).
assert(Big:Yj s l 16<>panSem.Word(n2w 1)).
{ pose proof Packet as(tab&keys&nodes&ord&oc&size&stride&_&_&_&
(q&data&count&cap&S& (V0&V8&V16) &_) &_).
rewrite Slot in S;injection S as<-;exact(Ample l data Slot V0). }
destruct(Yguv input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log builder msg fence first cursor
D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After
Log Big
(fun owns Rt=>Ya1 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt)))
(proj1(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables))
Ptr Call)as(SlotT&Origin).
split;[exact SlotT|].
intros data cap Data Size Small.
destruct(Origin data cap Data Size Small)as[Prev|(Above&Rest)];[now left|right;split;[lia|exact Rest]].
Qed.

Theorem YiUc input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
YjH s bs tx msg fence first ev ->Yi1O s ev ->
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yo s hp ->Yguy s ev l hp bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(YCw h x site args At Here)as Path.
pose proof(YJv input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(top&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(hp=top)by(unfold Yo in Hp;rewrite Ptr in Hp;now injection Hp);subst top.
pose proof(YgR1 s ev rec bs tx msg fence first hp Fr Packet Log Hp Hi ltac:(lia)ltac:(lia))as Seed.
assert(Pre:YgRV s x ev tx msg).
{ split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YgRe s ev rec l hp tab p Packet Fr Hp Slot Pub Cell)as[Watch|(base&len&Seg&Cell0)].
- exact(proj2(proj2(Prefix p Watch))).
- exact(YZN input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path base len Seg p Cell0). }
destruct(YgRX input ctxt initial k s h x z hp ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Hp ltac:(lia)ltac:(lia)Packet Seed Header
(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call Pre)as(_&_&Keep).
split;[|split].
- destruct Packet as(tab&keys&nodes&ord&max&size&stride&Pub&_).
exact(Keep tab Pub _(or_intror(or_introl eq_refl))).
- intros base len(d&keys&nodes&ord&c&S0&K&N&O&C&Rest).
destruct Packet as(tab&ok&on&oo&oc&size&stride&Pub&_& (_&_&_&_&Roof) &_).
assert(Sz:Yj z ev 136=Word tab)by exact(eq_trans(Keep tab Pub _(or_intror(or_introl eq_refl)))Pub).
rewrite Sz in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yj z tab i=Yj s tab i).
{ intros i Small;apply(Keep tab Pub);right;right;left.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,keys,nodes,ord,c;auto 8.
- exact(YiUb input ctxt initial k main hp start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp).
Qed.

Theorem YiUd input ctxt initial k main cursor start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
YjH s bs tx msg fence first ev ->Yi1O s ev ->
reached QG.entry_call boot main start ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
mapped start ->reached main start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
YcB bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YN site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Yo s cursor ->Yguy s ev l cursor bs tx msg fence first z.
Proof.
intros D boot Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Hp.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Yct s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb6 s x bs tx msg fence first).
{ refine(YgTw h x site args(fun u=>Yb6 s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(YiS u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygud input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YJv input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YCw h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFK s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).

pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvP Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.

exact(Ygpk input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header
(YeL s u y _ _ _ _ _ Pre(Ya1 u y _ _ _ _ _ eq_refl))R). }
destruct(Yi33 input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log
(fun h' mid H E Path=>YZN input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).

pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.

assert(cursor=hp)by(unfold Yo in Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
refine(Ygv2 s h x z l ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call Slot Prev _).
refine(YgTw h x site args(fun u=>Ygut s u ev l hp bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre.
refine(Yguu s u w ev l hp bs tx msg fence first Pre _ _).
+unfold YgR3,Yj;rewrite(f_equal fst Data:memory w=memory u);auto.
+intros owns Rt;refine(YiS u w bs tx msg fence first owns Rt Dm By _ _).
*intros name _;now rewrite(f_equal snd Data:globals w=globals u).
*intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path.
pose proof(YJv input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log
builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
destruct(YFK s mid ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as(Pub&Fields).
split;[exact(eq_trans Pub Slot)|].
intros data cap Data Size Small;rewrite(Fields l Slot)in Data,Size by(cbn;auto);now left.
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
refine(YiUb input ctxt initial k main hp start s h q argv u p ls0 rt0 val w root stack ev rec tail l
bs pl rows n bo arr tx log builder msg fence first a b lower D Log Ample Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq A C Ent R _ Ptr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ A)C Ent)as Into.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Path))as Cut;rewrite R in Cut;exact Cut.
Qed.
End QcVH.

Module QcVI.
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
Import QjA QbkY Qbkh Qbkk Qbkc Qef QHg Qb8 Qfb Qet QaJ QbY QbM Qaj QcL4 QaC QqH QjT Qrk QQ QbP Qab Qai QJ Qpu QcVH QeN QN QdF QG Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiUe input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 255)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
YfY s bs pl rows n bo arr tx log builder msg fence first ->
Ybg s ev msg ->YcB bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
Yvt s ev rec ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Yo s hp ->Yad s ev ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
YjH s bs tx msg fence first ev ->Yt6 s ->
Yguq s t bs tx msg fence first ev hp/\rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros D start U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal
(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b&
(_&_& (Startup&_&Access&_) &_) &
_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log O.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Ycc s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(YA,s))))by(rewrite Run;exact Time).
pose proof(proj1(O ev rec tail Chain))as Big.
split.
2:{ exact(proj1(Yi36 input ctxt s0 k YA s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Log Buf
(proj1(Yi1Q s ev rec tail l O Chain X))t Run)). }
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof X as(Live& (Packet&_) &_&Slot).
refine(Ygv0 s ev l hp bs tx msg fence first t Slot _).
refine(Ygv9 s ev rec l hp bs tx msg fence first YA s t lower
Ms(proj1 Live) (reached_root _ _)Fetch Fr Gap(YcD s ev rec Live)Slot Packet Cut _ Run).
intros h site name args x body ls ret v z Hit Eq Name At Here Pre En Call Bound.
change(List.In name(List.map strlit["warm_address";"is_account_alive";"get_account";"move_ether"] ++
[strlit "emit_transfer_log";strlit "htab_set"]))%list in Name.
apply in_app_or in Name as[Prefix|[<-|[<-|[]]]].
- exact(Ygv6 input ctxt s0 k YA s hp s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Site U P Ms(reached_root _ _)Fetch B Target Floor Order Cut Init Journal h site name args x body ls ret v z Hit Eq Prefix At Here En Call Bound Pre).
- exact(YiUc input ctxt s0 k YA hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Big Site U P Before After Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
- exact(YiUd input ctxt s0 k YA hp s s h site args x body ls ret v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Log Big Site U P Before After Ms(reached_root _ _)Fetch B Target Order Floor Cut Init Journal Hit Eq At Here En Call Bound Hp).
Qed.
End QcVI.

Module QcVJ.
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
Import list.
Import Qbg QbUd QbHk Qiz QyK Qe2 QY QT Q8J Qfb Qvz QZ Qap QaG QbU QFs QbNG Qh3 QaU QgF Qoo QT3 Qbq QpP QbNF Qkb Qsu QcJu Qyx QQ QbT Qe8 Qab Q3O QdW Qao QJ Qag QhT QN Qa2 QkM Qaz Qby QcJs Qam.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Definition YiUf(ev p:word 64):=
forall i,List.In i[64;72;96;192] ->p<>(ev+n2w i)%w.

Definition store_scratch {F}(s:state 64 F)ev rec l(x:state 64 F):=
qbb s ev rec x/\placeP x ev rec l/\
forall p,YlN ev rec p ->w2n rec<=w2n p ->YiUf ev p ->
cellP s ev rec p(memory s p) ->cellP x ev rec p(memory s p).

Lemma YiUg {F}(s x z:state 64 F)ev rec l:
YH ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x ->
qbb s ev rec z ->
(forall p,w2n rec<=w2n p ->YiUf ev p ->memory z p=memory x p) ->
store_scratch s ev rec l z.
Proof.
intros Fr Gap(_& (_&Bank&Handle) &Cells)Q Keep.
pose proof(proj1(proj1 Q))as St.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Symbol:forall i,List.In i[8;88;232] ->Yj z ev i=Yj x ev i).
{ intros i K;unfold Yj;apply Keep.
- rewrite Off by(cbn in K;intuition lia);cbn in K;intuition lia.
- intros j J Eq;apply(f_equal(@w2n 64))in Eq.
rewrite !Off in Eq by(cbn in K,J;intuition lia);cbn in K,J;intuition lia. }
split;[exact Q|];split.
- split;[exact St|];split.
+intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Bank base cap B C).
+rewrite Symbol by(cbn;auto);exact Handle.
- intros p Cl Hi Clear Init.
destruct(Cells p Cl Hi Clear Init)as(_&Away&Eq).
split;[exact St|split].
+intros base cap B C;rewrite Symbol in B,C by(cbn;auto);exact(Away base cap B C).
+exact(eq_trans(Keep p Hi Clear)Eq).
Qed.

Lemma YiUh {F}(s x z:state 64 F)ev rec l:
YH ev ->w2n rec+104<=w2n ev ->store_scratch s ev rec l x ->
(forall k,List.In k QFs.frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall p,w2n rec<=w2n p ->memory z p=memory x p) ->
store_scratch s ev rec l z.
Proof.
intros Fr Gap X Keys Words.
exact(YiUg s x z ev rec l Fr Gap X
(YBZ s x z ev rec Fr Gap Keys Words(proj1(proj1 X))(proj2(proj1 X)))
(fun p H _=>Words p H)).
Qed.

Lemma YiUi {F}(s t o:state 64 F)ev rec stmt r writers l:
Yj3 refund96(YFe writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
(forall site f args,writers f=true ->YN site f args ->
Yhx stmt s(store_scratch o ev rec l)site f args) ->
store_scratch o ev rec l s ->evaluate(stmt,s)=(r,t) ->YaW r ->store_scratch o ev rec l t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=store_scratch o ev rec l).
assert(Data:forall x y,Yy y=Yy x ->Q x ->Q y).
{ intros x y Eq(B&Pl&Cells).
split;[exact(Ypa o x y ev rec Eq B)|split;[exact(placeP_data x y ev rec l Eq Pl)|]].
intros p Cl Hi Clear Init;exact(cellP_data x y ev rec p _ Eq(Cells p Cl Hi Clear Init)). }
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(Data x y E)).

assert(Calls:forall site f args,YEy(YFe writers)f=true ->YN site f args ->Yhx stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply Ytg;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold YFe in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- apply Ytg;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
split;[exact(YVm stmt s o ev rec site f args M Fr Gap Se Here x b ls rt r0 z At Ix En Body Fl)|].
destruct Ptr as(Pl&Cells).
split;[exact(Y3w stmt s ev rec l M Fr Gap site f args Se Here x b ls rt r0 z At Pl En Body Fl)|].
intros p Cl Hi Clear Init.
exact(YB6 stmt s ev rec p _ M Fr Gap Cl site f args Se Here x b ls rt r0 z At(Cells p Cl Hi Clear Init)En Body Fl).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytg;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply Ytg;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
refine(YiUg o x z ev rec l Fr Gap(conj Ix Ptr) (YfzM stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)_).
intros addr _ Clear.
assert(Away:forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QT3.charge_lookup Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(YGl(set_locals ls(dec_clock x))z ev _ YbNy r0(proj1 Mx)Ev
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body _ Away).
- apply bool_decide_spec in Cr;subst f;apply Ytg;intros x b ls rt r0 z At(Ix&Ptr)En Body Fl.
refine(YiUg o x z ev rec l Fr Gap(conj Ix Ptr) (Yfz8 stmt s o ev rec site args M Fr Gap Here x b ls rt r0 z At Ix En Body Fl)_).
intros addr _ Clear.
assert(Away:forall i,List.In i[64;72;192] ->addr<>(ev+n2w i)%w)by(intros i I;apply Clear;cbn in I|-*;tauto).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct En as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QT3.YfZT Look)as ->.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
exact(YGl(set_locals ls(dec_clock x))z ev _[strlit "min"]r0(proj1 Mx)Ev
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body _ Away).
- exact(W site f args Wg Here). }

refine(YevO stmt s Q Data(fun p=>refund96 p||arithmetic_read_only(arithmetic_reader 5)p)_ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Data x z(Ydk _(YbQ 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold refund96 in Sp;destruct q;try discriminate Sp.
refine(YiUg o x z ev rec l Fr Gap Ix
(proj1(YhzD x z o ev rec _ _ r0(ev+n2w 112)%w(or_introl eq_refl)Sp Fr Gap(proj1 Ix)Body Fl))_).
intros addr _ Clear.
pose proof(proj1(proj1(proj1(proj1(proj1 Ix)))))as Ev.
lazymatch type of Body with evaluate(panLang.Store ?a ?e,x)=_=>
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as<- <-;cbn in Fl;contradiction)
end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev dst v Sp Ev A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbH _ _ _ _ _ _ A V Body))).
apply Clear;cbn in In|-*;tauto.
Qed.

Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiUj {F}(s h t:state 64 F)ev rec kb bs lower r l:
mapped h ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
YhzQ s h ev rec lower ->
store_scratch s ev rec l h ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->store_scratch s ev rec l t.
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
refine(YiUi h t s ev rec _ r YhzA l store_checked M Fr Gap _ Live Run _).
2:{ destruct r;[exact Good|contradiction]. }
intros site f args Ch Here.
unfold YhzA in Ch;apply orb_true_iff in Ch as[Ch|Ch].
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(W&Ptr)En Body Flow.
pose proof(YcD x ev rec(proj1(proj1 W)))as Floor.
destruct(YwS guestFn_op_sstore h x z site args b ls rt o kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
refine(YiUh s x z ev rec l Fr Gap(conj W Ptr)_ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit(N.le_trans _ _ _ Floor A)))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At(W&Ptr)En Body Flow.
pose proof(YcD x ev rec(proj1(proj1 W)))as Floor.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeH f=true)by(destruct Ch as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YKI)as ->.
pose proof(All _ _(Yac _ _ _ _ At))as K.
destruct(YLw(set_locals ls(dec_clock x))z v(YE bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)
as(G&_&_&_&Words&_).
refine(YiUh s x z ev rec l Fr Gap(conj W Ptr)_ _);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits(N.le_trans _ _ _ Floor A)))).
+pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(In:List.In f YgL5)by(unfold YgL5;cbn[List.map List.In];intuition congruence).
destruct(Frames site f args x b ls rt v z In At Here W En Body ltac:(lia))as(G&Words).
exact(YiUh s x z ev rec l Fr Gap(conj W Ptr)G Words).
Qed.
End QcVJ.

Module QcVK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QkP QbXq Qc7H QPb QT Qkv QNW QgA Qfb Qet QaJ QZ Qap QfN QbM Qaj QwN QEe QaU QgF Qsu QcJu QdH QQ QbT QbP QsJ Qab Qai QJ Qac Qag QcK2 QcKN QcPv QcK0 QcK1 QcVJ QUG QeN Qkm Qaa QN Qaq QG Qaz Qby Qru.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem YiUk input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 85)) ->
evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->
YH ev ->w2n rec+104<=w2n ev ->Ydb s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock t ->YwT lower s ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yad s ev ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->YeP s t bs tx msg fence first ->
Yhzl start lower s ev rec msg ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,Yev s p base len ->
forall watch,YB base len watch ->Yhzr s lower ev rec msg watch) ->
xinv ev rec tail l t/\Yeb s t ev rec/\
(forall p,Yec s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Memory Nest Buf C Move Tables Extra.
pose proof X as(St& (Act&_) &Place).
pose proof(Yhzd input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Yfr input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.
assert(Handler:forall h y r,reached YA s(Yh guestFn_op_sstore)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->
Yaf r ->store_scratch s ev rec l y).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->
FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(Yn _ _ _ _ _ _ At Here)as Path.
destruct(Ylp input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(YCv s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
refine(YiUj s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)_ Body Flow ltac:(lia)).
split;[exact(YgV s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l(f_equal(@Yy _)E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _(f_equal(@Yy _)E)Cell). }
destruct(YhzP s t ev rec Fetch Ms Fr Gap St Buf
(fun h At E _ _ y r Body Flow=>proj1(Handler h y r At E Body Flow))Run)as((_&Obs) &_).
pose proof(Yi11 s t ev rec l 85 _ _ sstore_route sstore_fn Fetch Ms Fr Gap
(fun h y r At E Body Flow=>proj1(proj2(Handler h y r At E Body Flow)))Run)as Post.
assert(Keep:forall p,Yec s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YEg s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
assert(Safe:YiUf ev addr).
{ intros i I Eq;apply(f_equal(@w2n 64))in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)
by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
rewrite Off in Eq by(cbn in I;intuition lia).
destruct(YyB s ev rec hp addr(YeK s ev rec Act)Fr Hp A)as[Low|[Mid|[->| ->]]];
rewrite ?Off in Eq by lia;cbn in I;intuition lia. }
refine(Yhz6 YA s s t ev rec 85 _ _ _ sstore_route sstore_fn
(reached_root _ _)Fetch Ms Fr Gap(YcD s ev rec St)Hand _ Run).
intros h y r At E Body Flow;exact(proj2(proj2(Handler h y r At E Body Flow))addr Clear Above Safe Live). }
assert(Heap:forall p r,List.In(p,r)((ev,rec)::tail) ->forall base len,Yev s p base len ->
forall addr,YB base len addr ->memory t addr=memory s addr).
{ intros p r Member base len Seg addr Cell.
refine(YiHG input ctxt s0 k s t ev rec tail lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Site Fetch Run Time St Buf Fr Gap L C Memory p r Member base len Seg addr Cell _).
refine(Yhzo input ctxt s0 k lower s ev rec msg addr D Site U P _
(Yhzs start s lower ev rec msg addr Tables(Extra p r Member base len Seg addr Cell))).
rewrite Run;exact Time. }
pose proof(YhZU s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcVK.

Module QcVL.
Import QrP QDI QiD QcJl Qas Qkb QcKQ QT Qao Qa2 QcK3 QcVG QcVI Qpu Qto Quq Qkz QnI QjZ Qid Qrk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import BBCopy Qef Qb6 QaJ Qbe QbY QaF QbM Qaj QbB Qa4 QQ QaL QbP Qab Qai QJ Qac QcKB Qkt Qiv Qso Qe4 QcKc QqW QcVK QcK2 Qmh QcKe Qs6 Qj1 QkC QcPs QcKu QeN Qkm QaR QN Qaq QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiUl input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->YqB start lower ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<=clock x ->Live x ->forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\Yi4 head msg owns) ->
YiHI start head lower bs tx msg fence first(payment_history Live head)pl rows n bo arr log builder ->
let Aux:=fun x=>Ynr bs tx msg fence first x/\YoI head bs msg x in
YiLR start head lower bs tx msg fence first Live Aux.
Proof.
intros D start U P At Sites RootAt Heap Edges Aux x y j Past On Run Next Lx H Ly Cut W Bank Full Floor Own Res Logs
(Keys&Targets)pc u b a Pc Site Fetch Other Body End Here Bound NC EndFull No Writer Move Copy root stack ev rec tail l Nest Chain X Buf Order.
pose proof(history_next Live head x y H Past On Run Lx(fun _=>Ly))as Hy.
assert(Test:YiH9 a b).
{ split;[split;[exact No|unfold Yi0V;tauto]|exact Writer]. }
pose proof(Edges x y j Past On Run Next(conj Lx H)(conj Ly Hy)Cut W Bank Keys Targets
pc u b(conj NC(conj Pc EndFull))Here Fetch Test Body ev rec tail Chain)as StoreCalls.
pose proof(YBg(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\Yd8(dec_clock x)))by(intros[I _];contradiction).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Entry.
assert(TimeX:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia).
destruct(RootAt x Past On TimeX Lx a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x Lx)as(owns&RuntimeAtX&RootQuery).
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail Chain Keys Saved).
- refine(Yt7 head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(Yt8 head bs msg x ev rec tail Targets Chain Missing). }
pose proof ActWarm as(e&r&aa&ak&_&_&_&L).
pose proof L as((E&R&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof(proj1(proj1 X))as(_&R0&_).
rewrite R0 in R;injection R as<-.
assert(Eq:Yl a=Yl x)by reflexivity.
assert(C:Ycp a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(region&Rt&All).
exists region;split;[exact(Ya1 x a bs tx msg fence first Eq region Rt)|].
intros p rr I base len Item;apply(All p rr I base len).
change(Yev(Yl x)p base len);rewrite<-Eq;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Eq;exact Buf).

split.
2:{ intro Byte.
pose proof(proj1(proj2(proj2 Sites)))as Destruct.
pose proof(Destruct head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch Byte ev rec Entry Fr Gap)as Fields255.
assert(Fa:eval a Yaq=Some(ValWord(n2w 255)))by(rewrite Fetch;unfold w2w;now rewrite Byte).
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as CallLayout.
pose proof(YpS bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YVJ x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Entry)
as(_&Links&W1&W2).
pose proof Tables as(hp&_&_&_&Ptr&_).
assert(Ca:YaK a ev rec tail).
{ destruct Chain as(Ev&Cur&Ch);exact(conj Ev(conj Cur(Yip x a ev rec _ eq_refl Ch))). }
destruct(YiUe input ctxt s0 k a u ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp
D U P Site Fa Body Bound CallLayout Links(YfT bs tx msg fence first x a ev eq_refl Target)
Jname Fields255 LeftJ RightJ Ca Nest X Ptr Ba C
(Ysy x a bs tx msg fence first ev Eq(Logs ev rec tail Chain ev rec(or_introl eq_refl)))
(YEm x a Eq Order))as(Headers&J).
refine(YiUa start x a u y root stack ev rec tail l bs tx msg fence first hp Eq End _
Chain Nest Full Floor Own Order X Ptr Move Headers J).
pose proof(evaluate_clock _ _ _ _ Run)as Tk;change(clock y<=clock x-1)in Tk;lia. }
intro WriteOp.
destruct(StoreCalls WriteOp)as(Source&Protect).
pose proof(Protect C)as Clear.
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Sites))))))as Writes.
pose proof(Writes head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body EndFull Fetch WriteOp ev rec Entry Fr Gap)as Cells.
assert(Fa:eval a Yaq=Some(ValWord(n2w 85)))by(rewrite Fetch;unfold w2w;now rewrite WriteOp).
pose proof(Yi2C input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive
(YfT bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)
FloorR LeftJ RightJ
(Yi2d input ctxt s0 k lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks
(YfT bs tx msg fence first x a ev eq_refl Target)U P(path_mapped _ _ _ _ M Site)
Jname ltac:(rewrite Body;exact Bound)Source))as Duties.

refine(YiUk input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fa Body X Fr Gap(proj2 L)U P Bound Cells Nest Ba C Move
(Yi22 input ctxt s0 k lower a ev rec msg D Site U P ltac:(rewrite Body;exact Bound)
(path_mapped _ _ _ _ M Site) (Yi2B start lower a ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))Duties))
_).
intros p r I base len Rel watch Cell.
refine(Yhzw a lower ev rec msg watch
(Yhzu input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first((ev,rec)::tail)
D Site ActWarm(proj1 Source)C Clear p r I base len Rel watch Cell)
_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH)site args x' body ls rt v z Lex Call Q En Run' Time')watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard C p r I base len Rel)as Away.
destruct C as(owns0&RT&Above).
destruct(Above p r I base len Rel)as(Own0&High).
exists(Y8F base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(Yd0 a bs tx msg fence first owns0 _ _ RT).
intros b0 n0(-> & ->);exact Own0.
- refine(conj(conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(YcN x' (set_locals ls(dec_clock x'))bs pl rows n bo arr tx prior log kb address builder msg fence first lo items
LeftJ RightJ eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(YfT bs tx msg fence first x a ev eq_refl Target)as Ta.
destruct(Yi28 input ctxt s0 k a h ev bs pl rows n bo arr tx log builder msg fence first
D Site AtH EqH(proj1(proj1 Entry))ActWarm IxLive Ta(proj1 Source))
as(_&kb&cm&target&_&_&Kb&_&_&PtrH&CellH&_).
exact(proj2(Yi2c input ctxt s0 k lower a ev bs pl rows n bo arr tx log builder msg fence first(write_guard a bs tx msg fence first((ev,rec)::tail))
D Site(proj1(proj1 Entry))ActWarm IxLive CallerLinks Ta U P ltac:(rewrite Body;exact Bound)
(path_mapped _ _ _ _ M Site)Jname Source
h AtH EqH kb cm target Kb PtrH CellH site(strlit "get_storage")args x' body ls rt v z
(or_intror(or_intror eq_refl))Lex Call En Run' Time')eq_refl watch).
Qed.
End QcVL.

Module QcVM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid QGb Qb6 QaJ Qbe QbY QaF QbM QbB Qa4 Qai QJ Qac Qfy QcKx QcKP QqW QcKO QeN Qkm QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiUm input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<=clock x ->Live x ->
forall a,Yl a=Yl x ->
YlU bs pl rows n bo arr tx log builder msg fence first a) ->
Yi17 start head lower bs pl rows n bo arr tx log builder msg fence first Live ->
YiLP start head lower bs tx msg fence first Live(fun v=>v=84).
Proof.
intros D start U P Tables LoadAt x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(e&r&aa&ak&Fr&_&Gap&L).
pose proof L as((E&R&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.

pose proof(proj1(proj1 X))as(_&R0&_).
rewrite R0 in R;injection R as<-.
unfold w2w in Fetch;change(w2n op=84)in Byte;rewrite Byte in Fetch.
assert(C:Ycp a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya1 x a bs tx msg fence first Eq owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yev(Yl x)p b len);rewrite<-Eq;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Eq;exact Buf).

destruct(LoadAt x Prefix On TimeX LiveX a u Eq Site Fetch Run Time ev rec tail Chain C)as(Owner&Apart).
destruct(Yi2j input ctxt s0 k a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D Site(proj2 L)Owner)as(Head&Recipient).
refine(Yi14 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak
D Site Fetch Run X Fr Gap(proj2 L)U P Time Head Nest Ba C Move _).
refine(Yi16 input ctxt s0 k lower a ev rec tail bs pl rows n bo arr tx log builder msg fence first aa ak
D Site U P _(proj1 X)Fr(proj2 L)_ Recipient C Apart).
- rewrite Run;exact Time.
- intros kb K.
destruct(YmF input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site Owner K)
as(_&ws&item&_&Work&_&_&_&Pre&Sep).
exists ws,item;exact(conj Work(conj Sep(YcK a(Yl a)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre))).
Qed.
End QcVM.

Module QcVN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QwH Qeo Qbg Qxf QbHk QbSP QbHn QbHm QJs QbBf QT Qj8 Qfb Qb3 FirstDirectRows QGW QAT QGa QaJ QZ Qap QFs QaC QaU QtZ Qoo QQ Qa8 QCY Qbm QhT QaI QN Qa2 Qaz Qu5 Qby Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

 
Lemma YiUn {F}(h x z:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->
Ydw h x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
Ydw h z ev rec.
Proof.
intros Fr Gap(Live&Obs)Keys Words.
pose proof(YcD x ev rec Live)as Lo.
split;[exact(YJf x z ev rec Fr Gap Keys(fun a A=>Words a(N.le_trans _ _ _ Lo A))Live)|].
intros a A;rewrite Words;[exact(Obs a A)|].
pose proof(YcD x ev rec Live)as Floor.
destruct A as[[(off&Small& ->)|Hi]_];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Theorem YiUo {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
Yay h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
Ydw h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YfJd(Yh guestFn_op_tstore)h(fun x=>Ydw h x ev rec)
(fun x y H _ _ W=>Yrf h x y ev rec H W)YKl _ M tstore_checked r t
(conj Live(fun _ _=>eq_refl))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKl in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzb f=true \/f=strlit "charge_gas").
{ unfold YtO in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytg;intros x b ls rt o z At Bank En Body Flow.
exact(Yj7 _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(YbQ 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(Yrf h x z ev rec D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(YwS guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YiUn h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(YiUn h x z ev rec Fr Gap W).
+exact(YfiL x z args b ls rt o(Yc2 _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(YfiP h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.

Theorem YiUp {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
eval s Yaq=Some(ValWord(n2w 93)) ->
evaluate(YA,s)=(None,t) ->
Ydw s t ev rec.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&_).
change(w2n Yz)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
set(h:=set_locals FEMPTY(dec_clock(Ya0 s(n2w 93)))).
pose proof(YhH s h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
pose proof(YRQ h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first ev kb
(YRR h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(Action:forall z r,evaluate(dispatcher,Ya0 s(n2w 93))=(r,z) ->Yaf r ->
Ydw s z ev rec).
{ intros z r Step Good.
refine(YyN(Ya0 s(n2w 93))z _ _ _
(fun x=>Ydw s x ev rec)r tstore_route
(Yxk _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq B;exact(Yrf s x y ev rec Eq B).
- intros y o Body Flow.
exact(YiUo h y bs pl rows n bo arr tx log builder msg fence first ev rec kb o
Ms Ready(proj1(proj1 Live))Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
exact(Y5a s t ev rec _ Fetch Ms Fr Gap Action Run).
Qed.
End QcVN.

Module QcVO.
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
Import QkP QbXq Qc7H Qc7G Qkv QgA Qfb Qb3 Qet QGW QAT QGa QaJ Qap QbM Qaj QwN QEe QaC QgF QQ QbP Qbm QsJ Qab QJ Qgr Qag QUG QcVN QeN Qkm QaI QN Qaq QG Qae.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

 
Theorem YiUq input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 93)) ->
evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->
YH ev ->w2n rec+104<=w2n ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
nested_frames root stack((ev,rec)::tail) ->Yad s ev ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->YeP s t bs tx msg fence first ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,Yev s p b len ->
forall x,YB b len x ->memory t x=memory s x) ->
xinv ev rec tail l t/\Yeb s t ev rec/\
(forall p,Yec s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move Heap.
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&Hp&_&Lim&BFit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Ylp input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YcD s ev rec St)as Low.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
destruct(YhZT s t ev rec l bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap(conj(conj St Place)Buf)R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(Post&_).
destruct(YiUp s t ev rec bs pl rows n bo arr tx log builder msg fence first kb
Ms Fr Gap St R Key LoK Hi Before After J Cap Sk Order Fetch Run)as(_&Obs).
assert(Keep:forall p,Yec s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YEg s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
refine(YVg _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
change(w2n Yz)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycl s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YRQ h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first ev kb
(YRR h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:Yay h ev rec)by exact(Yer s h ev rec(f_equal(@Yy _)E)St).
rewrite<-(f_equal(@memory _ _)E:memory h=memory s).
refine(Yhz7 h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yy _)E)Live).
- now left. }
pose proof(YhZU s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp
X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcVO.

Module QcVP.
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
Import QaA QgG QbJ Qbg QaB Qb6 QbHl QbEg QdZ QT Q1X QtB QbHL QdI FirstDirectRows QIz QrX Qvz QAT Qap Qmy Qh3 QaC QaU QQ Qa8 Qe8 Qaw Qu1 QdW QE9 QiA Qao QJ Qac QcJg QaI QaR QN Qaq QvN Qa2 Qaz Qby QaQ Qad Qay Qamn Qae.
Import Qzw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Local Example journal_parameters:
sget(QiA.params(strlit "jset"))(strlit "key")=Some One/\
sget(QiA.params(strlit "jset"))(strlit "value")=Some One/\
sget(QiA.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma packet_word_frame {F}(x y:state 64 F)bs tx log msg fence first addr:
Yl y=Yl x ->journal_word x bs tx log msg fence first addr ->journal_word y bs tx log msg fence first addr.
Proof.
intros Eq(owns&b&n&R&Rest).
exists owns,b,n;exact(conj(Ya1 x y bs tx msg fence first Eq owns R)Rest).
Qed.

Theorem owner_jcall_packet {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:
YeXZ u args bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run Item.
destruct(YeXU u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(QvN.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(YhH u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QIz.YeXW)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(packet_jset _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr
Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QIz.YeXX)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(packet_jdel _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr
Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run(packet_word_frame u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem transient_journal_packet {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:
mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
sok(params(strlit "set_transient_storage"))e ->
lreach(Yh guestFn_set_transient_storage)e q u ->YN q g args ->g=strlit "jset" \/g=strlit "jdel" ->
QJ.entry_call u g args b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yaf r ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(YeXb e u q g args bs pl rows n bo arr tx log builder msg fence first
M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeH g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcF u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)
as(ret& ->).
exact(owner_jcall_packet u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr
Owner Before After Kind Enter Run Item).
Qed.
Definition journal_tail_packet {F}(e:state 64 F)bs tx log msg fence first addr:=
forall u t g args ret,
lreach Yz4 e(panLang.Call(Some(None,None))g args)u ->
g=strlit "jset" \/g=strlit "jdel" ->
evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
journal_word u bs tx log msg fence first addr ->memory t addr=memory u addr.

Lemma transient_packet_tail {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
sok(params(strlit "set_transient_storage"))e ->journal_tail_packet e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbC _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y2u _ _ _ _ _ Call))). }
exact(transient_journal_packet e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr
M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I Item).
Qed.

Theorem transient_packet_word {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:
mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(Yz4,e)=(Some(panSem.Return ret),t) ->
journal_word e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(transient_packet_tail e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
destruct Item as(owns&base&len&Rt&O&High&Cell).
pose proof Rt as(hh&_&_&_&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bnd).
assert(E:hh=h)by(unfold Yo in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n(YE bs)+52<=w2n a/\w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold YB in Cell;destruct High as[H|[H _]];destruct Order;lia. }
assert(Past:w2n(YE bs)+52<=w2n a)by(destruct Order;lia).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite YEN in Hi;lia).
cbn[Yz4 Yh guestFn_set_transient_storage body]in Run.
destruct(Ywr Yz4 e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh3.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXa)as ->.
destruct(Yjp(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Ywr _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbQ 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror Past)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&Be2&_).
pose proof(Yqu e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k).
assert(R2:Y7 x2 bs tx msg fence first wide).
{ refine(YfgJ e x2 bs tx msg fence first wide Both _(proj1 Order)(proj2 Order)_ _ _ _).
- right;left;apply QgG.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:journal_word x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite<-Same.
destruct(YfiN _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(Ywr _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdT(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(Y8r _ _ _ _ E5)as(_&G5&_&Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnF in D.
injection D as<-;injection E as<-;apply YeN3;[lia|].
change(w2n h+8*4<dimword 64);rewrite YEN in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4' &_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:Y7 x5 bs tx msg fence first wide).
{ refine(YFz x2 x5 bs tx msg fence first h(Yab h(n2w 32))wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold Yo;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:journal_word x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest Item5)(Keep a(proj2 Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem tstore_site_packet {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yaf r ->
journal_word y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(YeXj h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Yc2 _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(QvN.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXk)as ->.
exact(transient_packet_word _ t bs pl rows n bo arr tx log builder msg fence first ret addr
Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run(packet_word_frame y(set_locals ls(dec_clock y))bs tx log msg fence first addr eq_refl Item)).
Qed.
End QcVP.

Module QcVQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QbEu QT Qzu QAT QZ Qap QlI QQ QjV Qao QJ QcJg Qjh QN Qa2 Qad Qzw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import lemmas.

Theorem tstore_packet_entry {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->
QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->
w2n kb+32<=w2n bs ->journal_word h bs tx log msg fence first addr ->
journal_word y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit(owns&base&len&R&Item&Floor&Cell).
pose proof(proj1 M)as C;pose proof(Ytu ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->YEv ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S&_)Q;subst a;rewrite Yq in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[Yh guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[YN]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply YeD in L;destruct L as[[E0 _]|[L|(x1&E1&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1&G1&D1&B1&C1&_).
assert(C1':code x1=Yi)by(rewrite C1;exact C).
apply YgU in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Run2&_&_&L)];[nc E0 Hc|].
destruct(YeXg x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2&D2&B2&C2&M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=Yi)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply YgU in L;destruct L as[[E0 _]|(b3&ls3&rt3&v3&z3&En3&Run3&_&_&L)];[nc E0 Hc|].
destruct(YeXg x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3&D3&B3&C3&M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=Yi)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply YeD in L;destruct L as[[E0 _]|[L|(x4&E4&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeXe x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4&D4&B4&C4&L4&M4).
assert(Cx4:code x4=Yi)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply YlP in L;destruct L as[[E0 _]|(v5&Ev5&_&L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply YeD in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeXi x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6&D6&B6&C6&L6&M6).
assert(Cx6:code x6=Yi)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply YlP in L;destruct L as[[E0 _]|(v7&_&_&L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply YeD in L;destruct L as[[E0 _]|[L|(x8&_&L)]];[nc E0 Hc| |exfalso;refine(YmZ _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
refine(Yfb9 h x7 bs tx msg fence first owns _(w2n bs)R Tables Prefix(N.le_refl _)_ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top&_&_&_&H&_&Cap&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:YEv ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite(M6 a(proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a(Off 64 a ltac:(lia)Side)(Off 184 a ltac:(lia)Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia)Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia)Side)).
rewrite M1;reflexivity.
Qed.
End QcVQ.

Module QcVR.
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
Import Qeo Qbg QkP Qxf QbMw QbHk QbHn QbHm QT Qkv Qd3 QgA Qfb Qb3 Qet QGW QAT QGa QaJ Qap QFs QbM Qaj QwN QEe QaC QaU QgF Qoo QQ Qa8 QbP QCY Qbm QsJ Qab QJ Qgr Qag QcJg QcVO QS8 QUG QcVP QcVQ QhT QeN QaI QN Qaq Qa2 QG QkM Qaz Qby Qae.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Theorem transient_packet_body {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
scratchStart<=w2n rec ->Yay h ev rec ->
evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
w2n kb+32<=w2n bs ->
YlN ev rec addr ->cellP h ev rec addr(memory h addr) ->
journal_word h bs tx log msg fence first addr ->
cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp&_&_&_&_&_&_&BT&TF&FM&Top&FitM&_).
assert(Bounds:w2n bs<=w2n addr/\w2n addr+8<=scratchStart).
{ destruct Mode as(owns&base&len& (top&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold YB in Cell;destruct High as[H|[H _]];destruct Order;lia. }
destruct Bounds as(AfterMsg&LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(Y0G(Yh guestFn_op_tstore)h P Move YKl _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKl in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzb f=true \/f=strlit "charge_gas").
{ unfold YtO in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytg;intros x b ls rt o z At Current En Body Flow.
exact(YB6 _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbQ 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(YwS guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YJf x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(YWZ z ev rec _ _ LowWord Stack
(eq_trans(Words addr(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(YfiP h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YJf x z ev rec Fr Gap
(YfiL x z args b ls rt o(Yc2 _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
exact(YWZ z ev rec _ _ LowWord Stack
(eq_trans(tstore_site_packet h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow
(tstore_packet_entry h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem transient_packet_observe input ctxt s0 k(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 93)) ->
evaluate(YA,s)=(None,t) ->Yay s ev rec ->
YH ev ->w2n rec+104<=w2n ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
journal_word s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros D start Site Fetch Run St Fr Gap R Before After J Cap Mode.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof R as(hp&old&fresh&warm&_&_&Lim&BFit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(Ylp input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&Sk).
rewrite Bs in B;injection B as<-.
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BFit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YcD s ev rec St)as Low.
assert(Cells:YlN ev rec addr/\YeC ev rec addr/\cellP s ev rec addr(memory s addr)).
{ apply YT9;[exact Fr|exact Gap|exact St|].
destruct Mode as(owns&base&len& (top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Bound;unfold YB in Cell;lia. }
destruct Cells as(Clear&Hand&Live).
refine(YVg _ start s t ev rec 93 _ ltac:(cbn;tauto)Site Fetch Ms Fr Gap Low Hand _ Run).
intros h y r Hit E Body Flow.
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
assert(Hi:w2n kb+128<=w2n bs)by exact Space.
change(w2n Yz)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
pose proof(Ycl s h _ _ _ _ _ _ _ _ _ _ _ _ E R)as Rh.
pose proof(YRQ h bs pl rows n bo arr tx log builder msg fence first kb LoK Hi)as Apart.
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first ev kb
(YRR h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(G:globals h=globals s)by exact(f_equal(@globals _ _)E).
assert(Hst:Yay h ev rec)by exact(Yer s h ev rec(f_equal(@Yy _)E)St).
rewrite<-(f_equal(@memory _ _)E:memory h=memory s).
refine(transient_packet_body h y bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr
(path_mapped _ _ _ _ M Hit)Ready(proj1(proj1 Hst))Fr Gap _ Fit Before After _ _ _ Order Low Hst Body Flow ltac:(lia)Clear _ _);try now rewrite G.
- rewrite(f_equal(@memory _ _)E:memory h=memory s);exact(cellP_data s h ev rec addr _(f_equal(@Yy _)E)Live).
- exact(packet_word_frame s h bs tx log msg fence first addr E Mode).
Qed.
Theorem YiUr input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 93)) ->
evaluate(YA,s)=(None,t) ->xinv ev rec tail l s ->
YH ev ->w2n rec+104<=w2n ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
nested_frames root stack((ev,rec)::tail) ->Yad s ev ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->YeP s t bs tx msg fence first ->
xinv ev rec tail l t/\Yeb s t ev rec/\
(forall p,Yec s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move.
refine(YiUq input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l
D Site Fetch Run X Fr Gap R Before After J Cap Nest Buf C Move _).
intros p r I b len Dseg addr Cell.
destruct C as(owns&Rt&All).
destruct(All p r I b len Dseg)as(O&Floor).
refine(transient_packet_observe input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first addr
D Site Fetch Run(proj1 X)Fr Gap R Before After J Cap _).
exists owns,b,len;exact(conj Rt(conj O(conj(or_introl Floor)Cell))).
Qed.
End QcVR.

Module QcVS.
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

Import QMM QbXq QbSK QT Qd3 QgA Qfb Qet QaJ QbM QaU QgF QqH QQ QbT QbP QsJ QJ Qac QUG Qaa QN QGL QkM Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Theorem YiUs {F} main(start a u:state 64 F)lower root stack ev rec tail l op bs tx msg fence first hp:
List.In op YAT ->reached main start YA a ->
eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yo a hp ->w2n hp<=scratchStart ->
(forall h y r,reached main start(Yh(YtW op))h ->
reached YA a(Yh(YtW op))h ->
Yl h=Yl a ->evaluate(Yh(YtW op),h)=(r,y) ->
Yaf r ->lower<=clock y ->
(rj_inv h ev rec tail l bs tx msg fence first y/\Yad y ev) /\
forall p,Yec a ev p ->scratchStart<=w2n p ->YlN ev rec p ->YeC ev rec p ->YLE ev p ->
w2n rec<=w2n p ->cellP a ev rec p(memory a p) ->cellP y ev rec p(memory a p)) ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
xinv ev rec tail l u/\Yeb a u ev rec/\
(forall p,Yec a ev p ->scratchStart<=w2n p ->memory u p=memory a p).
Proof.
intros Byte Site Fetch M Nest X Hp Hi Body Run Low.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcD a ev rec(proj1 X))as Floor.
assert(Post:forall h y r,reached YA a(Yh(YtW op))h ->
Yl h=Yl a ->evaluate(Yh(YtW op),h)=(r,y) ->Yaf r ->
(rj_inv h ev rec tail l bs tx msg fence first y/\Yad y ev) /\
forall p,Yec a ev p ->scratchStart<=w2n p ->YlN ev rec p ->YeC ev rec p ->YLE ev p ->
w2n rec<=w2n p ->cellP a ev rec p(memory a p) ->cellP y ev rec p(memory a p)).
{ intros h y r Path Eq Eval Good.
exact(Body h y r(Yn _ _ _ _ _ _ Site Path)Path Eq Eval Good
(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Path Run Eval))). }
destruct(YgFb YA a a u root stack ev rec tail l op bs tx msg fence first
Byte(reached_root _ _)Fetch M Nest
(fun h y r Path Eq Eval Good=>proj1(Post h y r Path Eq Eval Good))Run)as((Xu&_&Obs) &_).
split;[exact Xu|split;[exact Obs|]].
intros p Own High.
destruct(YEg a root stack ev rec tail l hp Nest X Hp Hi p Own High)as(C&H&U&L&Cell).
exact(YVg YA a a u ev rec op p Byte(reached_root _ _)Fetch M Fr Gap Floor H
(fun h y r Path Eq Eval Good=>proj2(Post h y r Path Eq Eval Good)p Own High C H U L Cell)Run).
Qed.
End QcVS.

Module QcVT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QjA QbY4 QbSC QgA Qfb QVE Qet Qan QaJ QbM Qaj QgF Q3y QOl QcNU QdH QQ Qa8 QbP Qbm Qfv QsJ Qab Qai QJ Qac Qag QcVS QeN QN QGL QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.

Theorem YiUt input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Ycp s bs tx msg fence first((ev,rec)::tail) ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Yad s ev ->eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
xinv ev rec tail l t/\Yeb s t ev rec/\
(forall p,Yec s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Kind At U V Floor Order N X0 R0 Ix L Buf Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcD s ev rec St)as Lo.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&_).
assert(Byte:List.In op YAT)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
refine(YiUs _ start s t lower root stack ev rec tail l op bs tx msg fence first hp
Byte At Fetch Ms N X0 Hp Lim _ Call Time).
intros h y r Visit Site Eq Run Good Ty.
destruct(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
split.
- split.
+destruct Kind as[->|[->| ->]].
*exact(Yfg3 input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(Yfg2 input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(YfgY input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Visit Bh Floor U V Run Good Ty).
+assert(BufH:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(Light:Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj(conj Fr Gap)(conj(conj(conj(proj1 X)(fun _ _=>eq_refl))BufH)(conj LF Ih))).
destruct Kind as[->|[->| ->]].
*exact(proj2(proj1(YiB4 input ctxt s0 k _ YCl h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)Visit Light U V Run Good Ty))).
*exact(proj2(proj1(YiB4 input ctxt s0 k _ QjA.hash_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)Visit Light U V Run Good Ty))).
*destruct size_checks as(Ct&Cc&Ka&Kc).
exact(proj2(proj1(YiB7 input ctxt s0 k _ YBo size_tail h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b D
op_extcodesize_shape Ct Cc Ka Kc Order Visit Light Floor U V Run Good Ty))).
- intros addr _ _ Cls Hand Unt Rx Live.
pose proof(cellP_data s h ev rec addr(memory s addr)(f_equal(@Yy _)Eq)Live)as Ch.
destruct Kind as[->|[->| ->]].
+destruct YyA as(Cc&Ka&Kc).
exact(YgT0 false input ctxt s0 k _ Yj1 YCl h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_balance_shape(proj1 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
+destruct YyA as(Cc&Ka&Kc).
exact(YgT0 false input ctxt s0 k _ Yj1 QjA.hash_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodehash_shape(proj2 account_tails_checked)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
+destruct(proj2 size_checks)as(Cc&Ka&Kc).
exact(YgT0 true input ctxt s0 k _ YBo size_tail h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr _
D op_extcodesize_shape(proj1 size_checks)Cc Ka Kc(fun _=>Order)Visit Bh Floor U V Run Good Ty Cls Unt Rx Lo Ch).
Qed.
End QcVT.

Module QcVU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QbY4 QZq QCx Q8s QbVf Qo2 Qpm Qe2 QY QT Qng QbHW QZ QbM QaU QgF Qbq QqH QQ QbP QeF Qab Qao QJ Qbw Qag QN QkE Qd8 Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first addr:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Hypothesis Clear:Yex ev rec addr.
Definition copy_end_inv(x:state 64 F):=
rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\cellP x ev rec addr(memory h addr).

Lemma buffer_end(x z:state 64 F)args p ls rt r:
panSem.code x=Yi ->copy_end_inv x ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->copy_end_inv z.
Proof.
intros Cy(J&Buf&Cell)Span En Body Flow.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yke _(YjP 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPp x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(YeV x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yfh3 x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(YiL x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yj;apply High;unfold YmJ in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(YNt x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Cell(proj1(proj1 Jz))High).
Qed.

Lemma copy_end(x z:state 64 F)r:
mapped x ->copy_end_inv x ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->
Yad u ev ->copy_span u ev args) ->
evaluate(YzO,x)=(r,z) ->Yaf r ->copy_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_inv).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&K);exact(conj(YTE h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(Yen s t ev E Fp)(cellP_data s t ev rec addr _ E K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yef Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcE copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(buffer_end u y args p ls rt o(proj1(path_mapped _ _ _ _ M At))
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(Yup copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkM _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I&Buf&K).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yef(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(Ytc y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ysl copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Y1v copy_pc y z ev rec 3 r addr _ CheckPC My Fr Gap(proj1 Clear)K R Lf).
Qed.
End Window.
End QcVU.

Module QcVV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjA QbY4 QZq QbZq QbHV QbSD QbSI QbSJ QCx Q8s QbY3 Qar QY QT QU Qke Qnk Qh2 QVE Qan QZ QbM Qaj QaU QgF QqH Qkb Q7t QQ QbT Qa8 QbP Qab Qai Qao QJ Qag QcVU Qbo Qaa QN QG Qd8 Qam Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YiUu input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start fb h ->Yd8 h ->Yaj bs tx ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yex ev rec addr ->scratchStart<=w2n rec ->cellP h ev rec addr(memory h addr) ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
rj_inv h ev rec tail l bs tx msg fence first t/\cellP t ev rec addr(memory h addr).
Proof.
intros D start fb Root Ready Order Buf Bh Sponge U P Clear Lo Cell Run Good Low.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YgWB input ctxt s0 k YxD h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr
D Root Buf Bh U P Clear Lo Cell Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(conj(proj1(proj2(proj1 Done)))(proj2(proj2 Done))). }
unfold YxD in S,Rx.
destruct(YkM _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y87 x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBx x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc1 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgNj start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr
C Hit M Bx Bf Ba Ent Eval Clear WatchX)as WatchY.
destruct(Y4P start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Yf6 h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaL in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yen y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh0 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(Yn _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(YfgT input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgSy input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi3F input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YzL fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(watch_frame h y en _ _ _ _ _ _ _ _ Frame WatchY)as WatchEn.
pose proof(YNt en z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear))) (proj2 WatchEn)
(proj1(proj1 Jz))HighZ)as Cz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YN site(strlit "buffer_read")args ->
Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y6N h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl
(Y8g h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(copy_end h root stack ev rec tail l bs tx msg fence first addr N Clear u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(Yji z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz Cz))
Span Tail Good)as(Last&_&Field).
exact(conj(Yji fin t h root stack ev rec tail l bs tx msg fence first N(eq_trans F Ft)Last)
(cellP_data fin t ev rec addr _(f_equal(@Yy _) (eq_trans F Ft))Field)).
Qed.
End QcVV.

Module QcVW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import BBCopy QjA QbSI QbSJ QbXq QPb QgA Qfb Qet Qan QaJ QZ QfN QaF QbM Qaj QgF QqH QOl QcNd QcNe QdH QQ Qa8 QbP Qbm Qfv QsJ Qab Qai QJ Qac Qag QcVV QcNX QcVS QeN QN QGL QG Qd8.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.

Theorem YiUv input ctxt s0 k s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yd8 s ->
reached QG.entry_call start YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Ycp s bs tx msg fence first((ev,rec)::tail) ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Yad s ev ->eval s Yaq=Some(ValWord(n2w 60)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
xinv ev rec tail l t/\Yeb s t ev rec/\
(forall p,Yec s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start Ready At U V Floor Order N X0 R0 Ix L Buf Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcD s ev rec St)as Lo.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&_).
assert(Byte:List.In 60 YAT)by(cbn;auto 8).
refine(YiUs _ start s t lower root stack ev rec tail l 60 bs tx msg fence first hp
Byte At Fetch Ms N X0 Hp Lim _ Call Time).
intros h y r Visit Site Eq Run Good Ty.
destruct(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
assert(BufH:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(Rh:Yd8 h).
{ intros child A;change(Yyf(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YF(Yl s)child);rewrite<-Eq;exact A. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i K;apply Yq;pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
change(dimword 64)with 18446744073709551616;lia. }
pose proof(proj1(proj1(proj2 X0)))as Full.
assert(Keep:forall p,Yec s ev p ->scratchStart<=w2n p ->
rj_inv h ev rec tail l bs tx msg fence first y/\cellP y ev rec p(memory s p)).
{ intros p Own High.
destruct(YEg s root stack ev rec tail l hp N X0 Hp Lim p Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:p<>(ev+n2w 32)%w/\p<>(ev+n2w 40)%w).
{ destruct(YyB s ev rec hp p(YeK s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Lim;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
rewrite<-(f_equal(@memory _ _)Eq:memory h=memory s).
refine(YiUu input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b p
D Visit Rh Order BufH Bh Floor U V(conj Cls(conj Unt(conj Rx Skip)))Lo _ Run Good Ty).
rewrite(f_equal(@memory _ _)Eq:memory h=memory s);exact(cellP_data s h ev rec p _(f_equal(@Yy _)Eq)Cell). }
split;[split|intros p Own High _ _ _ _ _;exact(proj2(Keep p Own High))].
- refine(proj1(Keep(ev+n2w 88)%w _ _)).
+destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
left;exists tab;split;[exact Name|now left].
+rewrite Off by lia;lia.
- assert(Light:Ynx h ev rec bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj(conj Fr Gap)(conj(conj(conj(proj1 X)(fun _ _=>eq_refl))BufH)(conj LF Ih))).
assert(Watch:YiBJ ev msg ev 112)by(left;auto).
destruct(YiBU input ctxt s0 k h y r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b ev 112 Watch
D Visit Order Light Floor U V Run Good Ty)as[Done|(Warm&Code&x&last&Path&Mx&Jx&Ptr&Tail&Frame)].
+exact(proj2(proj1 Done)).
+pose proof(path_mapped _ _ _ _ M Visit)as Mh.
destruct(YiBW x last h ev rec r msg ev 112 Watch Mx Fr Gap Jx Ptr
(Y6N s ev rec Ms Fr Gap St Buf Ready h Eq(Y8g h ev(proj1 Mh)Warm Code)x Path)
Tail Good)as(Q&Slot).
exact(Yen last y ev(f_equal(@Yy _)Frame)(proj2 Q)).
Qed.
End QcVW.

Module QcVX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb6 QdC Qbe QbM QcO QaL QbP QJ Qgr Qac QqW QcVR Qkm QN QcVT Qai Qkz Qid QwN QbB Qcm Qa4 QdX QdH Qan QaI QaJ QaF Qb3 QQ.
Import QcVW BBCopy QeN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Definition YiUw(v:N):=(v=49 \/v=63 \/v=59) \/v=60.

Lemma YiUx input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<=clock x ->Live x ->
forall a,Yl a=Yl x ->
w2n YG<=w2n bs/\YlU bs pl rows n bo arr tx log builder msg fence first a/\YoK a) ->
YiLP start head lower bs tx msg fence first Live YiUw.
Proof.
intros D start U P Tables x Prefix On TimeX LiveX a u op Eq Site Fetch Run Time Move Copy
root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x Prefix On TimeX LiveX a Eq)as(Floor& (e&r&aa&ak&_&_&_&L) &Core).
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yfr input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
unfold w2w in Fetch.
assert(C:Ycp a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya1 x a bs tx msg fence first Eq owns R)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yev(Yl x)p b len);rewrite<-Eq;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Eq;exact Buf).
pose proof(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
destruct Byte as[Acc|Code].
- exact(YiUt input ctxt s0 k a u(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Acc Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Run Time).
- rewrite Code in Fetch.
exact(YiUv input ctxt s0 k a u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D(Copy(or_introl Code))Site U P Floor Order Nest X C Handles(proj2 L)Ba Fetch Run Time).
Qed.
End QcVX.

Module Qwy.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3N QaA Qcw Qgx QbV Qar QT Qda QU QcGM QcG9 Qb3j QcGO Qax QbG Qan Qap QcGN QaT QaF Qaj Qbk QQ QcB Qk1 Qbv QTt Quw Qab Qai QdA QN6 Qcg Qaf QJ QZA Q1e QcJ Qh4 Qaa QN QG QbK4 Qd0 Qae.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Import finite_map.
Import string.
Import mlstring.
Import panLang.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation pre_getter:=(Yh guestFn_get_pre_state_account).
Import Parameters.
 
Definition Ygm {F}(start:state 64 F)root en:=
exists out,reached QG.entry_call start Yas out/\reached Yas out root en.

Lemma Y0k input ctxt s0 k root after p en pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Ygm start root after ->reached root after p en ->Ybc start pl ->
exists nib,FLOOKUP(globals en)YaH=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start(out&R&Sub)To Bound.
pose proof(Yn _ _ _ _ _ _ Sub To)as Later.
destruct(YEf input ctxt s0 k out p en D R Later)as(bs&nib&B&N&Fit).
exists nib;split;[exact N|apply(Bound nib);rewrite(Ylf input ctxt s0 k out en p D R Later)in N;exact N].
Qed.

Theorem YiUy input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
Ygm start getter en ->reached QG.entry_call start getter en ->
(forall x,reached getter en after_block_read x ->Yd7(w2n a)(globals x)) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
assert(Updates:Yeqx en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch getter).
{ split.
- exact(Y6R getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
watch(or_intror(or_introl eq_refl))Me Sub(fun _ E=>False_rect _ E) (ex_intro _ key(conj Addr Operand))).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y0k input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)D(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut). }
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(Yer0 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Sub _ _(or_intror(conj eq_refl eq_refl))) (fun x(bad:watch x)=>False_rect _ bad)
getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap[Mem|(Site&v&Empty)]Prior;unfold Q in*;[now rewrite Mem|].
rewrite(YfqC input ctxt s0 k x z v a D(Yn _ _ _ _ _ _ Root Site)High Empty);exact Prior.
- intros site f args x body ls rt r z ->Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in*.
rewrite(Yhq9 en x z getter site args body ls rt r bs tx msg fence first owns a(or_intror(or_introl eq_refl))Me Visit Here Enter(proj1 Reg)High Ev Flow);exact Prior.
- intros body x z v[->| ->]Site Ev Cut Reg Prior;unfold Q in*.
+destruct(Order x Site)as(fp&sp&Fp&Sp&Range).
destruct(proj1 Reg)as(h&os&fs&warm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
destruct(Y0k input ctxt s0 k getter en after_block_read x pl D Origin Site Nib)as(nib&Bound&Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(Ye0Z input ctxt s0 k x z v nib a h sp lower D(Yn _ _ _ _ _ _ Root Site)
High Ptr Max Sp(proj2 Range)U P Cut Bound Above Ev);exact Prior).
change(w2n Yz<=w2n a)in High;lia.
+destruct ProofBatch0118.QcGO.pre_read_excludes_storage as(Closed&Base&Mark);pose proof(YaT _ _ Closed _ _ _ _(proj1 Me)Base Site)as Off;congruence.
Qed.

Theorem YiUz input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
Ygm start getter en ->reached QG.entry_call start getter en ->
YH ev ->w2n rec+104<=w2n ev ->Ya3 en ev rec ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
Ya en(strlit "addr")key ->Yb5 20 owns key ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Ya3 mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Root)as Ce.
pose proof St as(Ev&Cur&Empty&Stack).
pose proof Stack as(b&h&c&fp&top&_&_&_&_&_&_&_&Top&Fp&Lo&Ord&Hi).
assert(Ord0:Yd7(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>YhqE en mid _ key Ce I Run).
split;[unfold YF in*;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w&E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(YfBL en mid ev Stack).
+intros a Field;pose proof(proj2(Yevd ev rec a Fr Gap Field))as Above.
assert(Order:Yd7(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(YiUy input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root(fun x At=>YhqA en x _ Ce Order At)_ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _(proj1 Fr)Above).
+destruct(YhqB en mid _ val Ce Ord0 Run)as(fp1&sp1&Fp1&Sp1&Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as<-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.

Lemma wrapper_under_output input ctxt s0 k lower root after msg packet:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->Ygm start root after.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybf(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfm _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc5 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exists out;exact(conj R(Yn _ _ _ _ _ _ Sub Path)).
Qed.
End Qwy.

Module QcVY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3N Qcw QbR QT Qah Qau Qan Qaj QQ QcB Qai Qaf QJ QvV Qcq QaR QN QG Qb3M Qct Qf7 Qgg.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem YiV0 body input ctxt s0 k en last lower bs tx msg fence first nib rv(owns:word 64->N->Prop):
(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y7 en bs tx msg fence first owns ->
evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Yaw en ->Yaw last.
Proof.
intros Kind Prefix D start At Nib lo L U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base;pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Inv as(hp&os&fs&ws&Hp&Al&Hi&BsFit&TxFit&MF&Fst&Top&_).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(YjQ en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia.
- apply(YDq en last x rv C);[|exact Run].
apply(YDG input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(Yho body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity)ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall g,List.In g[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->
FLOOKUP(globals last)g=FLOOKUP(globals en)g).
{ intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A&S);apply andb_true_iff in A as(G&W).
assert(K:keeps_key g Yqs body=true)by(destruct Kind as[->| ->];assumption).
exact(Yap _ _ G(body,en)C K _ _ Run).
}
refine(YMA en last bs tx msg fence first hp next owns hp 0 lo Inv Hp H
(proj1 Span)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte L(or_intror Prefix) (fun a X Y _=>Old a X Y)).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
Qed.
End QcVY.

Module QWr.
Import Qwy.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3N QaA Qar QT QU Qb3j QbG Qan Qaj QaU QQ Qb3O Qab Qai QdA Qao QJ QvV QcVY Q1e QcJ Qh4 Qaa QaR QN QG Qbp Qd0 Qct.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Local Opaque evaluate Yi guestAst.
Import QcG9 QcGA.
Section ReadLinks.
Variable deploy:prog 64.

Definition YiV1 {F}(en:state 64 F)lower bs tx msg fence first owns:=
forall site args x body ls rt r z,
reached deploy en site x ->YN site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
lower<=clock z ->Y7 call bs tx msg fence first owns ->
Yaw call ->Yaw z.

Theorem YiV2(Choice:YUs deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val(watch:word 64->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygm start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
Yeqx en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch deploy ->
YiV1 en lower bs tx msg fence first owns ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yaw en ->Yaw mid/\Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Before Updates Sets Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine(Yer1 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)owns watch Room(Included _ _(or_intror(conj eq_refl eq_refl)))Before
deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcGA.pre_getter_checked])Yaw mid val _ _ _ Me Run Time Updates Init Links).
- intros s t h top Reg Frame Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(Yf3b s t bs tx msg fence first h top owns h 0(proj1 Reg)H T
(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z ->Site Args Enter call Body Flow Cut Reg Q.
exact(Sets site args x body ls rt r z Site Args Enter Body Flow Cut(proj1 Reg)Q).
- intros child x z v Kind At Ev Cut Reg Q.
destruct(Y0k input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
exact(YiV0 child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D
(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
Qed.

Theorem YiV3(Choice:YUs deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygm start deploy en ->reached QG.entry_call start deploy en ->
evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key/\Yb5 20 owns key) ->
YiV1 en lower bs tx msg fence first owns ->
Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
Yaw en ->Ybs mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Sets Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(proj1 result))(YiV2 Choice input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val(fun _=>False)D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included(fun _ E=>False_rect _ E)_ Sets Init Links)).
- split.
+exact(Y6R deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
(fun _=>False)Choice Me Included(fun _ E=>False_rect _ E)Key).
+intros child x z v Kind At Ev Cut Reg.
destruct(Y0k input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
split;[|contradiction].
exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind Prefix D(Yn _ _ _ _ _ _ Root At)Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
Qed.
End ReadLinks.
End QWr.

Module QXh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qgj Qc6 Qbd QT QU Qb3j QcR QQ Qab QdA QdW QWr Qb8c QN QaQ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation setter:=(Yh guestFn_htab_set).

Theorem Y98 {F} deploy(Source:YUs deploy)(en:state 64 F)lower bs tx msg fence first(owns:word 64->N->Prop)arg:
mapped en ->owns bs 80 ->owns tx 72 ->
Ya en(strlit "addr")arg ->Yb5 20 owns arg ->
YiV1 deploy en lower bs tx msg fence first owns.
Proof.
intros M B T0 Addr Operand site args x body ls rt r z At Here Enter call Ev Flow Cut Reg Links.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcF x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbK deploy en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YerE deploy en call Source(proj1 M)Inside)as(field&holder&dst&key&Kind&Fields).
pose proof Reg as(h&os&fs&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct Kind as[->| ->];cbn[YDA YTW]in Fields;destruct Fields as(G&_&Slot&Dst&Key&Val).
- rewrite Ts in G;injection G as<-;pose proof(Y2E deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(Yf3s call z bs tx msg fence first owns false(Build_record_table 8 20 24 32)
dst arg(n2w 1)v Reg B T0 Links ltac:(intro E;discriminate E)ltac:(left;reflexivity)
Slot Mx Dst Key Val(proj1 Operand) (proj2 Operand)Ev).
- rewrite Bs in G;injection G as<-;pose proof(Y2E deploy en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(Yf3s call z bs tx msg fence first owns true YaF
dst arg(n2w 1)v Reg B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)
Slot Mx Dst Key Val(proj1 Operand) (proj2 Operand)Ev).
Qed.
End QXh.

Module Q3I.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaA Qar QY QT QU QTo QdC QNS QcGK QcG9 QcGJ Qau QbG Qan QZ Qaj QaC QQ QcG6 QDn Qab Qai QbQN QcGl QdA QJ QaV Qac Qag QYg QcGI QCy QcGC QcJ QJ5 QcG7 Qh4 QiD Qb3k QcGA Qaa QaR Qaq QhQ QG Qaz Qd0 QaN Qdn QcI.
Open Scope N_scope.

Import SourceSemantics.
Import panProps.

Definition YiV4 {F}(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(seen:word 64->Prop):=
let reg:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
(forall a,seen a ->w2n a+8<=w2n packet) /\
(forall(s t:state 64 F),mapped s ->Yy s=Yy en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(Yts(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->
Yhpb t bs tx msg fence first owns/\reg t/\forall a,seen a ->memory t a=memory s a) /\
Yhpc en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns seen/\ Yhpk en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns seen.
Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition YiV5 msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop):=forall en mid val packet stop,
let child:=Yh guestFn_process_create_message in
let owns:=Yah base packet stop in
let registered:=fun s=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
Ya en(strlit "msg")msg ->YBX en bs tx log msg fence first owns ->
wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->
forall target sender(YJ0:word 64->N->Prop),let protected:=fun b len=>owns b len \/YJ0 b len in
Yj en msg 32=Word target ->Yj en msg 16=Word sender ->
Y7 en bs tx msg fence first protected ->
Yb5 20 protected target ->Yb5 20 protected sender ->
let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQg msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in
YiV4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen/\
(forall st,caller_path(Yn0(strlit "process_message"))Ye1 st creation_body en ->
lower<=clock st ->commit_rows st tx fence).
End Creation.
Theorem YiV6 input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len/\YB b len a) ->
YbM bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+YJ)) ->
w2n(YE bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
Yhr7 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
YiV5 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid val packet stop child owns registered Named(Seed&Names&Env&Zero&Loc&SenderSeed)Origin Root Run Time Room Fit Before Init target sender YJ0 protected TargetCell SenderCell TargetTables TargetQuery SenderQuery seen. unfold child in Root,Origin,Run.
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init
target YJ0 TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len[B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0&os0&fs0&ws0&Ptr0&_&_&Bt&Tf&Fm&Mf&_).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite Yq by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/YQg msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a/\w2n a+8<=w2n msg+176).
{ intros a[->|[->|[Field|[->| ->]]]];[lia|lia|exact(Yhp5 en msg fence a(proj1 Env)Field)|rewrite Yq by(pose proof(w2n_lt packet);lia);lia|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a[W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a[W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+YJ)).
{ intros a[W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&H&BoArr&ArrTx&_);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len/\YB b len a).
{ intros a[A|Fields].
- destruct(Covered a A)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold YB;lia]. }
assert(BroadKey:Yhp8 en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(Yd0 en bs tx msg fence first protected _);[intros b len[O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK&Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b&len&O&C);exists b,len;exact(conj(or_introl O)C). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Nonce:Yhpd en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(Yn _ _ _ _ _ _ NAt Visit)as Path.
destruct(Ymb(Yh guestFn_process_create_message)en _ u log(proj1(path_mapped _ _ _ _ M Root))ltac:(split;reflexivity)Path Names)as(J&Cap).
destruct Bounds as(Lo&End&Hi&Tx&Lim).
pose proof(proj1 R)as(h&os&fs&warmRows&Ptr&_).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(YN2 u bs tx msg fence first wide fence h(proj1 R)Ptr(proj2 C)))]. }
refine(YfsI u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Path))(Arg key Key)Query _ Room _ AwaySeen
Lo ltac:(lia)ltac:(lia)ltac:(lia)J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(Yn _ _ _ _ _ _ NAt GAt)as Path.
pose proof(YaO _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _(Yn _ _ _ _ _ _ Root Path)Ev ltac:(lia)Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _(Arg key Key)Query R ColdG).
- destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->Yy s=Yy en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,Yj en msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(Yts(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
reg s ->Yhpb t bs tx msg fence first protected/\reg t/\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(Yhq7 en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold&NamedKey&KeptKey&Rt&Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b&len&O&C);exact(Keep b len a O C)]. }
assert(RouteRows:forall st,caller_path(Yn0(strlit "process_message"))Ye1 st creation_body en ->
lower<=clock st ->commit_rows st tx fence).
{ exact((fun s Path Cut=>Yhq5 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet)protected seen s(fun st=>commit_rows st tx fence)
(path_mapped _ _ _ _ M Root)Named(proj1(proj1 Seed))Path Cut(Protect _ _(or_intror(conj eq_refl eq_refl)))Room BeforeSeen
ltac:(intros x y E Q;change(commit_rows(Yl y)tx fence);now rewrite E)
ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K&Ry&_);exact(conj K Ry))
Nonce(conj TargetTables(proj2 Init)))). }
assert(Hashed:Yhpp en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(Yhq4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(path_mapped _ _ _ _ M Root)_ Names Bounds Room BeforeSeen _ AwaySeen _(fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V)KeyEnd _(or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery))_).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(Yhpn input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key
D U P Nib Sponge Bl Arr Floor _(Yn _ _ _ _ _ _ Root Visit)Ev Cut Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W))_ _ Arg Query R).
+destruct Origin as(site&ls&ret&V&E&Ex&C&N&Hp&Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(Yn _ _ _ _ _ _ Earlier Visit))))))).
+intros b len B;apply Cover,Protect;exact B.
+intros a W;destruct(Saved a W)as(b&len&Rb&C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a[W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_&_&_&TxEnd&_);lia].
- destruct Published as((Opened&Replay) &Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(Yhr5 input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
D U P Origin Root(Protect _ _(or_intror(conj eq_refl eq_refl)))Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect(or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl))Zero(ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))Env(fun a W=>or_intror(or_intror(or_intror(or_introl W))))AwaySeen Bounds Names RouteRows Replay Opened). }
assert(Calls:Yhpk en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(Yhpq en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start
M(Yae _ _ _ D)Root _(Protect _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)_ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
split;[|exact RouteRows].
exact(conj BeforeSeen(conj Mark(conj(Yhq6 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen(fun st=>commit_rows st tx fence)Nonce)Calls))). Qed.
End Q3I.

Module QcVZ.
Import QQg.
Import Base Classical.
Import words.
Import panSem.
Import Qbp Qmb QY QZ.
Import alignment.
Open Scope N_scope.

Import QTo QdA.
Definition YiV7(msg te a:word 64):=
YQg msg te a \/a=(msg+n2w 24)%w \/a=(msg+n2w 32)%w \/a=(msg+n2w 16)%w.
Definition YiV8 {F}(s:state 64 F)msg te owns:=
Yhp6 s msg te/\Yj s msg 24=Word(n2w 0) /\
(exists key,Yj s msg 32=Word key/\Yb5 20 owns key) /\
Yy2 s msg/\(exists sender,Yj s msg 16=Word sender/\Yb5 20 owns sender/\aligned 3 sender/\owns sender 24).
Lemma YiV9 {F}(s t:state 64 F)msg te owns:
YiV8 s msg te owns ->
(forall a,YiV7 msg te a ->memory t a=memory s a) ->
YiV8 t msg te owns.
Proof.
intros(E&Zero& (k&Addr&Q) &Loc&src&FromCell&Src)Keep.
split;[apply(Yhp7 s t msg te E);intros a W;apply Keep;now left|].
split;[unfold Yj;rewrite(Keep _(or_intror(or_introl eq_refl)));exact Zero|].
split.
- exists k;split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_introl eq_refl))));exact Addr|exact Q].
- split;[exact(YIn s t msg(Keep _(or_intror(or_intror(or_introl eq_refl))))Loc)|].
exists src;split;[unfold Yj;rewrite(Keep _(or_intror(or_intror(or_intror eq_refl))));exact FromCell|exact Src].
Qed.

Lemma YiVA {F}(s:state 64 F)msg te owns a:
YiV8 s msg te owns ->YiV7 msg te a ->
w2n te<=w2n a/\w2n a+8<=w2n msg+176.
Proof.
intros Seed[Env|Rest];[exact(Yhp5 s msg te a(proj1(proj1 Seed))Env)|].
destruct(proj1(proj1 Seed))as(Cap&Gap&_).
change(w2n msg+176<=2952790016)in Cap.
destruct Rest as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma YiVB {F}(s t:state 64 F)msg te owns h:
YiV8 s msg te owns ->w2n msg+176<=w2n h ->
table_heap_frame s t h h ->YiV8 t msg te owns.
Proof.
intros Seed Room Frame;apply(YiV9 s t msg te owns Seed).
intros a W;apply(table_older_words _ _ _ _ Frame).
pose proof(YiVA s msg te owns a Seed W);lia.
Qed.
End QcVZ.

Module QcVa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QbQQ QY QT QU QcR Qap QbI QaU QaN QQ QcG6 QcI QaL Qdn Qab QbQN QcG3 Qao QJ QaV Qac Qag QCo QcJ QiI QbQP Qaa Qad Qbp Qct QsI Qae QcG7 Q3I QcVZ Qqp.
Open Scope N_scope.

Local Example finish_body:Ynw(strlit "create_finish")=Yh guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation linked s:=(reg s/\Yaw s).
Definition YiVC:=
(forall(s t:state 64 F),mapped s ->Yy s=Yy entry ->memaddrs s=memaddrs entry ->be s=be entry ->
(forall key,Yj entry msg 32=Word key ->Ya s(strlit "target")key) ->
evaluate(Yts(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->linked s ->
Yhpb t bs tx msg fence first owns/\linked t).
Definition YiVD:=
(forall s t,reached creation_body entry(Yts(strlit "increment_nonce")[Var Local(strlit "target")])s ->
Yhpb s bs tx msg fence first owns ->linked s ->
evaluate(Yts(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->lower<=clock t ->linked t).
Definition YiVE:=
(forall q args s child ls rt r z,
reached creation_body entry q s ->YN q(strlit "state_restore")args ->
QJ.entry_call s(strlit "state_restore")args child ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->Yaf r ->lower<=clock z ->
linked call ->Yaw z/\Yj4 call z).
Definition YiVF:=
(forall s ls rt child z,
caller_path(Yn0(strlit "process_message"))Ye1 s creation_body entry ->
reached creation_body entry Ye1 s ->
QJ.entry_call s(strlit "process_message")[Var Local(strlit "msg")]Ych ls rt ->
let call:=set_locals ls(dec_clock s)in Ya call(strlit "msg")msg ->
evaluate(Ych,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
linked call ->reg z ->YiV8 call msg fence owns ->linked z).
Variable watch:word 64->Prop.
Definition YiVG:=
(forall site fin hp len value,reached creation_body entry(Yh guestFn_set_code)site ->
Yhpj entry msg watch site hp ->Ya site(strlit "code")hp ->Ya site(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n Yz ->
evaluate(Yh guestFn_set_code,site)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->linked site ->linked fin).

Theorem YiVH last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->
lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->
YhL entry(strlit "evm_empty") ->
(forall s t fr,reached creation_body entry QaL.Ych s ->
evaluate(QaL.Ych,s)=(Some(panSem.Return(ValWord fr)),t) ->YH fr) ->
Ya entry(strlit "msg")msg ->storage_before entry tx fence ->
YiV8 entry msg fence owns ->(forall a,YiV7 msg fence a ->watch a) ->
YiV4 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->
YiVC ->YiVD ->YiVE ->YiVF ->YiVG ->linked entry ->linked last.
Proof.
intros M Run Time Owned Room Empty Place Msg Storage Fields Observed(Before&SavedMark&SavedNonce& (SavedProcess&SavedRestore) &SavedInstall)Mark Nonce Restore Process Install Init.
set(P:=fun s:state 64 F=>linked s/\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,Yl t=Yl s ->P s ->P t).
{ intros s t E((R&W) &Old);split;[split|intros a K;exact(eq_trans(f_equal(fun z=>memory z a)E)(Old a K))];[exact(Yf9 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce s t E W). }
assert(Heap:forall s,P s ->exists h,Yo s h/\alignment.aligned 3 h/\w2n h<=w2n Yz).
{ intros s(((G&_) &_) &_);destruct G as(h&old&fresh&warm&Ptr&Al&Max&_);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I((R&W) &Old);split;[split|];[exact(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)| |].
exact(Yty s t bs tx msg fence first owns _ _(proj1 R)Fr W).
pose proof(proj1 R)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as<-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(Old a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h&Ptr&Al&Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(proj1(YhpV entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence(fun s=>Yhpb s bs tx msg fence first owns)Msg Storage _ _ _(conj Init(fun _ _=>eq_refl)))).
- intros s v Ms Ps.
destruct(Heap s Ps)as(h&Ptr&A&Lim).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(Transfer s _ h Ms);[|apply Names;discriminate|apply Names;discriminate|exact Ps].
constructor;[exact Ptr|unfold Yo;rewrite Names by discriminate;exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- intros q args Here s child ls rt r z At(L&Old)Enter E Flow.
pose proof(YbK creation_body entry q s(strlit "state_restore")args child ls rt At Here Enter)as Visit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
pose proof(Same s(set_locals ls(dec_clock s))eq_refl(conj L Old))as(Lc&Oc).
destruct(SavedRestore q args s child ls rt r z At Here Enter E Flow ltac:(lia)(proj1 Lc))as(Rz&Keep).
exact(conj(conj Rz(proj1(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia)Lc)))(fun a K=>eq_trans(Keep a K)(Oc a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold Ya in Original,Msg;rewrite Msg in Original;injection Original as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=Yh guestFn_create_finish).
{ rewrite(YDz _ _ _ _ _ _(proj1 Ms)Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in*.
pose proof(YbK creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+destruct(Yg8T P child Fr Move Heap Transfer call z ret Ms Active(Same s call eq_refl Ps)E)
as(len&site&done_&Path&Narg&Small&MsgSlot&Act&ExecInit&Exec&Close).
apply Close;pose proof(Yn _ _ _ _ _ _ Visit Path)as To.
assert(Result:reg done_/\Yaw done_/\forall a,watch a ->memory done_ a=memory site a).
{ refine(Yf3c site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _(path_mapped _ _ _ _ M To)
Owned Room Before Narg Small _ Exec I(proj1(proj1 ExecInit))(proj2(proj1 ExecInit))).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex Link.
pose proof(Yn _ _ _ _ _ _ To Step)as AtSet.
pose proof(YaO _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
assert(Bound:w2n msg+176<=w2n hp).
{ pose proof(proj1(proj1(proj1 ExecInit)))as(h&os&fs&ws0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as<-;pose proof(Bounds packet bytes Owned);lia. }
assert(Origin:Yhpj entry msg watch x hp).
{ exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _(conj Bound(proj2 ExecInit))))))))).
unfold Ya;rewrite MsgSlot;exact BoundMsg. }
destruct(Install x fin hp len v AtSet Origin Code Len Small Range Ex ltac:(lia)(conj Rx Link))as(G&C).
exact(conj G(conj C(proj2(SavedInstall x fin hp len v AtSet Origin Code Len Small Range Ex ltac:(lia)Rx)))). }
exact(conj(conj(proj1 Result)(proj1(proj2 Result)))(fun a K=>eq_trans(proj2(proj2 Result)a K)(proj2 ExecInit a K))).
+change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yg8Y P child Fr Move Heap Transfer call z err Ms(conj(Same s call eq_refl Ps)Active)E).
- intros s t Ms Data Dom Byte Named Eval(Ps&Old).
destruct(SavedMark s t Ms Data Dom Byte Named Eval(proj1 Ps))as(_&_&Keep).
destruct(Mark s t Ms Data Dom Byte Named Eval Ps)as(Key&Pt);exact(conj(conj Pt(fun a K=>eq_trans(Keep a K)(Old a K)))Key).
- intros s t At Key(Ps&Old)Eval;pose proof(YaO _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(Yhpf entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t
(path_mapped _ _ _ _ M At)At ltac:(lia)Key(proj1 Ps)Owned Room Before SavedNonce Eval)as(Rt&Keep).
exact(conj(Nonce s t At Key Ps Eval ltac:(lia))(fun a K=>eq_trans(Keep a K)(Old a K))).
- intros s ls rt fr z Path At Enter Name(R&W)Ev.
pose proof(YbK creation_body entry Ye1 s(strlit "process_message") [Var Local(strlit "msg")]Ych ls rt At ltac:(split;reflexivity)Enter)as Inside.
pose proof(YaO _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
pose proof(Same s(set_locals ls(dec_clock s))eq_refl(conj R W))as(Lc&Oc).
destruct(SavedProcess s ls rt fr z Path At Enter Name Ev ltac:(lia)(proj1 Lc)Oc)as(Final&Cells).
exact(conj(Process s ls rt fr z Path At Enter Name Ev ltac:(lia)Lc Final
(YiV9 entry(set_locals ls(dec_clock s))msg fence owns Fields(fun a K=>Oc a(Observed a K))))(fun a K=>eq_trans(Cells a K)(Oc a K))).
Qed.
End Registration.
End QcVa.

Module QcVb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgd Qah Qb5u QmT QbF QaF QQ QaL QaE Qcu Qac Qmq QCo Qoy Qb5q QcJ QiI Qpk QN Qat Qad Qbp Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Lemma YiVI(s t:state 64 F):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(Ypc,s)=(None,t) ->G s ->G t.
Proof.
intros M Owned Room Run(Reg&Links);pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall k,keeps_key k(fun _=>false)Ypc=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yap k(fun _=>false)_(Ypc,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YNS _ _ Run)as Mem.
pose proof(proj1 Reg)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|exact(Yty s t bs tx msg fence first owns hp hp(proj1 Reg)Heap Links)].
apply(YgG s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.

Theorem YiVJ(s t:state 64 F)rv lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->
(~YzJ s ->~YAj s ->
YZE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros M Owned Room Initial Sites Run Cut.
assert(Same:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Yce x y E W). }
destruct(YaN YI driver s)as(k&Work).
destruct(classic(YzJ s))as[Stopped|More].
{ destruct(proj2(YexM s t rv k M Stopped Run Work))as[E|(ep&fin&E&Root&Back)].
- exact(Same s t E(proj1 Initial)).
- assert(Me:mapped ep)by(change(mapped(Yl ep));now rewrite E).
exact(Same fin t Back(YiVI ep fin Me Owned Room Root(Same s ep E(proj1 Initial)))). }
destruct(classic(YAj s))as[Ready|Other].
2:{ exact(Yi0K bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t rv lower M Owned Room Initial(Sites More Other)Run Cut). }
refine(proj2(Yexa s t rv k G M Ready Run Work Same _ _(proj1 Initial))).
- intros x y Mx Root;exact(YiVI x y Mx Owned Room Root).
- intros en last err v Eq Arg Body(Re&W).
destruct Ready as(ev&rec&w&Ev&Fr&Low&Emp&Cur&Gap&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Eq;exact M).
assert(A:YF en ev)by(change(YF(Yl en)ev);rewrite Eq;exact Ev).
assert(Em:Ybh en)by(change(Ybh(Yl en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal(@globals _ _)Eq:globals en=globals s);exact Cur).
destruct(Ytt en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en last hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split;[|exact(Yty en last bs tx msg fence first owns hp hp(proj1 Re)Frame W)].
refine(YgG en last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
Qed.
End Driver.
End QcVb.

Module QcVc.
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
Import Qgd QhB QT Qj6 QeZ QBo Qcx QaU QQ Qab QaD Qcu QJ Qac Qmq QcPX Qoy QcJ QiI QN QAM Qay Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.
Local Abbreviation move:=(YiG5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns).

Lemma YiVK s t:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(Yw5,s)=(None,t) ->L s ->L t.
Proof.
intros Ms Owned Room Run(R&ev&rec&Fr&Low&Gap&Ez&Cz&Bz&Sz).
destruct(YbC _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayN _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(YVY en u ev rec err rv Ms Bz Ez Fr Cz Gap Sz eq_refl Body)as Su.
destruct(Ytt en u ev rec err rv Ms Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys&Wu).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split.
- exact(Yi0J bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s(set_locals(locals s)u)hp
Ms Owned Room Dom Byte Ptr Keys(fun p B=>Wu p ltac:(lia))R).
- exists ev,rec;exact(conj Fr(conj Low(conj Gap Su))).
Qed.

Definition YiVL(ep:state 64 F)lower:=
forall en r z,reached YfL ep finish_body en ->
child_run YHC(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yl en=Yl ep ->
evaluate(finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->L z.

Lemma YiVM ep t lower:
mapped ep ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(YfL,ep)=(None,t) ->lower<=clock t ->
G ep ->YiVL ep lower ->L t.
Proof.
intros M Own Room Arm Cut(Reg&Links)Body.
destruct(YbMQ _ _ _ _ _ _ _ _(reached_root YfL ep)Arm)as(v&u& [= <-] &Invoke&Run& ->).
destruct(Yg9o _ _ _ _(proj1(path_mapped _ _ _ _ M Invoke))Invoke Run)as(en&Here&Edge&Entry&Out).
change(Yl en=Yl ep)in Entry.
assert(Ge:G en).
{ split;[exact(Yf9 ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Reg)|exact(Yce ep en Entry Links)]. }
change(lower<=clock u)in Cut.
destruct Out as[(rv&z&Ret&Exit&Time)|(exn&z&Throw& (h&last&Caught&H&Err&Hand&End) &Time)].
- exact(move z(YcQ ep u(strlit "err2"))Exit(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)Ge)).
- apply(move last(YcQ ep u(strlit "err2"))End).
exact(YiVK h last(path_mapped _ _ _ _ M Caught)Own Room Hand
(move z h H(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia)Ge))).
Qed.
End Driver.
End QcVc.

Module QcVd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbK QT QU Qm0 Qap QaF QQ Qab QJ QcTh QcJ Q78 Qb47 QayZ QN Qb9g Qad Qct.
Open Scope N_scope.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).


Local Opaque evaluate Yi guestAst.

Section Merge.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.






End Merge.
End QcVd.

Module QcVe.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbd QY QT Qa3 QZ Qd5 QQ QbDE QaE Qb9 Q7T QcJ QayZ QN Qaq Qas Qat QaQ Qad Qee Qbt QaW QeP Qcp Qct.
Open Scope N_scope.

Import QcTh.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).


End Rollback.
End QcVe.

Module QcVf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qog QU QcR QbF Qap QakE QakF Qak QaF QaU QQ QTG Qhz QaE QdW QbD QJ QcTh QvV Q7s QcJ Qb5A Q8f QayZ Qbj QN Qaq QvN Qat Qad Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alignment.
Section Retdata.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation reg s:=(@Ybs F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Lemma YiVN(s t:state 64 F)ev dst cap len rv:
mapped s ->w2n msg+176<=w2n packet ->
YF s ev ->YH ev ->Ya s(strlit "n")len ->
eval s(Yba(strlit "ev")216)=Some(ValWord cap) ->eval s(Yba(strlit "ev")144)=Some(ValWord dst) ->
len<>n2w 0 ->w2n len<=w2n cap ->Yevi bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns s dst(w2n cap) ->
evaluate(Yh guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Yaw s ->Yaw t.
Proof.
intros M Room Ev Fr Arg Cap Dst NZ Fits(After&Bounds&Separated&Catalog)Run(Tables&Original)Links.
pose proof Tables as(hp&os&fs&ws0&Ptr&Al&Max&BsEnd&TxEnd&Fence&Msg&FF&_).
pose proof(Bounds hp Ptr)as Fit.
pose proof(Ydgn s t len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
destruct(YaN YI(Yh guestFn_set_retdata)s)as(k&Work).
destruct(Ydfx s t ev dst cap len rv k(proj1 M)Ev Arg Cap Dst NZ Fits Small ltac:(pose proof(w2n_lt hp);lia)Run Work)
as(_&Keys&_&Keep).
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Outside:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n dst \/w2n dst+w2n cap<=w2n a) ->memory t a=memory s a).
{ intros a Low Sep;apply Keep;[destruct Sep;[left|right];lia|apply(Yp5 ev 152 a Fr);[lia|change(w2n hp<=scratchStart)in Max;lia]]. }
destruct Tables as(h&old&fresh&warm&L).
change(YF8 s bs tx msg fence first h old fresh warm owns)in L.
pose proof L as(H&_&_&_&_&_&_&_&_&_&Block&Tx&Warm&Gr&_).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as<-.
refine(YiPh s t bs tx msg fence first hp old fresh warm owns L _ Keys Dom Byte Links).
intros a[B|[T|[MsgCell|(r&b&n0&I&Seg&Cell)]]];apply Outside;unfold YB in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I))))as(Base&Width&Wide&Live).
destruct(YcA s hp _ _ _ _ Live Base Wide b n0 Seg)as(_&_&End);lia.
- pose proof(Separated hp old fresh warm Ptr Block Tx Warm Gr r(in_or_app _ _ _(or_introl I))b n0 Seg)as Far.
unfold YU in Far;destruct Far;[right|left];lia.
Qed.

Theorem YiVO(x z:state 64 F)args body ls rt r ev:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->
YF x ev ->YH ev ->Ybh x ->
QJ.entry_call x(strlit "set_retdata")args body ls rt ->
let call:=set_locals ls(dec_clock x)in
(forall len cap,Ya call(strlit "n")len ->eval call(Yba(strlit "ev")216)=Some(ValWord cap) ->
len<>n2w 0 ->w2n len<=w2n cap ->exists dst,eval call(Yba(strlit "ev")144)=Some(ValWord dst) /\
Yevi bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call dst(w2n cap)) ->
evaluate(body,call)=(r,z) ->Yaf r ->reg call/\Yaw call ->reg z/\Yaw z.
Proof.
intros M Owned Room Ev Fr Ew Enter call Reuse Run Flow(Reg&Links).
split.
- exact(proj1(Yg88 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(fun _=>False)x z args body ls rt r ev M Owned Room ltac:(intros a Bad;destruct Bad)Ev Fr Ew Enter Reuse Run Flow Reg)).
- destruct Ew as(empty&Empty).
pose proof(proj1 Reg)as(hp&os&fs&warm&Layout).
change(YF8 call bs tx msg fence first hp os fs warm owns)in Layout.
pose proof Layout as(Ptr&Al&Max&BsEnd&TxEnd&Fence&Msg&FF&_&_&_&_&_&Gr&_).
pose proof(YDz x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:Ynw(strlit "set_retdata")=Yh guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(QvN.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val&N&Shape).
destruct(Ye9 val Shape)as(len& ->).
destruct(YcF x z(strlit "set_retdata")args(Yh guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(Yp5 ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(decide(len=n2w 0))as[->|Nonzero].
+destruct(Y6L call z ev empty rv Arg Ev Empty Run)as(G&W).
refine(Yf3b call z bs tx msg fence first hp hp owns packet bytes(proj1 Reg)Ptr _
(N.le_refl _)Room(or_introl Owned)_ _ Dom Byte _ Links).
*unfold Yo;now rewrite G.
*now rewrite G.
*now rewrite G.
*intros a Low _;apply W;apply Away;change(w2n hp<=scratchStart)in Max;lia.
+destruct(YCi call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap&Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ destruct(Reuse len cap Arg Cap Nonzero ReuseCase)as(dst&Dst&Area).
exact(YiVN call z ev dst cap len rv M Room Ev Fr Arg Cap Dst Nonzero ReuseCase Area Run Reg Links). }
pose proof(Ydgn call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(Ydg4 call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)
as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=Y9w hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
refine(Yf3b call z bs tx msg fence first hp top owns packet bytes(proj1 Reg)Ptr _ ltac:(lia)Room
(or_introl Owned)_ _ Dom Byte(fun a Bound _=>Keep a Bound)Links);unfold Yo;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
Qed.
End Retdata.
End QcVf.

Module Qp7.
Import QhE Qb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QhB QcR Q0K QMu Qcx QaX QbF Qap QaF QbI QaU Qbq QQ Qnf Qhz Qab Qcu Qao QJ QaV Qbw Qac Qag QcVc Qmq QcJ Qaa QN QP1 QlW QbX Qct Q9e QhT Qa2 QAA QQF Qbwa QcK5 QcK6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.

Import QcVd QMf Q78 QG QT QU QAs Q7T QcVe Q7s QcVf Q7y QdW QOz.
Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let step:=fun s t=>G s ->G t.
Lemma YiVP(p:prog 64)x y o:
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->Yev8 x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M Owned Room(Keys&Words)E R.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_).
change(w2n hp<=scratchStart)in Max.
exact(Yi0J bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp
M Owned Room Dom Byte Ptr Keys(fun p B=>Words p ltac:(lia))R).
Qed.

Definition YiVQ(root:prog 64)(start:state 64 F)lower:=
forall site args x body ls rt r z,reached root start site x ->YN site(strlit "state_restore")args ->
QJ.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->step call z.

Definition YiVR(call z:state 64 F) :=
owns bs 80/\owns tx 72/\owns fence(w2n first-w2n fence) /\
exists kid h ac sk,Ya call(strlit "child")kid/\YH kid/\
YeT call h kid ac sk/\Ybg call kid msg/\G z.

Definition YiVS(z:state 64 F) (call:state 64 F) :=
G z/\forall a,w2n a+8<=w2n tx ->memory z a=memory call a.

Definition YiVT(r:option(result 64)) (x call z:state 64 F) (f:funname) (args:list(exp 64)):=
if bool_decide(f=strlit "set_retdata")then
G call ->exists ev,YF x ev/\YH ev/\
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
Yg86 bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)
else if bool_decide(f=strlit "rollback_child_access")then
(~exists child,Ya call(strlit "child")child/\YH3(memory call)child 168 264/\YH3(memory call)child 176 272) ->
G call ->YiVR call z
else if bool_decide(f=strlit "incorporate_child_on_success")then
G call ->exists parent,YF call parent/\YH parent/\(~Yeva call parent ->
YiVS z call)
else if bool_decide(f=strlit "create_finish")then
G call ->exists child,YF call child/\YH child/\
(forall v,r=Some(panSem.Return v) ->Yi00 call bs tx msg fence first child)
else step call z.

Lemma YiVU initial site x body ls rt f args r z lower:
mapped initial ->reached QG.entry_call initial site x ->YN site f args ->lower<=clock z ->
mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->Ybh x ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->
YEQ call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns body ->YiVT r x call z f args ->step call z.
Proof.
intros M0 Visit SiteName Time Mx Owned Room Empty Enter call Body End All Site R.
unfold YiVT in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev&Active&Placed&Reuse).
refine(YiVO bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
x z args body ls rt r ev Mx Owned Room Active Placed Empty Enter _ Body End R).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+destruct(QarG.Ye4a x _ body ls rt(proj1 Mx)Enter)as(src&size&Args&_&N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+exact(Yg87 bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+apply bool_decide_spec in UndoAccess;subst f.
destruct(YcF x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).
exact(YiVP _ call z _ Mx Owned Room(YevR call z child rv Mx Ch Ac St Body)Body R).
*destruct(Site Different R)as(_&_&_&_&_&_&_&_&_&_&_&Post);exact Post.
+destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ destruct(bool_decide(f=strlit "create_finish"))eqn:Create;[|exact(Site R)].
apply bool_decide_spec in Create;subst f.
destruct(Site R)as(child&Active&Placed&Publish).
assert(B:body=Yh guestFn_create_finish)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(Yi01 call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns z child r
Mx Owned Room Active Placed Publish All Body End Time R). }
apply bool_decide_spec in Success;subst f.
destruct(Site R)as(parent&Active&Placed&Nonempty).
destruct(YcF x z(strlit "incorporate_child_on_success")args body ls rt r(proj1 Mx)
ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YDz _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
destruct(classic(Yeva call parent))as[Zero|Other].
2:{ exact(proj1(Nonempty Other)). }
exact(YiVP _ call z _ Mx Owned Room
(proj1(Yevb call z parent rv Mx Active Placed Zero Body))Body R).
Qed.

Definition YiVV(en:state 64 F)lower:=
forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcx.finish_body en site x ->YN site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
match YzN f with
|finish_other=>f<>strlit "state_restore" ->f<>strlit "create_finish" ->YiVT r x call z f args
|finish_stack|finish_copy=>G call ->YOk x f args
|_=>True end.

Theorem YiVW(initial en z:state 64 F)r lower:
mapped initial ->reached QG.entry_call initial Qcx.finish_body en ->
mapped en ->Ybh en ->owns packet bytes ->w2n msg+176<=w2n packet ->YiVQ Qcx.finish_body en lower ->
YEQ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Qcx.finish_body ->Yi06 en bs tx msg fence first ->YiVV en lower ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Restore All(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Calls Run Flow Cut Init.
set(P:=fun x:state 64 F=>exists y,mapped y/\G y/\Yy x=Yy y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y&My& (Ry&W) &E&D&B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
refine(Yi0J bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h
My Owned Room D B Ptr _ _(conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcx.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaO _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.QhT.Ywu Qcx.finish_body en P Qcx.finish_body).
{ refine(YevP Qcx.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yy F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros k e K x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YQ _ _ _ _ E Mx));[|exact Px].
refine(YiVP _ x y o Mx Owned Room _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(Yac _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YQ _ _ _ _ E Mx));[|exact Px].
refine(YiVP _ x y o Mx Owned Room _ E).
split.
2:{ destruct(YfSD en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev&Ev&Fr).
destruct(YqJ _ _ _ _ _ At EmptyAtEntry)as(empty&Name).
intros a Low;cbn[YedZ]in H;destruct(Yjn de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&m&Dst&Val&Write& ->)];[reflexivity|].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YVr _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(Ydil _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);refine(YB3 _ _ _ _ _ _ _ Write).
rewrite(YdAg x de k ev dst Off Ev Dst);cbn;split;[apply(Yp5 ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Yac _ _ _ _ Lex)as At.
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YQ _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YOk x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(YzN f)eqn:Kind.
- left;unfold YOk;rewrite Kind;exact Logic.I.
- left;unfold YOk;rewrite Kind;exact(YfSD en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- left;exact(Site R).
- left;exact(Site R).
- exfalso;rewrite(YhIH f Kind)in Here;exact(Yftr en x site args Lex Here).
- right;destruct(decide(f=strlit "state_restore"))as[->|Diff].
+exact(Restore site args x body ls rt o y At Here Enter Body End(Time _ _ _ _ Inside Body)).
+assert(Other:YiVT o x(set_locals ls(dec_clock x))y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(Yi05 en x site args rec kid bs tx msg fence first body ls rt
(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac&Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
exact(YiVU initial site x body ls rt f args o y lower M0
(Yn _ _ _ _ _ _ Root At)Here(Time _ _ _ _ Inside Body)Mx Owned Room
(YqJ _ _ _ _ _ At EmptyAtEntry)Enter Body End
(Yi02 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Qcx.finish_body body _ Inside All)Other). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(YiVP body(set_locals ls(dec_clock x))y o Mx Owned Room
(YevK x y f args body ls rt o Mx(YqJ _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(lr0 _ _)(Intro en M Init)Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
Definition YiVX(ep:state 64 F)lower:=
forall en r z,reached YfL ep Qcx.finish_body en ->
child_run YHC(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcx.finish_body en ->Yl en=Yl ep ->
evaluate(Qcx.finish_body,en)=(r,z) ->Yaf r ->lower<=clock z ->G en ->
YiVV en lower/\Ycj z.

Theorem YiVY initial a ep lower:
mapped initial ->reached QG.entry_call initial Ybv a ->
mapped a ->Ybh a ->owns packet bytes ->w2n msg+176<=w2n packet ->
reached Ybv a YfL ep ->YiVQ YfL ep lower ->
YEQ ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfL ->
(forall en,Yl en=Yl ep ->Yi06 en bs tx msg fence first) ->YiVX ep lower ->
YiVL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower.
Proof.
intros M0 Root M Empty Owned Room Arm Restore All Frames Sites en r z Here Edge Entry Run Flow Time Ge.
destruct(Sites en r z Here Edge Entry Run Flow Time Ge)as(Writers&Stack).
split;[|exact Stack].
pose proof(Yn _ _ _ _ _ _ Arm Here)as At.
refine(YiVW initial en z r lower M0(Yn _ _ _ _ _ _ Root At) (path_mapped _ _ _ _ M At)
(YqJ _ _ _ _ _ At Empty)Owned Room _
(Yi02 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfL _ _ Here All) (Frames en Entry)Writers Run Flow Time Ge).
intros site args x body ls rt o y Hit.
exact(Restore site args x body ls rt o y(Yn _ _ _ _ _ _ Here Hit)).
Qed.
End Body.
End Qp7.

Module QcVg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgd QhB Qd1 QIe QU Qb8j Qh0 QaJ QaX QQ QcI QaL Qab Qcu QJ QcVa Qmq QcVb QkK QcJ QiI QcG7 Qaa QN Qct Qp7 QMf QwA Qqp.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Definition YiVZ(s:state 64 F)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->YdD L s a lower ->L a ->forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->evaluate(YfL,ep)=(None,b) ->G ep ->Yj4 a ep ->
reached Ybv a YfL ep ->
YiVQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfL ep lower ->
YEQ ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns YfL ->G b/\(Ya b(strlit "go")(n2w 0) \/L b)) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdD L s a lower ->L a ->L b).

Theorem YiVa entry s lower watch:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
reached creation_body entry driver s ->
Yhph entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->
YiVE entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ->
YEQ entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns creation_body ->
YiVZ s lower ->
YZE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M Owned Room Root Save Restore All(Child&Dispatch).
split;[|exact Dispatch].
intros a b At Done E Cut Origin(Ga&Sa).
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Yevo a b Done E)as(ep&_&Epi&Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_&Run)|(_&_&Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
assert(Post:G ep/\Yj4 a ep).
{ refine(Yf4D a ep(fun s=>G s/\Yj4 a s)lower(proj1 Ma)_ _ Epi Time(conj Ga(Ymx _ _ eq_refl))).
- intros x y Q((Rx&W) &Px);split;[|exact(Yoy a x y Px(Ymx x y Q))].
split;[exact(Yf9 x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Rx)|].
exact(Yce x y Q W).
- intros q args x body ls rt v z Visit Here Enter call Eval Tz(Gc&Pc).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _(YhqX a Done)Visit)))as Hit.
destruct(Restore q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz Gc)as(Lz&Pz).
split;[|exact(Yoy a call z Pc Pz)].
split;[exact(proj1(Save q args x body ls rt(Some(panSem.Return v))z Hit Here Enter Eval Logic.I Tz(proj1 Gc)))|
exact Lz]. }
destruct Post as(Ge&Protected).
destruct Exit as[(_&Run)|(Kind&Path&Arm)].
- split;[|left;exact(YbMM ep b Run)].
exact(YiVI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep b
(YQ _ _ _ _ Epi Ma)Owned Room Run Ge).
- apply(Child a b At Done E Cut Origin(conj Ga Sa)ep Epi Kind Arm Ge Protected Path).
2:{ exact(Yi02 entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns creation_body _ _
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Path))All). }
intros q args x body ls rt r z Visit Here Enter call Eval Flow Tz Gc.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Path Visit)))as Hit.
split;[exact(proj1(Save q args x body ls rt r z Hit Here Enter Eval Flow Tz(proj1 Gc)))|
exact(proj1(Restore q args x body ls rt r z Hit Here Enter Eval Flow Tz Gc))].
Qed.
End Driver.
End QcVg.

Module QcVh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbUx Qi4 Qdg QAy Qah Qau Qb3 Qan QaJ Qbe QaF QbM QcO QoC QbB QQ QaL Qbm Qab Qai Qcz Qcu QJ Qac Qoy Qaa QN QG QEJ Qad Qav Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.

Lemma YiVb input ctxt s0 k head pre s t lower v hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->reached driver head YA s ->
QbB.driver_prefix head pre ->lower+1<=clock pre ->Yl s=Yl pre ->
YbR start pre ->
Yo s hp ->w2n hp<=w2n Yz ->Ycj s ->Ymr s v ->
eval s Yaq=Some(ValWord(n2w v)) ->evaluate(YA,s)=(None,t) ->
Ycj t/\
(forall key,List.In key Yiy ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank H Lim(child&r&Fr&Lo&Gap&E' &R' &_)Kind Fetch Call.
pose proof(Yae guestAst _ s0 D)as Base.
destruct Bank as(ev&rec&tail&root&stack&X0&_&_&_&_&Buf0&_).
pose proof(Ymq start pre Yca lower M Base U P eq_refl
(Yn _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as A.
assert(Arena:Y8 s)by(change(Y8(Yl s));now rewrite Eq).
assert(X:Yay s ev rec)by(change(Yay(Yl s)ev rec);now rewrite Eq).
assert(Buf:Yad s ev)by(change(Yad(Yl s)ev);now rewrite Eq).
pose proof(Yn _ _ _ _ _ _ Root At)as Site.
pose proof(proj1 X)as(E&R&_);unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgFf input ctxt s0 k s t v ev rec hp D Site Kind(YRP start s M Base Site)
Ms Arena X Buf Fetch Fr Lo Gap H Lim Call)as(St&Keys&W).
destruct memory_route_keys as(KT&KF&KA).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|split].
- intros key I;apply in_app_iff in I as[I|[<-|[<-|[]]]].
+exact(Keys key I).
+exact(Yap _ _(proj1 accounts_key_preserved)(YA,s)(proj1 Ms)KA _ _ Call).
+exact(Yap _ _(proj1 system_account_index_name)(YA,s)(proj1 Ms)KF _ _ Call).
- exact W.
Qed.
End QcVh.

Module QsR.
Import Qwy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QkP Qar QT QdC QbG Qan QaJ Qaj QQ Qab Qai Qcu QJ QaV Q3l QWr QXh Q1T QkK Q3t QcJ Qh4 Qaa QN QhQ QG Qaz Qd0 Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiVc input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site a b(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygm start root site ->reached QG.entry_call start root site ->
reached root site YA a ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
eval a Yaq=Some(ValWord(w2w op)) ->w2n op=71 ->Ym5 owns a ->
evaluate(YA,a)=(None,b) ->lower<=clock b ->
let live:=fun x=> (Ybs x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw x) /\Ycj x in
live a ->live b.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time live Live.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct Live as(Ga&ev&rec&Fr&Small&Gap&St).
destruct(Identified ev(proj1 St))as(current&target&Fit&Link&Field&Query).
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
refine((fun out=>conj(proj1 out)(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Gap(proj2 out)))))))
(YiG3 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec a b current target
(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Root Route))Fr Small Gap Owned Room Fetch Fit Link Field _(conj Ga St)E)).
intros x z v Here Name((R&Prev) &Stack)Run.
assert(Cut:lower<=clock z)by(pose proof(YaO _ _ _ _ Here)as T;rewrite E,Run in T;exact(N.le_trans _ _ _ Time T)).
pose proof(Yn _ _ _ _ _ _ Route Here)as Get.
pose proof(Yn _ _ _ _ _ _ Root Get)as To.
assert(O:Ygm start(Yh guestFn_get_account)x).
{ destruct Packet as(out&A&V);exists out;exact(conj A(Yn _ _ _ _ _ _ V Get)). }
split.
- exact(YiV3 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x z v
D U P Nib Sponge Bl Floor Arr O To Run Cut Room Sub(ex_intro _ target(conj Name Query))
(Y98 _(or_intror(or_introl eq_refl))x lower bs tx msg fence first owns target(path_mapped _ _ _ _ M0 To)
ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- exact(YiUz input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x z v target ev rec
D U P Nib Sponge Bl Arr Floor O To Fr Gap Stack Run Cut Room Sub Name Query R).
Qed.
Theorem YPx input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site a b(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygm start root site ->reached QG.entry_call start root site ->
reached root site YA a ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
eval a Yaq=Some(ValWord(w2w op)) ->w2n op=71 ->Ym5 owns a ->
evaluate(YA,a)=(None,b) ->lower<=clock b ->
(Ybs a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw a) /\Ycj a ->
YeP a b bs tx msg fence first.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time Live.
refine(YiFz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b Live _).
intros wide Incl Init.
refine(YiVc input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide root site a b op
D U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room(fun p len H=>Incl p len(Sub p len H))
KeyEnd Geo Fetch Byte _ E Time Init).
intros ev Active.
destruct(Identified ev Active)as(current&target&Fit&Link&Field&Small&Q).
exists current,target;split;[exact Fit|split;[exact Link|split;[exact Field|split;[exact Small|]]]].
intros addr Word;destruct(Q addr Word)as(p&len&R&C).
exists p,len;exact(conj(Incl p len R)C).
Qed.
End QsR.

Module Qra.
Import Qwy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qar QhB QT Qd1 QU QbG Qh0 Qan QaJ QaX QaF Qaj QoH QQ QaL Qab Qai Qcu QJ QaV Q3l QWr QXh QcVg QkK Q3t QcJ Qh4 Qaa Qag QY QN QG Qba Qd0 Qct QcPX QcPV QhQ QiF QcPU QdC QcPW Qaz Qmq QcVc Qp7.
Import QcVh Qi4 QfY Qdg BBCopy Qlx QiR QbB Qa4 Qbe Qac.
Import QcK6 QsR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Definition YiVd(start s:state 64 F)lower:=
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->YdD L s a lower ->L a ->forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->evaluate(YfL,ep)=(None,b) ->G ep ->
(exists pre,QbB.driver_prefix s pre/\Yao Yar pre=true/\
lower+1<=clock pre/\Yl a=Yl pre/\YbR start pre/\
Yi07 pre bs tx msg fence first) /\
YiVX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->YHk(w2n op) ->~(w2n op=71/\Ym5 owns a) ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)) ->
Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdD L s a lower ->L a ->
(List.In(w2n op)Yfw ->YiG4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower) /\
(~List.In(w2n op)Yfw ->
(exists pre,QbB.driver_prefix s pre/\Yao Yar pre=true/\
lower+1<=clock pre/\Yl a=Yl pre/\YbR start pre) /\
((w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) ->Yd8 a) /\
((w2n op=82 \/w2n op=83) ->forall ev,YF a ev ->YKj(memory a)ev=true))).

End Driver.

Theorem YiVe input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)root site head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YhA start pl ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
Ygm start root site ->reached QG.entry_call start root site ->
reached root site driver head ->w2n msg+176<=w2n packet ->
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
(forall ev,YF head ev ->Ybi head ev 16=0) ->Ym5 owns head ->
YiVd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start head lower ->
YiVZ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns head lower.
Proof.
intros D start U P Digit Nib Sponge Bl Floor Arr Packet Root Head Room Sub KeyEnd Geo EmptyHead TargetHead(Finish&Other).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Root Head))as Mhead.
split.
{ intros a b At Done E Cut Origin Start ep Epi Kind Arm Ge Protected Path Restore All.
destruct(Finish a b At Done E Cut Origin Start ep Epi Kind Arm Ge)as((pre&_&_&_&Same&Bank&Seed) &Calls).
pose proof(YiVY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start a ep lower
M0(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Head At)) (path_mapped _ _ _ _ Mhead At)ltac:(destruct Start as(_&ev&rec&Fr&Small&Gap&Ev&Cur&Empty&_);exact Empty)
(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Path Restore All
(fun en Entry=>Yi08 start pre a ep en bs tx msg fence first
(proj1(path_mapped _ _ _ _ Mhead At))Same Bank Seed Epi Kind Entry Protected)Calls)as Body.
pose proof(YQ _ _ _ _ Epi(path_mapped _ _ _ _ Mhead At))as Mep.
pose proof(YiVM bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ep b lower
Mep(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Arm Cut Ge Body)as End.
exact(conj(proj1 End)(or_intror End)). }
intros a b op At Fetch No E Time Origin Live.
pose proof(Yn _ _ _ _ _ _ Head At)as Route.
destruct(classic(Ykf op))as[Ar|NotAr].
{ exact(YiFw input ctxt s0 k bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b op
D M0(Yn _ _ _ _ _ _ Root Route)Ar Fetch E Digit
ltac:(apply Sub;left;left;left;right;right;right;right;right;auto)Bl Floor Arr Live). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(YiFu bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start a b
M0(Yn _ _ _ _ _ _ Root Route)Fetch E(fun x len X=>Sub x len(or_introl X))Geo Live). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(YiFy input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)
D M0(Yn _ _ _ _ _ _ Root Route)Fetch E(fun x len X=>Sub x len(or_introl X))KeyEnd Geo Live). }
pose proof(YgCu a op NotAr Hash Temp No)as Cases.
assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
destruct(classic(w2n op=71/\Ym5 owns a))as[(Byte&Identified)|Missing].
2:{ assert(Operands:forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)).
{
intros ev Active;destruct(Yesq a op ev No Active)as(Enough&Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Different:Yy a<>Yy head).
{
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
assert(Active:forall ev,YF a ev ->YF head ev)by(unfold YF;now rewrite Gl).
destruct Live as(_&ev&rec&Fr&Small&Gap&St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold Ybi,Yj;rewrite Mem;exact(EmptyHead ev(Active ev Ev)).
- intros frame Ef;destruct(TargetHead frame(Active frame Ef))as(current&target&Fit&Link&Field&Q).
exists current,target;unfold Yj in*;now rewrite Mem. }
destruct(Other a b op At Fetch No NotAr Hash Cases Missing Operands Different E Time Origin Live)as(Write&Read).
destruct(classic(List.In(w2n op)Yfw))as[Writer|Reader].
{ exact(YiG7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns a b op lower Fetch
(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Root Route)) (Sub _ _(or_intror(conj eq_refl eq_refl)))Room
(Write Writer)E Time Live). }
destruct(Read Reader)as((pre&Prefix&On&Cut&Eq&Bank) &Copy&Store).
assert(Kind:Ymr a(w2n op)).
{ unfold Ymr.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C(Copy C))|right;right;right;right;exact(conj S(Store S))].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
refine(YiFx input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)
D M0(Yn _ _ _ _ _ _ Root Route)_ E(fun x len X=>Sub x len(or_introl X))KeyEnd Geo Live).
intros hp Ptr Max Stack.
destruct(YiVb input ctxt s0 k head pre a b lower(w2n op)hp D M0 U P
(Yn _ _ _ _ _ _ Root Head)At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(Post&Keys&W).
split;[exact Post|split;[exact Keys|]].
intros addr Low _ End;apply W;lia. }
exact(YiVc input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns root site a b op
D U P Digit Nib Sponge Bl Floor Arr Packet Root Route Room Sub KeyEnd Geo Fetch Byte Identified E Time Live).
Qed.
End Qra.

Module Qjf.
Import QY QtQ Qfn QcVL QcVM QcKP QcVX QqW Qe7 Q0o Qs6 QkC QcK8 Qcm Qcy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import BBCopy QfY QiF Qdg QhB Qd1 QU Qh0 QaJ QaX Qbe QaF QoH QbB Qa4 QaL Qcu QJ Qag Qra QcKA Qmq Qp7 Qkt QcPX QkK QcJ QN QG Qba Qlx Qct.
Import Qiv QcKB QaR QhQ QaA Qar QdC Qaz Qan QcKC Q1q Qso QiI Qgd Qcg Qac QPH Qe4 Qlg QQ QcPZ Qov QcPS Qaa QuG Qb8 Qj1 QrS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YiVf {F}(Live:state 64 F->Prop)head bs msg x:=
payment_history Live head x/\YoI head bs msg x.

Definition Yhf {F}(start head:state 64 F)bs pl rows n bo arr tx log buf msg fence first(Live:state 64 F->Prop)x:=
(YbR start x/\Ynr bs tx msg fence first x) /\
payment_packet start bs tx msg fence first x/\(YoI head bs msg x/\Yj x msg 32=Yj head msg 32) /\
(QbB.driver_prefix head x ->Live x ->forall a,Yl a=Yl x ->
receipt_journal a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).

Definition YiVg {F}(start:state 64 F) (lower:N) :=
forall head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes(owns:word 64->N->Prop),
let Live:=fun s:state 64 F=>(Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s) /\Ycj s in
reached QG.entry_call start driver head ->
YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
(forall x,reached driver head Yca x ->Ybt x log) ->
Y7 head bs tx msg fence first owns ->Yi4 head msg owns ->
(forall child,YF head child ->Ybg head child msg) ->
(Yne(Yc4 head) ->YoI head bs msg(Yc4 head)) ->
Ykb head lower Live ->
(YiLN head(lower+1)bs tx msg fence first Live/\
YiLQ start head(lower+1)bs tx msg fence first Live pl rows n bo arr log buf/\
Yi17 start head(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(fun x=>payment_history Live head x/\Ynr bs tx msg fence first x/\YoI head bs msg x) /\
YiHI start head(lower+1)bs tx msg fence first(payment_history Live head)pl rows n bo arr log(BuilderKeyBuffer buf)) ->
(YiUX start head(lower+1)bs tx msg fence first(payment_history Live head) ->
YiGD start head(lower+1)bs tx msg fence first(YiVf Live head bs msg)) /\
(((YiEx start head(lower+1)bs tx msg fence first(YiVf Live head bs msg) ->
Yi0h start head(lower+1)bs tx msg fence first(YiVf Live head bs msg)) ->
Yi0e start head(lower+1)bs tx msg fence first(YiVf Live head bs msg)) ->
forall x,live_history Live head x ->Yao Yar x=true ->
lower+1<=clock x ->
Yhf start head bs pl rows n bo arr tx log buf msg fence first Live x).

Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.

Definition YiVh(start s:state 64 F)lower:=
Ykb s lower L/\
(YiLQ start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf/\
YiHL start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) /\
YiUX start s(lower+1)bs tx msg fence first(payment_history L s) /\
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->YdD L s a lower ->L a ->forall ep,evaluate(Qd1.epilogue_call,a)=(None,ep) ->
eval ep YkW=Some(ValWord(n2w 0)) ->evaluate(YfL,ep)=(None,b) ->G ep ->
YiVX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) /\
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->YHk(w2n op) ->~(w2n op=71/\Ym5 owns a) ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)) ->
Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdD L s a lower ->L a ->
(List.In(w2n op)Yfw ->Y7N bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).

Lemma YiVi(start s:state 64 F)lower:
code start=Yi ->reached QG.entry_call start driver s ->
(forall ev,YF s ev ->Ybi s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ym5 owns s ->
YzX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
Ykb s lower L ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->YHk(w2n op) ->~(w2n op=71/\Ym5 owns a) ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)) ->
Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdD L s a(lower+1) ->L a ->
(List.In(w2n op)Yfw ->Y7N bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
YiLN s(lower+1)bs tx msg fence first L.
Proof.
intros Code At Empty M Own Room Target Balance Fuel Dispatch.
pose proof(YiGA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower
M Own Room Empty Target Balance Dispatch)as Regions.
assert(Pass:YiLN s(lower+1)bs tx msg fence first L).
{ intros x Past On Time Lx Hist a u op Eq Here Fetch No Writer Call BoundU.
assert(Copy:(w2n op=60 \/List.In(w2n op)YmX) ->Yd8 a).
{ intro Need;exact(proj1(YGa start a x Code
(Yn _ _ _ _ _ _ At Here)Eq(Fuel x Past On ltac:(lia)Hist a op Eq Here Fetch(or_intror Need)))). }
split;[|exact Copy].
refine(Regions a u op Here Fetch No Writer Call ltac:(lia)
(ex_intro _ x(conj Past(conj On(conj Time(conj Eq Hist)))))
(YiG5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x a Eq Lx)_).
revert Copy Writer;generalize(w2n op);clear - a;intros v Copy Writer.
unfold YNI.
destruct(classic(v=60 \/List.In v YmX))as[Special|Ordinary].
- specialize(Copy Special);tauto.
- cbn in Writer,Ordinary|-*;intuition congruence. }
exact Pass.
Qed.

Lemma YiVj(start s:state 64 F)lower:
YiVg start lower ->code start=Yi ->reached QG.entry_call start driver s ->
YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
(forall x,reached driver s Yca x ->Ybt x log) ->
Y7 s bs tx msg fence first owns ->Yi4 s msg owns ->
(Yne(Yc4 s) ->YoI s bs msg(Yc4 s)) ->
(forall child,YF s child ->Ybg s child msg) ->
(forall ev,YF s ev ->Ybi s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ym5 owns s ->
YzX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
Ykb s lower L/\
(YiLQ start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf/\
YiHL start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) /\
YiUX start s(lower+1)bs tx msg fence first(payment_history L s) ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->YHk(w2n op) ->~(w2n op=71/\Ym5 owns a) ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)) ->
Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdD L s a(lower+1) ->L a ->
(List.In(w2n op)Yfw ->Y7N bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
forall x,live_history L s x ->Yao Yar x=true ->lower+1<=clock x ->
Yhf start s bs pl rows n bo arr tx log buf msg fence first L x.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(Fuel&Move&Step)Dispatch.
destruct Move as(Packet&Access).
destruct(YiHM start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L At
ltac:(pose proof(proj1 Geo);lia)
(fun x H=>Yej x bs tx msg fence first _ owns(proj1(proj1(proj1 H)))Sub)Access)as(LoadAt&Edges).
pose proof(YiVi start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
destruct(Seed s bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Links0 Initial Fuel(conj Pass(conj Packet(conj LoadAt Edges))))as(Build&Prefix).
pose proof(YiGH start s lower bs tx msg fence first L Fuel)as OldMeter.
assert(Meter:YiFr start s(lower+1)bs tx msg fence first(YiVf L s bs msg)).
{ intros x y j Past On Run Next Lx Ly;exact(OldMeter x y j Past On Run Next(proj1 Lx) (proj1 Ly)). }
pose proof(YiGF start s(lower+1)bs tx msg fence first(YiVf L s bs msg)
(fun y H=>ex_intro _ owns(proj1(proj1(proj1(proj1(proj1 H))))))Meter(Build Step))as Other.
pose proof(YiGB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower(YoI s bs msg)
M Own Room Empty Target Balance
Dispatch Other)as Ready.
assert(Reduce:(YiEx start s(lower+1)bs tx msg fence first(YiVf L s bs msg) ->
Yi0h start s(lower+1)bs tx msg fence first(YiVf L s bs msg)) ->
Yi0e start s(lower+1)bs tx msg fence first(YiVf L s bs msg)).
{ intro Lift;exact(YiFs start s(lower+1)bs tx msg fence first(YiVf L s bs msg)Meter(Lift Ready)). }
exact(Prefix Reduce).
Qed.

Lemma YiVk(start s:state 64 F)lower:
YiVg start lower ->code start=Yi ->reached QG.entry_call start driver s ->
YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
(forall x,reached driver s Yca x ->Ybt x log) ->
Y7 s bs tx msg fence first owns ->Yi4 s msg owns ->
(Yne(Yc4 s) ->YoI s bs msg(Yc4 s)) ->
(forall child,YF s child ->Ybg s child msg) ->
(forall ev,YF s ev ->Ybi s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ym5 owns s ->
YzX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
YiVh start s lower ->
YiVd bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(Fuel&Move&Step&Finish&Dispatch).
pose proof(YiVj start s lower Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance(conj Fuel(conj Move Step)) (fun a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O=>
Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(YlD _ _ _ _ O)))as Heads.
split.
- intros a b A Done E Time Origin Live ep Ep Kind Arm Ge.
split;[|exact(Finish a b A Done E Time Origin Live ep Ep Kind Arm Ge)].
destruct Origin as(pre&Past&On&Cut&Same&History).
destruct(Heads pre History On Cut)as((Bank&Keys) &_).
exists pre;exact(conj Past(conj On(conj Cut(conj Same(conj Bank
(Yi0A bs tx msg fence first pre Keys)))))).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live.
pose proof(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live)as Write.
split;[intro I;exact(Write I owns(or_introl eq_refl) (fun _ _ X=>X))|intro Reader].
destruct Origin as(pre&Past&On&Cut&Same&History).
split;[exists pre;exact(conj Past(conj On(conj Cut(conj Same(proj1(proj1(Heads pre History On Cut)))))))|].
assert(Span:List.In(w2n op)YgCi ->
Yd8 a/\forall ev,YF a ev ->YKj(memory a)ev=true).
{ intro Range;exact(YGa start a pre Code(Yn _ _ _ _ _ _ At A)Same
(Fuel pre Past On Cut History a op Same A Fetch(or_introl Range))). }
split;intro Byte;assert(Range:List.In(w2n op)YgCi)by(unfold YgCi;cbn[List.In];intuition congruence).
+exact(proj1(Span Range)).
+exact(proj2(Span Range)).
Qed.
End Driver.
End Qjf.

Module Qu8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QeC QfY QiF Qdg Qar Qb8 QdC Qan QaJ Qbe QaF QbM QoH QaC Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK QJ Qac Qag QtQ QuG Qov Qmq Qjf Qkt Qiv Qso Qlg QqW QuQ Qtx Qj1 QkC QkK QcJ Qcy QaR QN QhQ QG Qba Qaz Qct QrS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.



End Driver.
End Qu8.

Module QcVi.
Import QcUq Qln QwU QcUk Qkn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeC QkN Q8T Qar QgA QkA Qh7 Qfb Qet QaJ Qc4 QaX Qbe Qb4 Qak QbY QaF Qaj QcO QaC QbB Qa4 QQ QaL QbP Qcm Qab QjZ Qzg Qai QaE Qcu QAt QqG QoF Qer Qew QdK Qik QnH QJ Qac Qag QtQ Q7N QqW Q0o Qpu QlZ QHC Qia QyB Qcy Qaa QN QnX QG Qat Qba Qiv QrS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qie QxV.
Local Opaque evaluate Yi guestAst.
Theorem YiVl input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->Yii start cut ->
Yiu start(cut+1) ->
cut+1<=clock head ->
(Yne(Yc4 head) ->YIg head ->
forall ev rec tail,YaK(Yc4 head)ev rec tail ->
YfC bs pl rows n bo arr tx log buf msg fence first(Yc4 head) ((ev,rec)::tail)) ->
Yrk start bs pl rows n bo arr tx log buf msg fence first(Yc4 head).
Proof.
intros D start At U P Ready Auth Prologue Low Head.
pose proof(YiT6 input ctxt s0 k cut head D U P Ready Auth Prologue At Low)as Seed.
pose proof Prologue as Transfers.
pose proof(proj1(Yn1 start cut(cut+1)ltac:(lia)Auth))as Rows.
pose proof(YIB input ctxt s0 k(cut+1)D(YiT _ _ Ready)Rows Transfers U P head ltac:(lia)At)as Root.
pose proof(YiSx input ctxt s0 k cut D U P(proj2 Auth))as Fields.
pose proof(YiT9 input ctxt s0 k cut D U P
(YiSu input ctxt s0 k cut D U P Ready
(YiSw input ctxt s0 k cut _(fun ev a H=>or_introl H)D Fields))
(YiT _ _ Ready)Rows Transfers head At Low)as RootPlace.
exact(YiRo input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first
D At U P ltac:(lia)Root RootPlace Seed Head).
Qed.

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
Import ListNotations.
Import QaA QeC QcM Qjg QhF QfJ Qar Qxs Qb5M QaC QaL Qcm Qai Qb4C Qer Qew QdK Qik QJ QtQ Qfy QcKT QqW Qie Qia QcT1 QaI Qb4y Qaq Qas QG Qad QcL QcVA QhH.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QuQ QxV.
Local Opaque evaluate guestAst.
Theorem YiVm input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->Yii start cut ->
Yiu start(cut+1) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
Y99 start head(cut+1)bs tx msg fence first Live ->
YiRm start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->
YiLQ start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\
YiHL start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Before After Initial Packets Steps.
refine(YiRn input ctxt s0 k head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live D At Before After _ Packets Steps).
intro Time;refine(YiVl input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first D At U P Ready Auth Prologue Time _).
intros Root Fields ev rec tail Chain.
destruct(Initial Time)as[(address&ws&item&Active&Seed&W&Low&Place)|[
(old&ws&item&kb&hp&oldTx&oldMsg&address&Cache&H&Early&Prefix&Place&Gaps&Journal&State)|[(ws&kb&X&Bundle)|Chains]]].
- exact(YiUH(Yc4 head)bs pl rows n bo arr tx log buf msg fence first address ws item _ Active Seed W Low Place Before).
- exact(YiNc old head bs pl rows n bo arr tx log buf msg fence first ws item kb hp oldTx oldMsg address
Root Fields Cache H Early Prefix Place Gaps Journal ltac:(lia)State ev rec tail Chain).
- exact(YiUF head bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Root Fields Bundle ev rec tail Chain).
- exact(Chains ev rec tail Chain).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi7 QeC Qi4 QiF Qar Qau QgA Qh7 Qfb Qet Qan QaJ QZ Qc4 QaX Qbe Qb4 QfN Qak QbY QaF QbM Qaj QcO QaC QkU QbB Qa4 QQ QaL QbP Qab QjZ Qai Qcz QaE Qcu QqG Qer Qew QdK Qik QJ Qac Qag QtQ QxL QcVB QcL2 Q7N QqW Q0o Qpu QlZ Qie QuQ Qia QcVC QcVD QeN Qkm Qaa QaR QN QG Qat Qba QoN Qav Qiv QyB QnZ QcM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Import QcVE QxV.
Local Opaque evaluate Yi guestAst.
Theorem YiVn input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->Yii start cut ->
Yiu start(cut+1) ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
Y99 start head(cut+1)bs tx msg fence first Live ->
YiUQ start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->
YiLQ start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\
YiHL start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Packets Steps.
exact(YiVm input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first Live
D At U P Ready Auth Prologue Before After Initial Packets
(YiUR input ctxt s0 k head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live
D At U P Front Before After Steps)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeC Qi4 QfY Qar Qan QaJ Qc4 QaX Qbe Qb4 Qak QaF QbM Qaj QaM QcO QaC QbB Qa4 QQ QaL Qcm Qab Qai QaE Qcu Qer Qew QdK Qik QnH QJ Qac QtQ Qov Qiv QqW Q0o Qie QuQ QcVE Qcf QN QG Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Import Qtx QxV.
Local Opaque evaluate Yi guestAst.
Theorem YiVo input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->Yii start cut ->
Yiu start(cut+1) ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
Ykb head cut Live ->Y99 start head(cut+1)bs tx msg fence first Live ->YiUT head(cut+1+1)Live ->
YiUS start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->
YiLQ start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\
YiHL start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Fuel Packets Buff Steps.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
exact(YiVn input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first Live
D At U P Ready Auth Prologue Front Before After Initial Packets
(YiUU start head cut bs pl rows n bo arr tx log buf msg fence first Live M Fuel Buff Steps)).
Qed.
Theorem YiVp input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->
setter_tables_from start(cut+1) ->Yii start cut ->
Yiu start(cut+1) ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->
Ykb head cut Live ->
(forall high,cut<=high ->
(YiLQ start head(high+1+1)bs tx msg fence first Live pl rows n bo arr log buf/\
YiHL start head(high+1+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live) ->
Y99 start head(high+1)bs tx msg fence first Live/\
YiUT head(high+1+1)Live/\
YiUS start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live) ->
YiLQ start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\
YiHL start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Fuel Rule.
enough(All:forall(budget:nat)high,cut<=high ->clock head<high+1+N.of_nat budget ->
YD QG.entry_call start(high+1) ->
YC QG.entry_call start(high+1) ->
YiLQ start head(high+1)bs tx msg fence first Live pl rows n bo arr log buf/\
YiHL start head(high+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live)
by exact(All(N.to_nat(clock head))cut ltac:(lia)ltac:(lia)U P).
induction budget as[|budget IH];intros high H Size Uh Ph.
- split.
+intros x y j Past On Run Next Lx Hx Ly Low.
pose proof(YaE _ _ _ _(Yck head x Past))as Le.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T;lia.
+intros x Past On Time.
pose proof(YaE _ _ _ _(Yck head x Past));lia.
- destruct(Ycu _ _ _ Uh Ph)as(Up&Sp).
destruct(Rule high H(IH(high+1)ltac:(lia)ltac:(lia)Up Sp))as(Packets&Buff&Steps).
refine(YiVo input ctxt s0 k head high bs pl rows n bo arr tx log buf msg fence first Live
D At Uh Ph(setter_tables_up _(cut+1) (high+1)ltac:(lia)Ready)_(Y4f _(cut+1)(high+1)ltac:(lia)Prologue)Front Before After _ _ Packets Buff Steps).
+exact(Yn1 start cut high H Auth).
+intro Time;exact(Initial ltac:(lia)).
+intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
Qed.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QeC QfY QiF Qdg Qar Qb8 QdC Qan QaJ Qbe QaF QbM QoH QaC Qa4 QQ QaL Qcm Qai Qcu Qer Qew QdK Qik QJ Qac Qag QtQ QuG Qov Qmq Qjf Qkt Qiv Qso Qlg QqW QuQ Qtx Qj1 QkC QkK QcJ Qcy QaR QN QhQ QG Qba Qaz Qct QrS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qu8 QxV.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>Ybs s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycj s.
Lemma YiVq(start s:state 64 HostMemory.HostMemory)lower:
(forall high,lower<=high ->YiVg start(high+1)) ->code start=Yi ->reached QG.entry_call start driver s ->
YhA start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->
w2n(YE bs)+64<=w2n arr+128 ->YbM bs tx log bo arr floor ->
(forall x,reached driver s Yca x ->Ybt x log) ->
Y7 s bs tx msg fence first owns ->Yi4 s msg owns ->
(Yne(Yc4 s) ->YoI s bs msg(Yc4 s)) ->
(forall child,YF s child ->Ybg s child msg) ->
(forall ev,YF s ev ->Ybi s ev 16=0) ->
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ym5 owns s ->
YzX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->
Ykb s lower L ->
YiUX start s(lower+1)bs tx msg fence first(payment_history L s) ->
(forall a b(op:word 8),reached driver s YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->~Ykf op ->w2n op<>64 ->YHk(w2n op) ->~(w2n op=71/\Ym5 owns a) ->
(forall ev,YF a ev ->YtP(w2w op)<=Ybi a ev 16/\(Ybi a ev 16=0 ->w2n op=71)) ->
Yy a<>Yy s ->evaluate(YA,a)=(None,b) ->lower<=clock b ->YdD L s a(lower+1) ->L a ->
(List.In(w2n op)Yfw ->Y7N bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->
forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->Yii start lower ->
Yiu start(lower+1) ->
w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(lower+1<=clock s ->storage_entry s bs pl rows n bo arr tx log buf msg fence first) ->
(forall high,lower<=high ->
(YiLQ start s(high+1+1)bs tx msg fence first L pl rows n bo arr log buf/\
YiHL start s(high+1+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) ->
(forall x,live_history L s x ->Yao Yar x=true ->high+1+1<=clock x ->
Yhf start s bs pl rows n bo arr tx log buf msg fence first L x) ->
YiLN s(lower+1)bs tx msg fence first L ->
YiUS start s(high+1)bs pl rows n bo arr tx log buf msg fence first L) ->
YiLQ start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf/\
YiHL start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step Dispatch input ctxt s0 k D Eq U P Ready Auth Prologue Front Before After Entry Rule.
subst start.
refine(YiVp input ctxt s0 k s lower bs pl rows n bo arr tx log buf msg fence first L
D At U P Ready Auth Prologue Front Before After Entry Fuel _).
intros high H Pair.
assert(Heads:forall x,live_history L s x ->Yao Yar x=true ->high+1+1<=clock x ->
Yhf(set_clock k s0)s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(YiVj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns
(set_clock k s0)s(high+1) (Seed high H)Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _(conj _(conj Pair _))_).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros x y j Past On Run Next Lx Ly Time;exact(Step x y j Past On Run Next Lx Ly ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Cut&Same&Hist)Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(Earlier:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)
(ex_intro _ pre(conj Past(conj On(conj Earlier(conj Same Hist)))))Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
split;[intros x Hist On Time;exact(proj1(proj2(Heads x Hist On Time)))|].
split;[|exact(Rule high H Pair Heads(YiVi bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(set_clock k s0)s lower Code At Empty M Own Room Target Balance Fuel Dispatch))].
intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e&r&tail&root&stack&Exec&_&_&_&_&Buf&_).
change(Yad(Yl a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YF in E,Active.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in Active;injection Active as<-;exact Buf.
Qed.
End Driver.
End QcVi.

Module QzY.
Import Qni Qux Qdr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qir QZ6 QOu Qw3 QbmC QNC QbMS Qar QT Qah QU QbEV QeZ QaJ Qf5 QaC QaU QbES QQ Qbm QaE Qcu Qcg QJ Qac Qag QhH Qvu Qoy Qiu QmS QN Qat QEo Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).
Lemma YiVr(s u:S)op bs pl rows n bo arr tx log buf msg fence first ws kb X:
let Q:=fun x=>Ydp cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,u) ->
(forall h t r,reached YA s(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(Yh(Yaz op),h)=(r,t) ->
Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->(Q t/\Qdr.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycj t)) ->
Q u/\Qdr.account_snapshot s u bs tx.
Proof.
intros Q M Before After K Fetch Call Step.
split.
{ refine(YiTL cacheTag s u op bs pl rows n bo arr tx log buf msg fence first ws kb X M Before After K Fetch Call _).
intros h t r At Eq Run Flow End.
destruct(Step h t r At Eq Run Flow End)as((P&_) &Err);exact(conj P Err). }
destruct(YaN YI YA s)as(j&W).
pose proof(YiO _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya0 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya0;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(Ya0 s(n2w op))=Yi)by exact(proj1 M).
destruct(Yhj s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached YA s(Yh(Yaz op))h/\
Yl h=Yl s/\evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfZr _ s _ z op rv C Cen Hop DL Run)|exact(YfZY _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(YdZ s t(set_locals(locals s)z)bs tx Fin
(proj2(proj1(Step h t _ At En Hr I(fun _ _=>Fin))))).
- assert(Body:exists h t,reached YA s(Yh(Yaz op))h/\
Yl h=Yl s/\evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfZs _ s _ z op exn C Cen Hop DL Run)|exact(YfZZ _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as((Layout&Snap) &Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YQ _(Ya0 s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YhZ t entry ev rec(f_equal(@Yy _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Ytt entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
refine(YdZ s last u bs tx End _).
refine(Yci s entry last bs tx(YdZ s t entry bs tx Fin Snap)_).
exact(Y1w cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X entry last
(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)
D B(fun a Bound=>Words a ltac:(lia))).
Qed.
End TrackCache.
End QzY.

Module QcVj.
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
Import QaA QbaW Qar QY QT QU QrP QZ QaC QQ Qab QJ QcTe QcUy Qdr QbL0 QiX Qbj QaI QN Qaq QG Qaz QaQ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma region_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp reg len:
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
YS bs pl rows n bo arr tx log builder fence first reg len ->
w2n bs+80<=w2n reg ->w2n reg+len<=w2n tx ->
(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n reg \/w2n reg+len<=w2n a) ->memory t a=memory s a) ->
Qdr.account_snapshot s t bs tx.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&W&Group&_)
H D B Own Before After Keep.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
refine(Y25 s t bs tx hp old D B Bl _ _).
- intros i J;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Str b size Seg)as(_&_&End).
pose proof(proj2(proj1 Group r I)reg len b size Own Seg)as Apart.
unfold YB in Cell;unfold YU in Apart;apply Keep;lia.
Qed.

Theorem YiVs {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:
mapped start ->Ybw s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yh guestFn_jdel)s/\
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->
Yam t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Qdr.account_snapshot s t bs tx.
Proof.
intros Ms(prior& (rn&N&_&D&_&R&O&_) &_)Before After Slot T K Cases Post.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YDf QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)
as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgXG s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(Yci s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YJ R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YdZ en fin t bs tx Ft _).
refine(YiTh en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Build_record_table 64 52 56 8)tab rv Pen
ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te _).
left;exists(YE bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfsW QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(region_snapshot s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YJ R H Dom Byte Own Before After _).
intros a _ _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
+destruct(YgXG s en bs tx log msg fence first hp next _ rn tab owns
M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(Yci s en t bs tx
(region_snapshot s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YJ R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(YdZ en fin t bs tx Ft _).
refine(YiTh en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Build_record_table 64 52 56 8)tab rv Pen
ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te _).
now right.
Qed.
End QcVj.

Module QcVk.
Import Qzw.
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
Import QgG QbJ Qbg QaB QDI QbMu QbHl QbEg QbMs QdZ Qar QT QU QtB QdI QIz QrX Qvz QrP Qmy Qh3 QaC QQ Qa8 Qbc Qaw Qab QE9 QiA Qaf Qao QbL6 QJ Qgr QcVj Qdr Qaa QaI QN Qa2 QG Qaz Qby QFg Qad Qay Qamn Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.


Import list.
Import alist.




Lemma YiVt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YdH s t(w2n buf)52 ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->
Qdr.account_snapshot s t bs tx.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp&old&fresh&warm&H&_).
refine(region_snapshot s t bs pl rows n bo arr tx log builder msg fence first hp buf 64 RM H D B _ Low High _).
- left;apply active_key_region.
- intros a End Away;apply W;lia.
Qed.
Theorem YiVu {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:
let args:=Yfy2::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ya u(strlit "k")(YE bs) ->
Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->Qdr.account_snapshot u t bs tx.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbC _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2u _ _ _ _ _ Call))). }
pose proof(YP _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeXU u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfy1 u f Yfy2 rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcN u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(Yci u en _ bs tx(YdZ u u en bs tx eq_refl(Yjj u bs tx))_).
refine(YdZ en z(empty_locals(set_locals(locals u)z))bs tx eq_refl _).
refine(YiVs start en z bs pl rows n bo arr tx log buf msg fence first
floor kbuf address lo L tab v M Inp Before After Slot T K _(Ycl(empty_locals(set_locals(locals u)z))z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(QiA.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXW)as ->.
destruct(Yfsc false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXX)as ->.
right;exact(conj Visit Body).
Qed.
Theorem YiVv {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:
let builder:=BuilderKeyBuffer buf in
let P:=fun s=>Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start Yz4 e ->
Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(Yz4,e)=(Some(panSem.Return ret),t) ->
Yam t bs pl rows n bo arr tx log builder msg fence first ->Qdr.account_snapshot e t bs tx.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite YEN in Hi;lia).
cbn[Yz4 Yh guestFn_set_transient_storage body]in Run.
destruct(Ywr Yz4 e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qh3.lookup_body e _ _ _ _ _ _ _ _ C En1 YeXa)as ->.
destruct(Yjp(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YEU(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Ywr _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yc2 _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(YbQ 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YEa e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
pose proof(YiVt e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia)
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W R)as Pair2.
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with|-Qdr.account_snapshot _ ?last _ _=>
pose proof(Ycl last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;
refine(YdZ e t2 last bs tx eq_refl _)end.
destruct(YfiN _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(Yci e x2 t2 bs tx Pair2 _).
exact(YiVu start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey Tables2).
- pose proof(Yc2 _ _ _ _ C Ln)as C2.
destruct(Ywr _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdT(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaD(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y8r _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YnF in D.
injection D as<-;injection E as<-;apply YeN3;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yab h(n2w 32)));lia. }
set(stop:=Yab h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(Yww x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yab;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with|-Qdr.account_snapshot _ ?last _ _=>
pose proof(Ycl last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;
refine(YdZ e t4 last bs tx eq_refl _)end.
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(Yci e x2 t4 bs tx Pair2 _).
refine(Yci x2 x5 t4 bs tx _ _).
+pose proof R2 as(_& (_&_&_&_&_&RM2&_) &_).
pose proof R5 as(_& (_&_&_&_&_&RM5&_) &_).
refine(region_snapshot x2 x5 bs pl rows n bo arr tx log builder msg fence first h log YJ RM2 _(eq_trans D5 D4') (eq_trans B5 B4)ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After(fun a E _=>Keep a E)).
unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+exact(YiVu start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QcVk.

Module QcVl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QiV Qeo Qbg QbMy Qxf QOu QbMw QDI QbHk QbMv QbHn QbNQ QbHm Qar QY QT Qa3 QAT QrP QZ Qap Qh3 QaC QaU Qoo QQ Qa8 QCY Qe8 Qab QdW QiA Qcg QJ Qag QQ2 QcVk QcVj Qdr QhT Qb4z Qaa QN Qaq QvN Qa2 QG QEo Qaz Qby Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiVw {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r:
let builder:=BuilderKeyBuffer buf in
let Q:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(YEv ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab) ->
Ya3 h ev rec ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
Q t/\Qdr.account_snapshot h t bs tx/\(forall a,Yfzl bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory h a) /\Ya3 t ev rec.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_&
(hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
assert(Adr:YB tx 72(tx+n2w 64)%w)by(unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Yfzl bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YB in Cell;change scratchStart with 2952790016;change(w2n Yz)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\Qdr.account_snapshot h x bs tx/\(forall a,Yfzl bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\Ya3 x ev rec).
assert(Move:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Ptr&_).
refine(Yci h x y bs tx PairX
(region_snapshot x y bs pl rows n bo arr tx log builder msg fence first top log YJ RM Ptr D B
ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After _)).
intros a _ _;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(YhZ x y ev rec E Current)]. }
refine(YyO x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(Y0G(Yh guestFn_op_tstore)h P Move YKl _ M tstore_checked r t
(conj Rows(conj(Yjj h bs tx)(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YKl in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yzb f=true \/f=strlit "charge_gas").
{ unfold YtO in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcH f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytg;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YDi _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Ptr&_&MaxX&_).
refine(Yci h x z bs tx PairX
(region_snapshot x z bs pl rows n bo arr tx log builder msg fence first top log YJ RM Ptr D B
ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After _)).
intros a End _;apply LowW;exact(N.le_trans _ _ _ End MaxX). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(Yww x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybx key 7 f((proj1(forallb_forall _ _))Check f(YA3 f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Yc2 _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbQ 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YwS guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YGH;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(YfyD x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Ptr&_).
refine(Yci h x z bs tx PairX
(YiTT x z bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D B _)).
intros hi a _ L0 _ _ _;apply Words;right;lia.
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*apply(Yfzk x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeXj h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
pose proof(Yfzk x z ev rec Fr Current(YfiL x z args b ls rt o C En Body)
(YfiP h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:YeH(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcF _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QvN.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qh3.lookup_body _ _ _ _ _ _ _ _ _ C En YeXk)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
destruct(Yfy5 start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(QiA.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfzm bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So
(YcN x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
refine(Yci h x z bs tx PairX _).
refine(Yci x en z bs tx(YdZ x x en bs tx eq_refl(Yjj x bs tx))_).
exact(YiVv start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(QiA.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk)So
(YcN x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body RMz).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QcVl.

Module QcVm.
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
Import extra.
Import QaA QbqK QbqJ QbMS QDI Qar QY Qkv QGW QAT QGa QrP QaJ Qap QwN QEe QaC QQ Qab Qcg QJ Qgr Qag QQ2 QxL QcVl Qdr QaI QN QG QaQ Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition dispatch_snapshot {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(y:state 64 F):=
Yam y bs pl rows n bo arr tx log builder msg fence first/\
Qdr.account_snapshot s y bs tx.

Lemma YiVx {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let Q:=dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first in
forall x y,YSY x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y.
Proof.
intros Q;intros x y[F0|(_&D0&B0&Keys&_)]Mem(RM&Snap).
- split;[exact(Ycl x y _ _ _ _ _ _ _ _ _ _ _ _ F0 RM)|exact(YdZ s x y bs tx F0 Snap)].
- split.
+exact(proj1(Yh67 bs pl rows n bo arr tx log builder msg fence first x x y
(conj RM(Yh60 x x bs tx msg eq_refl))D0 B0(fun key J=>Keys key(in_or_app _ _ _(or_introl J)))Mem)).
+refine(Yci s x y bs tx Snap
(Y5o x y bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D0 B0 _)).
intros a _ End _ _;exact(Mem a End).
Qed.

Theorem YiVy input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo items:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start YA s ->
w2n log+YJ<=w2n tx ->
YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya3 s ev rec ->
Yaw s ->
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
eval s Yaq=Some(ValWord(n2w 93)) ->
evaluate(YA,s)=(None,t) ->
Qdr.account_snapshot s t bs tx.
Proof.
intros builder D start M Site After Fr Gap Lim Live Links Rows Fetch Run.
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof(Yfr input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
rewrite Bs in B;injection B as<-.
destruct(Ylp input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&K0).
rewrite Bs in B;injection B as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Journal BT)as KeyGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(Q:=dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first).
pose proof(YiVx s bs pl rows n bo arr tx log builder msg fence first)as Keep.
assert(Result:Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Q t/\Ya3 t ev rec).
2:{ exact(proj2(proj1(proj2 Result))). }
refine(Y7P Q Keep QG.entry_call start s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
ltac:(cbn;auto 9)Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRQ h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRS h bs pl rows n bo arr tx log builder msg fence first ev kb
(YRR h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YhZ s h ev rec(f_equal(@Yy _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YJ<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(YiVw start h y bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo items ev rec kb r
M Hit Ready(proj1 Stack)Fr Gap
ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)
as(Ry&Snap&Same&St).
split;[exact Ry|split;[|exact St]].
pose proof Ry as(_& (_&_&_&_&_&RB&_) &_).
exact(conj RB(Yci s h y bs tx(YdZ s s h bs tx Eq(Yjj s bs tx))Snap)).
Qed.
End QcVm.

Module QcVn.
Import QcUy Qdr Qgr QaI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmG QaB QjA Ql7 QGb Qjg QbHK Qar QY QT QU QcA QZ Qap QQ QgD QbP Qbn Qac Qbz Qbo Qmc QN Qas QaQ Qc0 QhR Qad Qcp Q63 Qae Q1S.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import alignment.
Theorem YiVz {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first r addr ret:
YH ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Qdr.account_snapshot s t bs tx.
Proof.
intros Fr C M Ev S168 S152 Addr Run.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
refine(YdZ s fin t bs tx FrT _).
refine(Yci s en fin bs tx(YdZ s s en bs tx eq_refl(Yjj s bs tx))_).
refine(YiTg en fin bs pl rows n bo arr tx log builder msg fence first true
(Build_record_table 152 20 24 4) (Yx r)rv
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl C) (or_introl eq_refl)S152 M eq_refl _).
left;exists addr,(n2w 1);exact(conj eq_refl(conj eq_refl SetCall)).
Qed.

Theorem YiW0 {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first r addr c ret:
YH ev ->Yam s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Word(Yx r) ->Yj s msg 152=Word(Yx r) ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->Qdr.account_snapshot s t bs tx.
Proof.
intros Fr C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If YI2 YYA panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD(panLang.If YI2 YYA panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
refine(YdZ s u t bs tx EndFrame _).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YI2 eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Yc1 s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(YdZ s fin u bs tx Inner _).
refine(Yci s en fin bs tx(YdZ s s en bs tx eq_refl(Yjj s bs tx))_).
exact(YiVz en fin ev bs pl rows n bo arr tx log builder msg fence first r addr rv Fr
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl C)M Ev S168 S152 eq_refl WCall).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(Yjj s bs tx).
Qed.

Lemma YiW1 {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b c ck:
mapped s ->Ycc o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YDU ck,s)=(None,t) ->Qdr.account_snapshot s t bs tx.
Proof.
intros M(N&Ix&LF&LH)Addr Cw E.
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YxN s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj s ev 168=Word(Yx a))by(rewrite TA;apply Ybp).
assert(S152:Yj s msg 152=Word(Yx a))by(rewrite TA,(proj1 Links);apply Ybp).
destruct(Yc1 s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,Cw;rewrite Addr,Cw in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(YdZ s z t bs tx Ft _).
refine(Yci s en z bs tx(YdZ s s en bs tx eq_refl(Yjj s bs tx))_).
exact(YiW0 en z ev bs pl rows n bo arr tx log builder msg fence first a(ev+n2w 240)%w c rv Fr
(Ycl s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152 eq_refl eq_refl Body).
Qed.
End QcVn.

Module QcVo.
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
Import Qjl Q9L Qir Ql7 QcM Qjg QhF Qw3 QbbX Qcw Qar QT Qah QU QRe Qan QaJ QSs Qaj QQ QbT QsN QnT QwZ Q47 QR1 QVn Qab Qai Qmt Qaf QJ Qcd Qgr Qnx Qaa Qbj QaI QaR QMy QN Qaq QG Qad Qbp Qxe.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Lemma YiW2(base:word 64)input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_get_account)s ->
Ya9 start base ->owns base 40 ->
w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
YGj(Yh guestFn_get_account)s
(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns/\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm&Ro&Fz)Read.
destruct(Yf5x input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl&Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(YhyO input ctxt initial k sys after_block_read en D Sys
(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.

pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(h&os&fs&ws&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in Hh,H;rewrite H in Hh;injection Hh as<-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxd input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Front NibNow Before Read)
as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
intros a T;rewrite(Keep a(proj1 T)(Yfwu base en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.

Local Lemma tracked_account(base:word 64)input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>Y7 u bs tx msg fence first owns in
reached QG.entry_call start root scope ->
reached root scope(Yh guestFn_get_account)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YG<=w2n bs ->
forall key,(account_key_phase true s tx key/\YeS s bs key \/
Ye2 s tx 8 20 key/\Ye2 s bs 72 20 key) ->Ya s(strlit "addr")key ->
YGj root scope(fun u=>RM u/\RO u/\frozen owns base s u) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Mode Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YLL input ctxt initial k root scope s t ret(fun u=>RM u/\RO u/\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A&B&C);exact(conj(Ycl u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(Yg7 u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live&_);destruct Live as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A&B&C)Fr;split;[exact(YH0 u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(Yti u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(Yfwu base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A&B&C)Opt.
destruct Mode as[(Kp&Kb)|(Kp&Kb)].
2:{ exact(resident_frozen root scope en last s base key v bs pl rows n bo arr tx log builder msg fence first owns
Ms At A B C BsR TxR MsgR(YnC s en tx 8 20 key Fr Kp)
(YnC s en bs 72 20 key Fr Kb)(Ad key Ka)Witness Opt). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(Yif s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(Yfwt base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.

Theorem YiW3 input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_get_account)s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Ya9 start ws ->w2n YG<=w2n bs ->
forall key,(account_key_phase true s tx key/\YeS s bs key \/
Ye2 s tx 8 20 key/\Ye2 s bs 72 20 key) ->Ya s(strlit "addr")key ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycd s ws bs ->Ycd t ws bs/\
YbF t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YEF s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Ymo ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
pose proof Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yam s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Mode Ka
(YiW2 ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)
as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
split.
{ apply(Yhb s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros a L U0;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold YB;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in Low;lia. }
refine(YO2 t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(Yfa2 s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next&N&Grow&_).
unfold Yo in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yis s t hp stop ws item C Grow _ Dom B _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YtL s hp item Ready b len Seg);lia.
Qed.
End QcVo.

Module QcVp.
Import QVt QcVn Qdr QQ2 QaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl Qeo QjA QXV QbHP QZ6 QbV5 QOu Qw3 Q1S QbVJ QDI QbVD QbHK Qar Qe2 QU Qke Qnk Qau Qan QrP QaJ QZ QcH Qaj Qn5 QaC QgL QaU Qbq QqH QdX QQ QbT QbP QeF Qab Qai Qcg QJ Qcd QeI Qac Qag QcVo Qaa QN QkE QG QEo Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YiW4 input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=YA in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq Yxz(panLang.DecCall(if ext then strlit "code" else strlit "a")(YPX ext)(YwD ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yef(effect_function YcH 3)T=true ->
(Yef(effect_function YcH 2)chg=true/\
keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
Ya9 start ws ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
let C:=fun x=>Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first in
let Rows:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(ext=true ->forall en z v aa ak,
reached main sys(YAW ext)en ->Y8 en ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YAW ext,en)=(Some(panSem.Return v),z) ->
lower<=clock z ->Rows en ->C en ->(Ya3 z ev rec/\Rows z/\C z) /\Qdr.account_snapshot en z bs tx) ->
Rows h ->C h ->(Ya3 t ev rec/\Rows t/\C t) /\(Qdr.account_snapshot h t bs tx).
Proof.
intros D start main Shape Ct Ch Sys At Work Bh Sponge U P Run Good Low Before After C Rows Code Init Ch0.
set(Snap:=fun x=>Qdr.account_snapshot h x bs tx).
assert(Advance:forall x y,Rows x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Prior Dom Byte W.
refine(Yci h x y bs tx Prior
(Y5o x y bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
assert(Op:forall x y,Rows x ->Snap x ->Yle x y ->Snap y).
{ intros x y R X(_&D0&B0&W);exact(Advance x y R X D0 B0 W). }
pose proof(Yjj h bs tx)as Start.
assert(Transport:forall x y,Yl y=Yl x ->
(Ya3 x ev rec/\Rows x/\C x) /\(Snap x) ->(Ya3 y ev rec/\Rows y/\C y) /\(Snap y)).
{ intros x y Eq((St&Rx&Cx) &Prev).
split;[|exact(YdZ h x y bs tx Eq Prev)].
split;[exact(YhZ x y ev rec(f_equal(@Yy _)Eq)St)|].
split;[exact(YcN x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rx)|].
exact(Yrd x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Cx). }
assert(Operand:forall x y,Yle x y ->C x ->C y).
{ intros x y(G&Dom&Byte&Keep) (Placed&Cache).
split.
- apply(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Keep;change(w2n Yz)with scratchStart in Max;lia.
- refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dom Byte Keep Cache);
intros;now rewrite G. }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YfgD _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(DoneInv& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[split;[|exact(Op h t Init Start Done)];exact(conj(proj1(proj1(proj2(proj2 DoneInv))))(conj(YyO h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Init)(Operand h t Done Ch0)))|apply(Transport l1 t F1)].
pose proof(Op h u1 Init Start Keep1)as Snap1.
pose proof(YyO h u1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep1 Init)as Rows1.
pose proof(Operand h u1 Keep1 Ch0)as C1.
destruct(YfgG _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(Transport l2 l1 F2).
pose proof(Op u1 u2 Rows1 Snap1 Keep2)as Snap2.
pose proof(YyO u1 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep2 Rows1)as Rows2.
pose proof(Operand u1 u2 Keep2 C1)as C2.
destruct(YfgE _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(DoneInv& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[split;[|exact(Op u2 l2 Rows2 Snap2 Done)];exact(conj(proj1(proj1(proj2(proj2 DoneInv))))(conj(YyO u2 l2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Rows2)(Operand u2 l2 Done C2)))|apply(Transport l3 l2 F3)].
pose proof(Op u2 u3 Rows2 Snap2 Keep3)as Snap3.
pose proof(YyO u2 u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep3 Rows2)as Rows3.
pose proof(Operand u2 u3 Keep3 C2)as C3cache.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ split.
2:{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(Advance u3 l3 Rows3 Snap3 Dom Byte(proj2(proj2(Ys5 chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf)))). }
split;[exact(proj1(Ys5 chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf))|].
split;[|exact(YgM6 ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf C3cache)].
exact(Yfg9 chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Lf Before After Rows3). }
pose proof(Yfg9 chg u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Logic.I Before After Rows3)as Rows4.
pose proof(YgM6 ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I C3cache)as C4cache.
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeG _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YT8 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start Yxz u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "c")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
assert(Snap4:Snap u4).
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(Advance u3 u4 Rows3 Snap3 Dom Byte(proj2(proj2(Ys5 chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I)))). }
pose proof(Yci h u4 u5 bs tx Snap4
(YiW1 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5))as Snap5.
pose proof(YgMG u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")ws item kb
M4(conj N(conj I4(conj LF4(proj2 IS4))))C4cache A4 C4 E5)as C5.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof(YgLv u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")floor kbuf address lo items M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yh0 _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(YwD ext)=Some([(strlit "addr",One)],(YAW ext,YPX ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(YwD ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(YhN(YwD ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Transport last l3 Ft).
pose proof(Yji u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeV en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YAW ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(YcN u5 en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Rows5).
pose proof(Yrd u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Both:(Ya3 z ev rec/\Rows z/\C z) /\Qdr.account_snapshot en z bs tx).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body ltac:(lia)RowsE Cen).
- pose proof(YiTn input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge
(proj1(proj2(proj2(proj2 Ben)))) (ev+n2w 240)%w(or_introl(or_intror(conj Hi Fit)))Kaddr)as Sz.
split;[|exact Sz].
assert(Key:Yd5 en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfZ en bs tx _(YdM u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YNs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
split.
2:{ exact(YiW3 input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Body ltac:(lia)Work Sponge _(or_introl(conj Kp Kb))Kaddr(proj2 Cen) (proj1 Cen)). }
exact(YgLm input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge Before After _ Kp Kb Kaddr RowsE). }
destruct Both as(HZ&Sz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(YhZ z u6 ev rec eq_refl(proj1 HZ))as St6.
split.
2:{
pose proof(Yci h en z bs tx(YdZ h u5 en bs tx eq_refl Snap5)Sz)as Pass.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
refine(Advance u6 last _(YdZ h z u6 bs tx eq_refl Pass)Dom Byte
(proj2(proj2(Ys5 T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf)))).
exact(YcN z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl(proj1(proj2 HZ))). }
split;[exact(proj1(Ys5 T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf))|].
split.
2:{ exact(YgM6 ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf
(Yrd z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl(proj2(proj2 HZ)))). }
exact(Yfg9 T u6 last ev rec 3 r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Ct(path_mapped _ _ _ _ Ms Next)Fr
(YhZ z u6 ev rec eq_refl(proj1 HZ))Tail Lf Before After
(YcN z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl(proj1(proj2 HZ)))).
Qed.
End QcVp.

Module QcVq.
Import Qgr QaW QQ2 QcUz Qdr QaI QaA QaQ Qao.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qeb Qbg QaB QbV9 QOu QDI QbMu QT QU Qbf QdI QrP Qbh QMt QaC Qr2 QQ QcI Qaw Qab QbD Qag Q5k Q0d QN Qaz Qam Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate Yi guestAst.


Theorem YiW5 {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ret:
let buf:=YE bs in
Ybw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->YfO s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YJ<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
Qdr.account_snapshot s t bs tx.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
pose proof Prefix as(_& (_&_&_&_&_& (hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
assert(Interval:forall x y:state 64 F,
Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
memaddrs y=memaddrs x ->be y=be x ->
(forall p,w2n p+8<=w2n buf \/w2n buf+64<=w2n p ->memory y p=memory x p) ->
Qdr.account_snapshot x y bs tx).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Dom Byte K.
refine(Y5o x y bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dom Byte _).
intros p _ _ _ Safe;exact(K p(Safe Lo Hi)). }
destruct(YNO _(YbQ 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Interval s t Prefix D B(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:Ybw en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{ refine(YyO s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before))))). }
assert(Ce:YfO en tx buf)by(apply(Yw8 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(Ye9 val(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPP entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjp entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yz);lia)Make)as(Gz&Around).
pose proof(YEa entry z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Lo Hi After Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around
(YcN en entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Pre))as Ck.
assert(Centry:YfO entry tx buf)by(exact(Yw8 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(Ydbj entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaD(YdX 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YQ _ _ _ _ Write Mu)as Mm;pose proof(YQ _ _ _ _ Run M)as Mt.
pose proof(Ydk _(YbQ 8)YId(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yy t=Yy mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfO u tx buf)by(exact(Yw8 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YgLr u mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items buf Mu After(YcN z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Ck)Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(Yci s mid t bs tx _
(Interval mid t Imid D B(fun c _=>f_equal(fun m=>m c)(f_equal fst All)))).
pose proof Ck as(_& (_&_&_&_&_&RM&_) &_).
refine(Yci s u mid bs tx _
(YiTi u mid bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 40 52 56 8) "k" buf
(Qgr.Ycl z u _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
ltac:(cbn;auto 8)Mu Key Write)).
refine(YdZ s z u bs tx eq_refl _).
refine(Yci s en z bs tx
(Interval s en Prefix De Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before)))_).
destruct(evaluate_invariants _ _ _ _ Make)as(Dom&_&Byte&_).
refine(Interval en z Pre Dom Byte _).
intros p Gap;apply Around;lia.
Qed.
End QcVq.

Module QcVr.
Import QVt QcVq Qdr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QwP QjA QbVA QbV5 QbXj Q1S QbVL Qb6 QDI Qar QT QU QbHN Qan QrP QaJ Qaj QO4 QOs QaC QgL QRP Qr2 QQ QbT Qa8 Qab Qai QJ Qcd QeI Qgr Qac QcVo QcRf QhH Qaa QaI QN QG Qaz Qam.
Open Scope N_scope.
Import QmR Qk6 Qas.
Section TrackCache.
Context(cacheTag:Ygu).


Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YiW6 input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target ws row kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ybw ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Ya9 start ws ->Yoh ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
Yoh ef ws row kb bs pl rows n bo arr tx log builder msg fence first/\
Ybw ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\ Qdr.account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr Mode Run Work Pc.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh0 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YJY true ex en tx target eq_refl A)(YDD ex en bs target eq_refl B)). }

destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Get:reached YA sys(Yh guestFn_get_account)en).
{ eapply Yn;[exact Visit|rewrite Sh;exact In]. }
pose proof(Yrd ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pc)as Cen.
pose proof(YiW3 input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first
D Sys Get U P Body ltac:(lia)Work Sponge target(or_introl(conj Kp Kb))Kaddr(proj2 Cen)(proj1 Cen))as PlaceZ.
pose proof(YgLm input ctxt s0 k en z v1 lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge Before After target Kp Kb Kaddr
(YcN ex en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Prefix))as CacheZ.
destruct(Y9v input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfO u1 tx(YE bs))by exact(Yi3 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh0 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfO en2 tx(YE bs))by exact(Yi3 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(get_code_rows en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2(YcN z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)
C2(proj1 Order)Gap After Me2 Sk Body2)as Cache2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
split.
{ pose proof(YgMK en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2
(Yrd z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl PlaceZ)
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Place2.
refine(Yrd z2 ef ws row kb bs pl rows n bo arr tx log builder msg fence first _ Place2).
exact(eq_trans Ft1(eq_trans Ft2 Final)). }
split.
2:{
pose proof(Y7c input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge
RMen target(or_introl(conj Kp Kb))Kaddr)as Sacc.
pose proof(YiW5 en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2(YcN z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)
C2(proj1 Order)Gap After Me2 Sk Body2)as Scode.
refine(Yci ex en ef bs tx
(YdZ ex ex en bs tx eq_refl(Yjj ex bs tx))_).
refine(Yci en en2 ef bs tx(YdZ en z en2 bs tx eq_refl Sacc)_).
exact(YdZ en2 z2 ef bs tx(eq_trans Ft1(eq_trans Ft2 Final))Scode). }
apply(YcN last1 ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft1).
apply(YcN last2 last1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft2).
exact(YcN u2 last2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Final(YcN z2 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Cache2)).
Qed.

Lemma YiW7 input ctxt s0 k lower sys ex ef v bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
YNp ex bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Ydp cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yb6 ex ef bs tx msg fence first/\
Ydp cacheTag ef bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Gap After Work(key&Floor&Order& (RM&Cache&Idx) &Addr&Lookup)Run
(RT&item&address&inner&Pc&Gaps&Loc&High&Rows&Sep).
assert(Keep:Yb6 ex ef bs tx msg fence first).
{ intros own R;exact(proj1(YiL1 X input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key
D(Yn _ _ _ _ _ _ Sys Visit)U P Time Floor RM Cache Idx Order Addr Lookup Run own R)). }
split;[exact Keep|].
destruct(YiW6 input ctxt s0 k sys ex ef v lower first(n2w 0)address(Yse tx cacheTag)inner bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key ws item kb
D Sys Visit U P Time Floor Gap After Rows RM Cache Idx Order Addr Lookup Run Work Pc)as(Post&Next&Snap).
split;[split;[exact(Keep X RT)|]|exact Snap].
exists item,address,inner;exact(conj Post(conj Gaps(conj Loc(conj High(conj Next Sep))))).
Qed.
End TrackCache.
End QcVr.

Module QcVs.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q1S Qar QT QU Qan QrP QaJ QaC Qr2 Qa8 Qai QJ Qcd QeI QcVr Qdr QaI QN QG Qaz Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YiW8 input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target ws row kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA sys ->
reached YA sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ybw ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yz<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
Ya9 start ws ->Yoh ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->
Yoh ef ws row kb bs pl rows n bo arr tx log builder msg fence first/\
Ybw ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\ Qdr.account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr High Fit Run Work Pc.
exact(YiW6 input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first target ws row kb
D Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr(or_introl(conj High Fit))Run Work Pc).
Qed.
End QcVs.

Module QcVt.
Import QEo QVt QcVn Qdr QQ2 QaA.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QbHP QZ6 QZq QbHQ QOu Qw3 Q1S QbVJ QDI QbVD QbHK Qpm Qar Qe2 QY QU Qau QrP QcH QbM Qaj Qn5 QaC QaU Qbq QqH QdX QQ QbT QbP QeF Qab Qai QJ Qac Qbo Qaa QN QG Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YiW9 input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
let Place:=fun x=>Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Place h ->Ybw h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Qdr.account_snapshot h t bs tx/\Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ybw t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Place t \/
YzL(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,Qdr.account_snapshot h u bs tx/\reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y8 u/\
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ybw u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Place u/\
Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Before After Place Init Rows Run0 Good Low.
set(Floors:=fun x:state 64 HostMemory=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
set(Snap:=fun x=>Qdr.account_snapshot h x bs tx).
assert(Advance:forall x y,Floors x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall cell,w2n cell+8<=scratchStart ->memory y cell=memory x cell) ->Snap y).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Prior Dom Byte W.
refine(Yci h x y bs tx Prior
(Y5o x y bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros cell _ End _ _;exact(W cell End). }
assert(Op:forall x y,Floors x ->Snap x ->Yle x y ->Snap y).
{ intros x y R X(_&D0&B0&W);exact(Advance x y R X D0 B0 W). }
pose proof(Yjj h bs tx)as Start.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Operand:forall x y,Yle x y ->Place x ->Place y).
{ intros x y(G&Dom&Byte&Keep) (Placed&Cache).
split.
- apply(Yhb x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros ptr _ Bound;apply Keep;change(w2n Yz)with scratchStart in Max;lia.
- refine(YxQ ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dom Byte Keep Cache);
intros;now rewrite G. }
destruct(Yfgd h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact(Op h t Rows Start H)|];split;[exact Done|];split;[exact(YyO h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H Rows)|exact(Operand h t H Init)]. }
pose proof(Operand h u3 H3 Init)as Cache3.
pose proof(YyO h u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H3 Rows)as Rows3.
assert(Ch:Yef(effect_function YcH 2)Ye8=true/\
keeps_local(strlit "addr")Ye8=true/\keeps_local(strlit "acc")Ye8=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
pose proof(Op h u3 Rows Start H3)as Snap3.
destruct(YkM _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(YdZ h l3 t bs tx F3(Advance u3 l3 Rows3 Snap3 Dom Byte
(proj2(proj2(Ys5 Ye8 u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf))))). }
split.
2:{ split.
{ exact(YcN l3 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F3(Yfg9 Ye8 u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Lf Before After Rows3)). }
{ exact(Yrd l3 t ws item kb bs pl rows n bo arr tx log builder msg fence first F3(YgM6 ws item kb bs pl rows n bo arr tx log builder msg fence first Ye8 u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Cache3)). } }
apply(Yf6 h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YO1 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye8 2 _ Cc M3 B3 E Lf). }
pose proof(Yfg9 Ye8 u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Logic.I Before After Rows3)as Rows4.
pose proof(YgM6 ws item kb bs pl rows n bo arr tx log builder msg fence first Ye8 u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Cache3)as Cache4.
pose proof(Ytc u3 u4 h root stack ev rec tail l bs tx msg fence first Ye8 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YqG Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ysc Ye8 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeG _(Ye8,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YkM _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfh0 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGw u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKn start u4 lower(strlit "acc")M0(Yae _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgLv u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")floor kbuf address lo items
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
pose proof(YgMG u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")ws item kb
M4(conj N(conj I4(conj LF4(proj2 IS4))))Cache4 A4 C4 E5)as Cache5.
destruct(YM5 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ysl Ye8 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Yc1 u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGw,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
assert(Snap4:Snap u4).
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(Advance u3 u4 Rows3 Snap3 Dom Byte(proj2(proj2(Ys5 Ye8 u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I)))). }
pose proof(Yci h u4 u5 bs tx Snap4
(YiW1 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5))as Snap5.
exists u5,l3,aa,ak;split;[exact Snap5|];split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
exact(conj Cache5(conj A5(conj R5 F3))).
Qed.
End QcVt.

Module QcVu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QjA QZq Q8s QbVf QOu Qo2 Qpm Qe2 QY QT Qng QbHW QZ Qap QbM QaU Qbq QqH QQ QbP QeF Qab Qcg Qao QJ Qbw Qag QN QkE Qd8 Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Variable Q:state 64 F->Prop.
Hypothesis Keep:forall x y,Yle x y ->Q x ->Q y.
Hypothesis Pc:forall x y r,Yef(effect_function YcH 3)copy_pc=true ->
mapped x ->YH ev ->Ya3 x ev rec ->evaluate(copy_pc,x)=(r,y) ->YaW r ->Q x ->Q y.
Definition YiWA(x:state 64 F):=
rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\Q x.

Lemma YiWB(x z:state 64 F)args p ls rt r:
panSem.code x=Yi ->YiWA x ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YiWA z.
Proof.
intros Cy(J&Buf&Cell)Span En Body Flow.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yke _(YjP 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfPp x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(YeV x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yfh3 x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(YiL x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yj;apply High;unfold YmJ in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(Keep x z(conj G(conj D(conj B Low)))Cell).
Qed.

Lemma YiWC(x z:state 64 F)r:
mapped x ->YiWA x ->
(forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->
Yad u ev ->copy_span u ev args) ->
evaluate(YzO,x)=(r,z) ->Yaf r ->YiWA z.
Proof.
intros M B Span Run Good.
assert(Lf:YaW r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=YiWA).
assert(Move:forall s t,Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&K);exact(conj(YTE h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)
(conj(Yen s t ev E Fp)(Keep s t(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yef Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcE copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(YiWB u y args p ls rt o(proj1(path_mapped _ _ _ _ M At))
(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(Yup copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YkM _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I&Buf&K).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yef(effect_function YcH 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(Ytc y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ysl copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Pc y z r CheckPC My Fr(proj1(proj1(proj1 I)))R Lf K).
Qed.
End Window.
End QcVu.

Module QcVv.
Import Qdr QQ2 QaA Qx6 Qi7 QEo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo BBCopy QjA QZq QbHV QbVd QbSD QbSI QbSJ Q8s QbY3 QOu Q1S QbVY QDI Qar Qe2 QY QT QU Qke Qnk Qh2 QVE Qan QrP QaJ QZ Qap QbM Qaj QaC QaU Qbq Qkb Q7t QQ QbT Qa8 QbP QeF Qab Qai Qcg Qao QJ Qcd Qag QcVt QcVu QcVs Qbo Qaa QN QG Qd8 Qaz Qam Qav Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YiWD input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start YA sys ->reached YA sys fb h ->Yd8 h ->Yaj bs tx ->Yad h ev ->
Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
let Rows:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let Place:=fun x=>Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows h ->Place h ->(Ya3 t ev rec/\Rows t/\Place t) /\Qdr.account_snapshot h t bs tx.
Proof.
intros D start fb Sys At Ready Order Buf Bh Sponge U P KeyGap After Work Run Good Low Rows Place Init Cache.
set(Snap:=fun x=>Qdr.account_snapshot h x bs tx).
assert(Advance:forall x y,Rows x ->Snap x ->memaddrs y=memaddrs x ->be y=be x ->
(forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Prior Dom Byte W.
refine(Yci h x y bs tx Prior
(Y5o x y bs pl rows n bo arr tx log builder msg fence first
(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YiW9 input ctxt s0 k YxD h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D Root Buf Bh U P Before After Cache Init Run Good Low)as[(SnapT&Done)|(Warm&x&last&a1&b1&SnapX&S&M&Bf&Ba&Bx&RowsX&CacheX&Addr&Rx&F)].
{ split;[|exact SnapT];exact(conj(proj1(proj1(proj1(proj1(proj2(proj1 Done))))))(proj2 Done)). }
unfold YxD in S,Rx.
destruct(YkM _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(Y87 x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YBx x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Yc1 x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgMh start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv floor kbuf address lo items
C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
pose proof(YgMa start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ws item kb
C Hit M Bx Bf Ba Ent Eval CacheX)as CacheY.
destruct(Y4P start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Yf6 h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y8 u5)by(unfold Y8,YaL in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yen y u5 ev(f_equal(@Yy _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yh0 _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YoJ(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Yf6 h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(Yn _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(YfgT input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgSy input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi3F input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YzL fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
destruct(YiW8 input ctxt s0 k sys en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w ws item kb
D Sys(Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge KeyGap After
(YcN y en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Frame RowsY)
RM CodeCache Idx Order Kaddr Hi Fit Body Work
(Yrd y en ws item kb bs pl rows n bo arr tx log builder msg fence first Frame CacheY))as(CacheZ&RowsZ&Sc).
assert(Sy:Snap y).
{ set(ue:=set_locals ls0(dec_clock x))in*.
assert(ReachedExp:reached QG.entry_call start Yc9 ue).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(YrP start ue C ReachedExp)as(amount&Arg&Small).
destruct(Ypm ue y ev rec amount rv M Fr Gap Ba Bf(proj1(proj1(proj1(proj2 Bx))))Arg Small Eval)as(_&_&_&_&_&LowY).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
exact(Advance x y RowsX SnapX Dom Byte LowY). }
pose proof(Yci h en z bs tx(YdZ h y en bs tx Frame Sy)Sc)as Sz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YN site(strlit "buffer_read")args ->
Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y6N h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl
(Y8g h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
set(Qp:=fun st=>Rows st/\Place st/\Snap st).
assert(Keep:forall x y,Yle x y ->Qp x ->Qp y).
{ intros x0 y0 H(R0&P0&S0);split.
- exact(YyO x0 y0 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H R0).
- destruct H as(G&Dom&Byte&K).
split;[|exact(Advance x0 y0 R0 S0 Dom Byte K)].
refine(YgMZ ws item kb bs pl rows n bo arr tx log builder msg fence first x0 y0 _ _ Dom Byte K P0);intros;now rewrite G. }
assert(Pc:forall x y r,Yef(effect_function YcH 3)copy_pc=true ->
mapped x ->YH ev ->Ya3 x ev rec ->evaluate(copy_pc,x)=(r,y) ->YaW r ->Qp x ->Qp y).
{ intros x0 y0 r1 C1 M1 F1 St E1 L1(R1&P1&S1);split.
- exact(Yfg9 copy_pc x0 y0 ev rec 3 r1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items C1 M1 F1 St E1 L1 Before After R1).
- split.
2:{ destruct(evaluate_invariants _ _ _ _ E1)as(Dom&_&Byte&_).
exact(Advance x0 y0 R1 S1 Dom Byte
(proj2(proj2(Ys5 copy_pc x0 y0 ev rec 3 r1 C1 M1 F1 St E1 L1)))). }
exact(YgM6 ws item kb bs pl rows n bo arr tx log builder msg fence first copy_pc x0 y0 ev rec 3 r1 C1 M1 F1 St E1 L1 P1). }
destruct(YiWC h root stack ev rec tail l bs tx msg fence first N Qp Keep Pc u fin r
(path_mapped _ _ _ _ Mh Next)
(conj(Yji z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz
(conj(YcN z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl RowsZ)
(conj(Yrd z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)(YdZ h z u bs tx eq_refl Sz)))))
Span Tail Good)as(Last&_&Rf0&Pf0&Sf0).
pose proof(eq_trans F Ft)as EndFrame.
split;[|exact(YdZ h fin t bs tx EndFrame Sf0)].
split;[exact(YhZ fin t ev rec(f_equal(@Yy _)EndFrame)(proj1(proj1(proj1 Last))))|].
exact(conj(YcN fin t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After EndFrame Rf0)
(Yrd fin t ws item kb bs pl rows n bo arr tx log builder msg fence first EndFrame Pf0)).
Qed.
End QcVv.

Module QcVw.
Import QcVm Qdr QaI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QjA Q1S QbMS QbV2 QbSC QDI QT Qfb QVE Qet Qan QrP QaJ QZ Qaj QaC QaU QdH QQ QbT Qa8 QbP Qbm Qfv Qab Qai Qcg QJ Qcd Qac QcVp QcVs QeN Qaa QN QGL QG Qaz Qae.
Import BBCopy QbM QaF QcVv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.

Theorem YiWE input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->Yd8 s) ->Yad s ev ->
reached QG.entry_call start YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Ycp s bs tx msg fence first((ev,rec)::tail) ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
let Rows:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows s ->C s ->(Rows t/\C t) /\(Qdr.account_snapshot s t bs tx).
Proof.
intros D start Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Rows C Init Pc.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcD s ev rec St)as Lo.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&_).
assert(Byte:List.In op YAT)by(destruct Kind as[[->|[->| ->]]| ->];cbn;auto 8).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Branch:forall h y r,reached YA s(Yh(YtW op))h ->
Yl h=Yl s ->evaluate(Yh(YtW op),h)=(r,y) ->Yaf r ->
(Ya3 y ev rec/\Rows y/\C y) /\(Qdr.account_snapshot h y bs tx)).
2:{ pose(Q:=fun y=>dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first y).
assert(Return:Rows t/\Q t/\Ya3 t ev rec).
{ refine(Y7P Q(fun x y Frame W P0=>YiVx s bs pl rows n bo arr tx log builder msg fence first x y Frame W P0)
YA s s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte(reached_root _ _)Fetch Ms Fr Gap Lo Before After _ Call).
intros h y r Hit E Body Good.
destruct(Branch h y r Hit E Body Good)as((H&Ry&_) &Snap).
pose proof Ry as(_& (_&_&_&_&_&RM&_) &_).
refine(conj Ry(conj _ H)).
exact(conj RM(Yci s h y bs tx(YdZ s s h bs tx E(Yjj s bs tx))Snap)). }
split;[split;[exact(proj1 Return)|]|exact(proj2(proj1(proj2 Return)))].
refine(YgLg YA s s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
Byte(reached_root _ _)Fetch Ms Fr Lo Gap _ Call).
intros h y r Hit E Body Good.
destruct(Branch h y r Hit E Body Good)as((H&_&Cy) &_);exact(conj H Cy). }
intros h y r Site Eq Run Good.
pose proof(Ya6 _ _ _ _ _ _ _ _ Site Call Run)as Sub.
assert(Ty:lower<=clock y)by lia.
pose proof(Yrd s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Pc)as Ch0.
pose proof(YcN s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Rh.
destruct(Yf6 s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Ycc h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
destruct Kind as[Kind| ->].
2:{ pose proof(Ready0 eq_refl)as Ready.
assert(BufH:Yad h ev)by(change(Yad(Yl h)ev);rewrite Eq;exact Buf).
assert(ReadyH:Yd8 h).
{ intros child A;change(Yyf(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YF(Yl s)child);rewrite<-Eq;exact A. }
exact(YiWD input ctxt s0 k s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D At Site ReadyH Order BufH Bh Floor U V GapKey After Work Run Good Ty Rh Ch0). }
destruct Kind as[->|[->| ->]].
- exact(YiW4 input ctxt s0 k _ YCl Yj1 false s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_balance_shape(proj1 account_tails_checked)YyA At Site Work Bh Floor U V Run Good Ty Before After ltac:(intro E;discriminate E)Rh Ch0).
- exact(YiW4 input ctxt s0 k _ QjA.hash_tail Yj1 false s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_extcodehash_shape(proj2 account_tails_checked)YyA At Site Work Bh Floor U V Run Good Ty Before After ltac:(intro E;discriminate E)Rh Ch0).
- refine(YiW4 input ctxt s0 k _ size_tail YBo true s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)At Site Work Bh Floor U V Run Good Ty Before After _ Rh Ch0).
intros _ en z v aa ak AtCode Arena Ben Addr Body Low RowsEn CacheEn.
pose proof Ben as(_&Jen&_& (RM&CacheCode&Idx) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(YfgT input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w
D(Qaa.Yn _ _ _ _ _ _ At AtCode)U V Low Floor N Jen RM CacheCode Idx Order Addr Hi Fit Body)as Jz.
destruct(YiW8 input ctxt s0 k s en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w ws item kb
D At AtCode U V Low Floor GapKey After RowsEn RM CacheCode Idx Order Addr Hi Fit Body Work CacheEn)as(Cz&Rz&SnapZ).
exact(conj(conj(proj1(proj1(proj1 Jz)))(conj Rz Cz))SnapZ).
Qed.

Theorem YiWF input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->Yd8 s) ->Yad s ev ->
reached QG.entry_call start YA s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
w2n YG<=w2n bs ->Yaj bs tx ->
nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l s ->Ycp s bs tx msg fence first((ev,rec)::tail) ->
Yet s bs pl rows n bo arr tx log builder msg fence first ->
Ydb s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yaq=Some(ValWord(n2w op)) ->
evaluate(YA,s)=(None,t) ->lower<=clock t ->
w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->
Ya9 start ws ->
let Rows:=fun x=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
let C:=fun x=>Yoh x ws item kb bs pl rows n bo arr tx log builder msg fence first in
Rows s ->C s ->Rows t/\C t.
Proof.
intros D start Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Rows C Init Pc.
exact(proj1(YiWE input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items
D Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Init Pc)).
Qed.
End QcVw.

Module QcVx.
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
Import extra.
Import Qid QkP QcM QhF QfJ Qar Qkv Qet Qan QrP QaJ QaF Qaj QaC QQ QbP Qkz Qai QJ QcVw Qfy QZH Qia QcUs QxL QeN Qkm QN QG.
Import BBCopy QbM.
Import QnZ Q6Z.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiWG input ctxt s0 k lower op s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA s ->
((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->Yd8 s) ->Yad s ev ->w2n YG<=w2n bs ->
YlU bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YoK s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+YJ<=w2n tx ->
lower<=clock t ->
eval s Yaq=Some(ValWord(n2w op)) ->evaluate(YA,s)=(None,t) ->
YeP s t bs tx msg fence first ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
YfC bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->
(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcI t p b len ->YcI s p b len) ->
YfC bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yq8 s t.
Proof.
intros D start U P Site Kind Ready Buf Sponge(e&rr&aa&ak&_&_&_&L)Core Journal After Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yjt input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(YmF input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)
as(Order&ws&item&_&Work&_&_&Place&Cache&_).
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Yh7 s _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
pose proof(Yy4 input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Step:forall address lo items,
Ybw s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->
Ybw t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items/\
Ycd t ws bs/\YaC t ws item).
{ intros address lo items Prev.
destruct(YiWF input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak ws item kb first(n2w 0)address lo items
D Kind Ready Buf Site U P Sponge Order Nest X Reserved0 Handles(proj2 L)Fetch Run Time GapKey After Work Prev(conj Place Cache))as(Post&Pl&Live&_).
exact(conj Post(conj Pl Live)). }
refine(YiTI s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- intros w q Curr _ _.
destruct(live_cache_unique s ws item w q(proj1 Cache)Curr)as(-> & ->).
destruct Old as(_&_&_&address&lo&prior&_&Hist&Fl&_).
destruct(Y9u s bs pl rows n bo arr tx log buf address msg fence first lo prior Hist Fl)as(items&Prev&_).
destruct(Step address lo items Prev)as(_&Pl&Live);exact(conj Live Pl).
- intros address lo items Prev;exact(proj1(Step address lo items Prev)).
- intros _ p0 r I b len Part;split;[exact Reserved0|exists p0,r;exact(conj I(Back p0 r I b len Part))].
Qed.
End QcVx.

Module QcVy.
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
Import Ql7 QfJ Q1S QpL QcM Qar QAZ QrP QaC Qb9 Qfy QZH Qia QeN Qkm Qio QaI QmS Qaq Qas Qad Qa5 QnZ QaR Q6Z.
Open Scope N_scope.

Theorem YiWH {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames ws item kb:
let builder:=BuilderKeyBuffer buf in
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
88<=w2n log ->w2n log+YJ<=w2n tx ->
Yoh s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ycp s bs tx msg fence first frames ->
(exists owns,Y7 s bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,YcI s p b len ->owns b len/\w2n msg+176<=w2n b) ->
(forall p r,List.In(p,r)frames ->forall b len,YcI t p b len ->YcI s p b len) ->
(forall address lo inner,
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
Ytb bs tx msg item ->
(forall c k,YZ item c k ->YU log YJ c k) ->
(forall r,List.In r inner ->Yav(YZ item)r) ->
Ybw t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner/\
exists post,Yoh t ws post kb bs pl rows n bo arr tx log builder msg fence first/\
Ytb bs tx msg post/\
forall hp,Yo s hp ->YpA hp item post) ->
YfC bs pl rows n bo arr tx log buf msg fence first t frames/\Yq8 s t.
Proof.
intros builder Head LowLog After(_&Live&_)Res Full Back Read.
destruct Head as((w&i&Gaps&_&OldCache&_) &Loc&High&address&lo&prior&Low&R&Fl&Apart).
destruct(live_cache_unique s ws item w i Live OldCache)as(-> & ->).
destruct(Y9u s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(Hp&_&_&_&Tx&Fence&Msg&Bound&_).
assert(Inner:forall r,List.In r inner ->Yav(YZ item)r).
{ intros r I b len c k Part Seg.
pose proof(proj1(YCA s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- exact(Apart hp r Hp Rq(Reg r I)b len c k
(or_intror(conj Large(ex_intro _ ws(ex_intro _ item(conj Live Part)))))Seg).
- left;pose proof(Fl _(Reg r I))as Min.
pose proof(proj1(YIt s hp r c k Rq Seg));lia. }
destruct(Read address lo inner Prev Gaps(Loc ws item Live)Inner)as((nextP& (rn&Data) &Floor) &post& (Placed&Cache) &NewGaps&Step).
pose proof(proj1 Cache)as Curr.
pose proof(Step hp Hp)as Grow.
split;[|exact(YiTG s t ws item post Live Curr Step)].
split;[exists ws,post;exact(conj NewGaps(conj Placed(conj Curr(YEF t ws post kb bs pl rows n bo arr tx log builder msg fence first Cache))))|].
split.
{ intros w q Now;destruct(live_cache_unique t ws post w q Curr Now)as(-> & ->).
exact(Grow log YJ LowLog ltac:(vm_compute;congruence)ltac:(lia) (Loc ws item Live)). }
split.
{ intros _ w q Now p r I b len Rel d size S Above.
destruct(live_cache_unique t ws post w q Curr Now)as(-> & ->).
pose proof(Back p r I b len Rel)as Prev0.
pose proof Full as(owns& (h&os&fs&hot&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B) &Areas).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Areas p r I b len Prev0)as(Own&Hi).
destruct(B b len Own)as(Lb&Sz&EndB).
refine(Grow b len Lb ltac:(lia)EndB _ d size S).
intros c k Part.
destruct(Gaps c k Part)as(_&_& [Top|Below]).
- exact(High Res ws item Live p r I b len Prev0 c k Part Top).
- right;lia. }
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_&_&_&_& (top&os&fs&hot&Post) &_&Et&Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YCA t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q&_).
assert(q=r)by exact(Ya7 t top h q r Q Ready Eq);subst q.
pose proof(proj1(YCA s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(_&p0&v&Hit&Rel)|(Above&w&it&Now&S)].
- exact(Apart hp r Hp Rq(Reg r I)b len c k(or_introl(conj Res(ex_intro _ p0(ex_intro _ v(conj Hit(Back p0 v Hit b len Rel))))))Seg).
- destruct(live_cache_unique t ws post w it Curr Now)as(-> & ->).
destruct(YIt s hp r c k Rq Seg)as(Lc&WidthC&BoundC).
pose proof(Fl _(Reg r I))as Min.
assert(Sep:forall d size,YZ item d size ->YU c k d size).
{ intros d size Part;destruct(Inner r I d size c k Part Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia)ltac:(lia)BoundC Sep b len S);[right|left];assumption.
Qed.
End QcVy.

Module QcVz.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qeo QbMx QjP Qe2 QT QtS Qzu Qap QaU Qbq QQ QeF Qab QjV Qcg Qao QJ Qac QN Qa2.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.

Lemma YiWI {F}(Q:state 64 F->Prop)(h t x z:state 64 F)ev rec site args body ls rt r v:
(forall a b,Yl b=Yl a ->Q a ->Q b) ->
(forall stmt a b o,Yef(effect_function YcH 5)stmt=true ->
mapped a ->YH ev ->Ya3 a ev rec ->
evaluate(stmt,a)=(o,b) ->YaW o ->Q a ->Q b) ->
mapped h ->YH ev ->Ya3 z ev rec ->
evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->
lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
Q z ->Q t.
Proof.
intros Frame Stack M Fr St Run Good At Here En Body PostZ.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(YQ _ _ _ _ Body Mx)as Mz.
destruct(Yyh Yfy9(strlit "get_storage") (Yh guestFn_op_sload)
YfyA h x site args eq_refl At Here)as(mid&Prefix&Rest).
unfold YfyA in Rest.
apply YgU in Rest;destruct Rest as[[-> ->]|(p&l&ty&w&u&_&_&_&_&Later)].
2:{ exfalso;refine(YmZ _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(YfyA,mid))as[out last]eqn:Exit.
destruct(YjO _ _ _ _ _ Prefix out last Exit)as(end_&Whole&Same).
rewrite Run in Whole;injection Whole as<- <-.
cbn[YN]in Here;destruct Here as(_&Ha);subst args.
destruct En as(vs&Args&Look&Left).
unfold YfyA in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_&&_)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in*;set(entry:=s)in*end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as<- <-.
refine(Frame y t Same(Stack tail entry y result ltac:(vm_compute;reflexivity)Mz Fr St Post _(Frame z entry eq_refl PostZ))).
destruct result;[exact Good|contradiction].
- injection Exit as<- <-;destruct Good.
Qed.
End QcVz.
