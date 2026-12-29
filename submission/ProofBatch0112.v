From Candidate Require Import ProofBatch0041 ProofBatch0079 ProofBatch0078 ProofBatch0111 ProofBatch0043 ProofBatch0076 ProofBatch0074 ProofBatch0057 ProofBatch0000 ProofBatch0015 ProofBatch0005 ProofBatch0023 ProofBatch0014 ProofBatch0070 ProofBatch0022 ProofBatch0047 ProofBatch0053 ProofBatch0068 ProofBatch0042 ProofBatch0054 ProofBatch0046 ProofBatch0006 ProofBatch0055 ProofBatch0001 ProofBatch0009 ProofBatch0004 ProofBatch0060 ProofBatch0059 ProofBatch0065 ProofBatch0069 ProofBatch0104 ProofBatch0067 ProofBatch0035 ProofBatch0052 ProofBatch0013 ProofBatch0011 ProofBatch0018 ProofBatch0051 ProofBatch0044 ProofBatch0045 ProofBatch0077 ProofBatch0088 ProofBatch0072 ProofBatch0030 ProofBatch0073 ProofBatch0024 ProofBatch0038 ProofBatch0039 ProofBatch0063 ProofBatch0071 ProofBatch0049 ProofBatch0012 ProofBatch0029 ProofBatch0037 ProofBatch0008 ProofBatch0058 ProofBatch0028 ProofBatch0034 ProofBatch0003 ProofBatch0007 ProofBatch0016 ProofBatch0103 ProofBatch0026 ProofBatch0093 ProofBatch0096 ProofBatch0036 ProofBatch0050 ProofBatch0040 ProofBatch0075 ProofBatch0056 ProofBatch0062 ProofBatch0105 ProofBatch0027 ProofBatch0020 ProofBatch0019 ProofBatch0025 ProofBatch0080 ProofBatch0010 ProofBatch0033 ProofBatch0031 ProofBatch0061 ProofBatch0017 ProofBatch0032 ProofBatch0066 ProofBatch0089 ProofBatch0081 ProofBatch0083 ProofBatch0082 ProofBatch0090 ProofBatch0101 ProofBatch0095 ProofBatch0094 ProofBatch0084 ProofBatch0091 ProofBatch0092 ProofBatch0086 ProofBatch0085.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qa4u.
Import QbA Qxh.
Import QDZ Qa3b.
Import Qa3c.
Import QWn.
Import QaO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaAA QaPk Qaz4 QaG QaA QY Qas QbC QU QbJ QhO Qiw Qcg QfG QC4 Qaf Qa3 Qei QeP Qak QZ Q78 QaAk Qbf QUI QJ.
Import alignment.
Import QaNx Qvv Qfn Q9f QaPi QTc QaLJ QaKd Qvd Qew Qcs Qan Qai QaW QeY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QaNy QaP3.
Import QsV QaPV Qix QyA.
Import QNs QbT QaG Qar Qaq Qad Qf8.
Import Qawp Q6F Qa3d Qa3e.
Import QAk Qa0b QaTQ Qzi QMP QaFC QK0.
Import QaPl.

 
Theorem Yjdb input ctxt s0 k out en b x z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
let Inv2:=fun u=>Inv u /\Carry u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->reached YbG b Ydw x ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/YgB pl bo a) ->
sourceBase<=w2n msg ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->
FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA x msg ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->
(forall u v,Yl v=Yl u ->Carry u ->Carry v) ->
(forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ydw x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->
(forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydw x(Yh guestFn_idx_start_account)u ->
evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yl caller) ->Inv(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
(forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydw x(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yl caller) ->Inv(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
Carry x ->evaluate(Ydw,x)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 D start Base Root Sys Build Scan KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Init Key Nib lo L F I Before Hi Align Stable Words U P Cut CF CV CIdx CCode Cx Run.
destruct Init as(X0 & Inc0 & Initial & Mark0);pose proof(Yd7 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Initial))as Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Scan))as ToScan.
pose proof(Yn _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YN _ _(proj1 M)_ _ Sx)as C.
refine(Yi9e start en b x z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns wanted seed Carry M Base(Yn _ _ _ _ _ _ Root Sys)Build Scan Range Msg(Ypw x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Capture(ex_intro _ X0(conj Inc0(conj Initial Mark0)))Stable CF CV Cx _ Run).
intros site caller f args cmd ls rt Here Call Allowed Entry fin rv Ev[Pre CPre].
change(bool_decide(f=strlit "idx_start_account") ||Yvy[strlit "get_code"]f=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[Idx|Code].
- apply bool_decide_spec in Idx;subst f.
pose proof(YeP Ydw x site caller _ args cmd ls rt(Yac _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs & Args & Look & _);rewrite(YcV _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_idx_start_account).
set(u:=set_locals ls(dec_clock caller))in *.
pose proof(Ya1H start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybz=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))Ybz=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaD=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaD=Some(ValWord nib));now rewrite Fr).
pose proof(YaN _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(YeAq input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture
(Ypw x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))
(Yq8 x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(Ynm x u msg Fr Stable)Ev ltac:(lia))
as((Tf & Sf) & Obs).
destruct(Yav5 x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X0 Fr Initial)as(Input & Span & Apart & ReadFloor & CovIx).
destruct(YyA x u bs tx buf arr msg owns X0 Fr Mark0)as(MkX & Xb & Xp & IndexCov & LookupCov).
set(prefix:=w2n arr+128-88);assert(Wide:lo<=88+prefix)by(unfold prefix;lia).
destruct(Ygam input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X0 prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture
(Ypw x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Xb Xp Wide IndexCov(conj Input(conj Span(conj Apart(conj eq_refl(YB5 u u eq_refl)))))Align(Ynm x u msg Fr Stable)Ev ltac:(lia))as(Y & Ext & LookupAfter & NewIndexes & Got & NewSpan & NewSep & Eq40 & EndOrigin).
assert(FloorT:w2n buf<=w2n(Y8(memory fin)tx 40))by(now rewrite Eq40).
assert(PrevMk:YaDb u bs tx Y)by(destruct MkX as(Key0 & Cover);split;[exact(Ext _ _ Key0)|intros h r H R S b0 len Piece;exact(Ext _ _(Cover h r H R S b0 len Piece))]).
destruct(YeAr input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(Build_record_table 40 52 56 8)ltac:(cbn;tauto)D Root ToScan At Ku Nu L F I Before Hi U P Capture
(Ypw x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))
(Yq8 x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(Ynm x u msg Fr Stable)Ev ltac:(lia))as(_ & Peer).
pose proof(YeTV u fin bs tx msg fence first owns Y(proj1(Yq8 x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init))Peer PrevMk)as Mk.
enough(Old:Inv(Yl fin))by(exact(conj Old(CIdx caller ls fin rv At Ev ltac:(lia)Pre Old CPre))).
split;[split;[exists Y;split;[intros p k0 A0;exact(Ext p k0(Inc0 p k0 A0))|];split;[|exact(YyA fin(Yl fin)bs tx buf arr msg owns Y eq_refl(conj Mk(conj(Ext _ _ Xb)(conj(Ext _ _ Xp)(conj NewIndexes(LookupAfter LookupCov))))))];exact(Yav5 fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y eq_refl(conj Got(conj NewSpan(conj NewSep(conj FloorT(YaPB u fin X0 Y EndOrigin Ext CovIx))))))|exact(Ynm fin(Yl fin)msg eq_refl Sf)]|].
pose proof(YuP x u fin tx(Yfx owns lo bs arr buf) (YF3 x u tx _ Fr)Obs)as(Dsc & W).
split;[exact Dsc|intros a Own;exact(W a(Words a Own))].
- unfold Yvy in Code;apply existsb_exists in Code as(nm & [<-|[]] & E);apply bool_decide_spec in E;subst f.
pose proof(YeP Ydw x site caller _ args cmd ls rt(Yac _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs & Args & Look & _);rewrite(YcV _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_get_code).
set(u:=set_locals ls(dec_clock caller))in *.
pose proof(Yn _ _ _ _ _ _ ToScan At)as To.
pose proof Pre as PreKeep;destruct Pre as(((X & Inc & T & Mk) & Sc) & (Slot & Fields) & Early).
destruct(Yav5(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Plain.
destruct(YyA(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as(Cover & Xb & Xp & Cov & LC).
pose proof(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoV input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
destruct(proj1 Tu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
destruct(Yewe u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet Mu Sk Ord Low Cover Plain Ev)as(_ & Mf).
destruct(Yeiw u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Ygy u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>YaJH u fin hp top X H T))as(Done & Origin & NewSpan & Eq40).
assert(FloorT:w2n buf<=w2n(Y8(memory fin)tx 40))by(now rewrite Eq40).
assert(NewSep:YrR fin bs).
{ apply(Yao3 u fin bs Origin);[|exact(Yach fin bs tx msg fence first owns(proj1 Done))|exact Apart].
intros heap1 row1 Hp1 Ready1 Slot1 Zone CZ;exact(Ycez u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Zone Mu Sk Ord Low Tu Ev CZ heap1 row1 Hp1 Ready1 Slot1). }
pose proof(Ycez u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Mu Sk Ord Low Tu Ev Cov)as CI.
assert(CY:YAy fin bs(Ygy u fin X))by(intros hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece;left;exact(CI hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece)).
pose proof(YeiA u fin bs pl rows n bo arr tx log buf packet stop msg fence first rv X(Ygy u fin X)Mu Sk Ord(proj1 Tu)LC(fun p len O=>or_introl O)Mf Ev)as FinalCov.
pose proof(YfEW u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(Ynm(Yl caller)u msg eq_refl Sc)Ev)as Sf.
destruct(Yjcz input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv D Root To Ord Low PL BO BOend Tu Ev)as((Slot' & Fields') & W).
enough(Old:Inv(Yl fin))by(exact(conj Old(CCode caller ls fin rv At Ev PreKeep Old CPre))).
split;[split;[exists(Ygy u fin X);split;[intros p k0 A0;exact(or_introl(Inc p k0 A0))|];split;[exact(Yav5 fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Done(conj NewSpan(conj NewSep(conj FloorT(YaPB u fin X(Ygy u fin X)Origin(fun _ _ A=>or_introl A)CovIx))))))|exact(YyA fin(Yl fin)bs tx buf arr msg owns _ eq_refl(conj Mf(conj(or_introl Xb)(conj(or_introl Xp)(conj CY FinalCov)))))]|exact(Ynm fin(Yl fin)msg eq_refl Sf)]|].
split;[split|];[exact(eq_trans Slot' Slot)|intros aw H off J;exact(eq_trans(Fields' aw(eq_trans Slot H)off J)(Fields aw H off J))|].
intros a A;exact(eq_trans(W a(Selected a A))(Early a A)).
Qed.
End Qa4u.

Module Qa1d.
Import QsV.
Import QWn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaAA QaPk Qaz4 QaG QaA QY Qas QbC QU QbJ QhO Qiw Qcg QfG QC4 Qaf Qa3 Qei QeP Qak QZ Q78 QaAk Qbf QUI QJ.
Import alignment.
Import QaNx Qvv Qfn Q9f QaPi QTc QaLJ QaKd Qvd Qew Qcs Qan Qai QaW QeY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QaNy QaP3.
Import panLang.
Import QaYY QT3 QcE Qf2 Qah QQA Qvv QUI Qar Qbx QaO Qn4 QdV Qbm QbI QaT Qa9 QaP.
Local Abbreviation scan_loop:=(While outer_guard Ydw).
Import Qix QyA.
Import QNs QbT QaG Qar Qaq Qad Qf8.
Import Qawp.
Import QAk.
Import Qa4u.

 
Theorem Yi9d input ctxt s0 k out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK b u tx /\forall a,wanted a ->memory u a=memory b a in
let Inv2:=fun u=>Inv u /\Carry u in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->reached YbG b scan_loop first_head ->Yl first_head=Yl b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/YgB pl bo a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->
(forall u v,Yl v=Yl u ->Carry u ->Carry v) ->
(forall x,reached YbG b Ydw x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ydw x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) ->
(forall x,reached YbG b Ydw x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydw x(Yh guestFn_idx_start_account)u ->
evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
(forall x,reached YbG b Ydw x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydw x(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
Carry b ->evaluate(scan_loop,first_head)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 InvX D start Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys Build)as OutB.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root OutB))as Cb.
destruct Init as(X0 & Inc0 & Strong & Mark0);pose proof(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Strong))as Init.
destruct(proj1 Init)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Row & _).
destruct(Ybg b tx tx_rows fs(Build_record_table 16 20 24 32)Row(or_intror(or_introl eq_refl)))
as(pre & item & post & _ & (Cell & _)).
assert(Frame:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X & Inc & Tu & Mk) & Su) & Dsc & W).
split;[split;[exists X;split;[exact Inc|];split;[|exact(YyA u v bs tx buf arr msg owns X E Mk)];exact(Yav5 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Tu)|exact(Ynm u v msg E Su)]|].
exact(YuP b u v tx wanted(conj Dsc W)(YF3 u v tx wanted E)). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Frame2:forall u v,Yl v=Yl u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Start:Inv(Yl first_head)).
{ apply(Frame b _(eq_trans(Id first_head)Entry));exact(conj(conj(ex_intro _ X0(conj Inc0(conj Strong Mark0)))Stable)(YF3 b b tx wanted eq_refl)). }
assert(Start2:Inv2(Yl first_head))by(exact(conj Start(CF b _(eq_trans(Id first_head)Entry)Cb0))).
assert(Step:YEH scan_loop first_head Inv2 Ydw).
{ intros x u r It Ev Normal[Prior CPrior].
pose proof(CF _ x(eq_sym(Id x))CPrior)as CPx.
pose proof(Yih Ydw account_scan_normal_fallthrough x u r Ev)as Ordinary.
assert(Er:r=None)by(destruct r as[[]|];cbn in Ordinary,Normal;tauto);subst r.
destruct(Frame _ x(eq_sym(Id x))Prior)as((Tx & Sx) & Dsc & W).
pose proof(Yn _ _ _ _ _ _ Visit It)as At.
pose proof(Ya2M b x tx(Yv item)Cb Ts Cell At)as Saved.
assert(Capture:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ intros aw Arg;unfold Ya in Saved,Arg;rewrite Saved in Arg;injection Arg as <-;exact(eq_trans(proj1 Dsc)(proj2 Cell)). }
assert(Kx:FLOOKUP(globals x)Ybz=Some(ValWord buf)).
{ rewrite(proj2(Yam _ _(proj1 builder_key_checks)_ _ _ _ Cb account_scan_key_scope At));exact KB. }
assert(Nx:FLOOKUP(globals x)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out x _ D Root(Yn _ _ _ _ _ _ OutB At)),<-(YkW input ctxt s0 k out b _ D Root OutB);exact Nib. }
pose proof(YaN _ _ _ _ It)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Yjdb input ctxt s0 k out en b x u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry
D Base Root Sys Build At KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Tx Kx Nx L F I Before Hi Align Sx Words U P ltac:(lia)CF(LV x At Capture Tx Kx Nx) (LI x At Capture Tx Kx Nx) (LC x At Capture Tx Kx Nx)CPx Ev)as((End & Du & Wu) & Cu).
apply(Frame2 u _(Id u));exact(conj(conj End(YuP b x u tx wanted(conj Dsc W)(conj Du Wu)))Cu). }
apply(Frame2 _ z(eq_sym(Id z))).
exact(YaII scan_loop first_head Inv2 outer_guard Ydw Step first_head z None(reached_root _ _)Run Logic.I Start2).
Qed.
End Qa1d.

Module Qa1Y.
Import QsV.
Import QWn.
Import Qawp Q4N Q8q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaAA QaPk Qaz4 QaG QaA QY Qas QbC QU QbJ QhO Qiw Qcg QfG QC4 Qaf Qa3 Qei QeP Qak QZ Q78 QaAk Qbf QUI QJ.
Import alignment.
Import QaNx Qvv Qfn Q9f QaPi QTc QaLJ QaKd Qvd Qew Qcs Qan Qai QaW QeY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QaNy QaP3.
Import panLang.
Import QaYY QT3 QcE Qf2 Qah QQA Qvv QUI Qbx QaO Qn4 QdV Qbm QbI QaT Qa9 QaP.
Local Abbreviation scan_loop:=(While outer_guard Ydw).
Import QAO QKU.
Import QyA Qix QNs QbT QaG Qar Qaq Qad Qf8.
Import QAk.
Import Qa1d.

 
Theorem YhQ4 input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/YgB pl bo a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->
(forall u v,Yl v=Yl u ->Carry u ->Carry v) ->
(forall x,reached YbG b Ydw x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ydw x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) ->
(forall x,reached YbG b Ydw x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydw x(Yh guestFn_idx_start_account)u ->
evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
(forall x,reached YbG b Ydw x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Tables x ->FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydw x(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
Carry b ->
evaluate(YbG,b)=(None,final) ->
exists mid,reached YbG b YbX mid /\(Inv mid /\Carry mid) /\
(Yo5 mid ->Yl final=Yl mid) /\exists last ret,evaluate(YbX,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last /\clock final=clock last.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))as C.
destruct(YauK b final C Run)as(first_head & mid & Visit & Entry & Loop & Tail & Empty & Last).
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,Loop in Time;cbn[snd]in Time.
exists mid;split;[exact Tail|split;[|exact(conj Empty Last)]].
exact(Yi9d input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry
D Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P ltac:(lia)CF LV LI LC Cb0 Loop).
Qed.
End Qa1Y.

Module QbrP.
Import ProtectedGlobal.
Import Qeb.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qa1S QKs Qvd.
Import Qa8x QaQ4 QaWK Q3n Qew QhO.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import Qfn Q9f QaVc Qba2.
Import Qvv QbeJ.
Import QaO QaT QaE1 QblP Qb5 Qbn Qas QZ.
Import QWn QbgC QyA Qix.
Import QaBV QbaT QDZ.
Import QaFC QK0 Qzi QaHu QaLM QMP Qxh QbA QbjH QbgD QbnE.
Import QXp Qi4 Qk2 Qa4.

 
Theorem Yfl2 input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y u dir packet) /\ YLt u dir buf /\YrR u bs /\Y8(memory u)tx 40=Y8(memory en)tx 40 /\Yq0 en u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->reached Ydw x index_body en ->
FLOOKUP(globals en)Ybz=Some(ValWord buf) ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YAy en bs X ->Reg en X ->
aligned 3 buf ->YbA en msg ->(forall h b len,Yo en h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b) ->
(forall b len,K b len ->YS b len buf 64) ->
(forall h r,Yo en h ->Ybb en h r ->Yj en bs 72=Word(Yv r) ->Yat K r) ->
(forall h r,Yo en h ->Yay en h r ->FLOOKUP(globals en)(Yae false)=Some(ValWord(Yv r)) ->Yat(YtV K buf)r) ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yb0 K en t.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable KBd KBf K72 KAI Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx;pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X /\(Yje en bs tx msg owns X ->Yje a bs tx msg owns X) /\YAy a bs X /\YbA a msg).
set(Same:=fun a:state 64 HostMemory.HostMemory=>(forall key,FLOOKUP(globals a)key=FLOOKUP(globals en)key) /\memaddrs a=memaddrs en /\be a=be en /\forall c,(w2n c+8<=w2n buf \/w2n buf+64<=w2n c) ->memory a c=memory en c).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T & Span & S & W & OrU);split;[exact(YHG u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(YaCz u v dir buf E Span)(conj(YKc u v bs E S)(conj(eq_trans(f_equal(fun z=>Y8(memory z)tx 40)E)W)(YDH en u v OrU(YB5 u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(T & Cx & Mk & A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YQF a b bs tx msg owns X E(Cx Ce))(conj(Yazw a b bs X E Mk)(Ynm a b msg E A)))). }
assert(SameFr:forall a b,Yl b=Yl a ->Same a ->Same b).
{ intros a b E(G & Dm & Bm & Mm);split;[intro gk;change(FLOOKUP(globals(Yl b))gk=FLOOKUP(globals en)gk);rewrite E;exact(G gk)|split;[change(memaddrs(Yl b)=memaddrs en);rewrite E;exact Dm|split;[change(be(Yl b)=be en);rewrite E;exact Bm|intros c Cc;change(memory(Yl b)c=memory en c);rewrite E;exact(Mm c Cc)]]]. }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
 
pose proof Initial as(Ren & SpanEn & SepEn & _ & _).
pose proof(proj1 Ren)as(hen & os & fs & ws & Hen & _ & Mx & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & _ & Gr & _).
destruct(Ybg en bs _ _ YaC Bl ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & (Slot72 & _ & _)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(BufOwn:owns buf 64)by(left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
assert(QBuf:forall c w,YV q c w ->YS c w buf 64).
{ intros c w S;pose proof(proj2(proj1 Gr q Iq)buf 64 c w BufOwn S)as A;unfold YS in *;lia. }
destruct(proj2 Ren)as(hc & parts & records & zones & old & fresh & ai & Pc & Dir & B & T & G & Strong & Sep & NameAI & WidthAI & _ & ReadyAI & _ & BufAI & _).
assert(hc=hen)by(unfold Yo in Pc,Hen;rewrite Hen in Pc;now injection Pc);subst hc.
assert(Moved:forall a,Same a ->
(forall h b len,Yo a h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b) /\
(forall h r,Yo a h ->Ybb a h r ->Yj a bs 72=Word(Yv r) ->Yat K r) /\
(forall h r,Yo a h ->Yay a h r ->FLOOKUP(globals a)(Yae false)=Some(ValWord(Yv r)) ->Yat(YtV K buf)r)).
{ intros a(Ga & Da & Ba & Ma).
assert(HA:forall h,Yo a h ->h=hen)by(intros h H;unfold Yo in H,Hen;rewrite Ga,Hen in H;now injection H).
split;[intros h b len H Kb;rewrite(HA h H);exact(KBd hen b len Hen Kb)|split].
- intros h r H R Gr72;rewrite(HA h H)in R.
destruct(proj1(proj1 Gr q Iq))as(Lq & Wq & Wideq & Cq).
assert(Rqa:Ybb a hen q).
{ split;[exact Lq|split;[exact Wq|split;[exact Wideq|]]].
refine(Ylh en a hen hen _ _ _(table_lanes q)_ Cq(N.le_refl _)Wq eq_refl Da Ba _).
intros b bn c S C;apply Ma;destruct(QBuf b bn S);destruct C;lia. }
assert(Cell:Yj a bs 72=Yj en bs 72).
{ unfold Yj;apply Ma;rewrite Yq by(pose proof(w2n_lt buf);lia);left;lia. }
assert(r=q).
{ apply(Ya6 a hen hen r q R Rqa);pose proof(proj2 Slot72)as G72;change(Yj en bs 72=Word(Yv q))in G72;rewrite Cell,G72 in Gr72;now injection Gr72. }
subst r;exact(K72 hen q Hen(proj1(proj1 Gr q Iq))(proj2 Slot72)).
- intros h r H R N;rewrite(HA h H)in R.
destruct ReadyAI as(La & Wa & Widea & Ca).
assert(Raa:Yay a hen ai).
{ split;[exact La|split;[exact Wa|split;[exact Widea|]]].
refine(Yfr en a hen hen _ _ _(table_lanes ai)_ Ca(N.le_refl _)Wa eq_refl Da Ba _).
intros b bn c S C;apply Ma;pose proof(BufAI buf 64 b bn(conj eq_refl eq_refl)S)as A;unfold YS in A;destruct C;lia. }
assert(r=ai).
{ apply(Ya6 a hen hen r ai(YaO a hen r R)(YaO a hen ai Raa)).
rewrite Ga,NameAI in N;now injection N. }
subst r;exact(KAI hen ai Hen(conj La(conj Wa(conj Widea Ca)))NameAI). }

cut(Yb0 K en(Yl t));[intros Kt b0 len c Kb C;exact(Kt b0 len c Kb C)|].
refine(YbDk false en buf(fun a=>Pre a /\Same a)(fun a=>Yb0 K en a)_ Me _ _ t ret KB
(conj(Fr en _(Id en)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))(SameFr en _(Id en)(conj(fun _=>eq_refl)(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))))Run).
- intros a(_ & (_ & _ & _ & Ma))b0 len c Kb C;apply Ma;pose proof(KBf b0 len Kb)as A;unfold YS in A;destruct C;lia.
- intros p a b Piece Reach Key Ev(Ta & Sa0);pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(YKu a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc & Around).
split;[exact Loc|split;cycle 1].
{ apply(SameFr b _(Id b));destruct(SameFr(Yl a)a(eq_sym(Id a))Sa0)as(Ga & Da & Ba & Mm).
destruct(evaluate_invariants _ _ _ _ Ev)as(Db & _ & Bb & _).
split;[intro gk;rewrite <-(Ga gk);refine(ProtectedGlobal.globals_check_sound gk _(Yvk gk 5)p _ a b _(proj1 Ma)Ev);destruct Piece as[->|[->| ->]];reflexivity|].
split;[rewrite Db;exact Da|split;[rewrite Bb;exact Ba|intros c Cc;rewrite(Around c Cc);exact(Mm c Cc)]]. }
clear Loc Around.
apply(Fr b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa).
destruct(Yd7n a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib & Origin & SpanB & WB).
pose proof(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YbBF a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:YrR b bs).
{ apply(Yao3 a b bs Origin);[|exact(Yach b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YDH en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yanr a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YbBE a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key(Ta & Sa0)Ev.
pose proof(SameFr(Yl a)a(eq_sym(Id a))Sa0)as Sa.
destruct(YaL0 start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(Yn _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaD=Some(ValWord nib))by(rewrite(YkW input ctxt s0 k out a _ D Root OA),<-(YkW input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached index_body en(Yq2 false)a)in Reach;pose proof(YaN _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa1).
pose proof(Moved a Sa)as(MB & M72 & MAI).
pose proof(YhuS input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix K D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa1 Arg Slot Row Key Low Hi Align SpanA SepA MB KBf M72 MAI Ev ltac:(lia))as KeepAB.
intros b0 len c Kb C;change(memory b c=memory en c);rewrite(KeepAB b0 len c Kb C).
apply(proj2(proj2(proj2 Sa)));pose proof(KBf b0 len Kb)as A;unfold YS in A;destruct C;lia.
Qed.
End QbrP.

Module Qbco.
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
Import Qxh.
Import QMP.
Import QK0.
Import Qfn.
Import Qai.
Import Qan.
Import Qcs.
Import Qew.
Import Q6F.
Import Qm8.
Import Qaj.
Import Qaz.
Import QbR.
Import QbC.
Import Qi4.
Import QbA.
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes Qix QyA QaAB QaIp.
Import Qa4 Qzi QCI.
Example vector_storage_index_closed:forallb(Qah.entry_ok(Yae true)Y9v)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import QAk QPz QwS QaXQ Qix QaR QhX Qem Qbm.

 
Lemma YbNQ {F}(v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra:
YdB v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->
forall h r,Yo v h ->Ybb v h r ->Yv r=Y8(memory v)bs 72 ->Yay v h r.
Proof.
intros(_ & hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & _)h r H R E.
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ybg v bs _ old YaC B ltac:(apply List.in_or_app;right;now left))as(pre & q & post & Eq & ((_ & Gq) & _)).
assert(Iq:List.In q old)by(rewrite Eq;apply List.in_elt).
assert(O:record_offset YaC=72)by(vm_compute;reflexivity).
rewrite O in Gq.
pose proof(Strong q(List.in_or_app _ _ _(or_introl Iq))(or_introl Iq))as Rq.
assert(r=q).
{ apply(Ya6 v hp hp r q R(YaO v hp q Rq)).
rewrite E;change(theWord(Yj v bs 72)=Yv q);rewrite Gq;reflexivity. }
subst r;exact Rq.
Qed.

 



Import SourceSemantics.
Import QaTQ QarM Qf8 Qa6 Qawp QsV Qbf.

 



Import QWn Qa0b QbrP Qcm QbO Qcu Qax QfC Qf1 Qeb QjS.

 
End Qbco.

Module QalG.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Q9o QaG QaL QbW Qyv QTr Qad QbM Qcb QPS QaIn QY Qae QaI Qar Qaq.
Open Scope N_scope.

Lemma Ylix {F}(s t:state 64 F)bs bo buf X hp r ix:
Ylr s bs bo buf X ->Yo s hp ->YnP s hp bo bo bs r ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->Yas ix=60 ->Yay s hp ix ->
Yj t bs 72=Yj s bs 72 ->FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
(forall a,YA(Yv r)88 a ->memory t a=memory s a) ->
(forall a,YA(Yv ix)88 a ->memory t a=memory s a) ->
(forall h,Yo t h ->forall b len,X b len ->w2n b+len<=w2n h) ->
Ylr t bs bo buf X.
Proof.
intros Geometry H Ret Name W R Field Index Hr Hi Bound.
destruct(Geometry hp r ix H Ret Name W R)as(Old & Buf & AR & AI).
pose proof Ret as(_ & Slot & _ & _ & _ & Rr & _).
intros top q ni Pt Read N _ Rt.
destruct Read as(_ & TSlot & _ & _ & _ & Rq & _).
assert(A:Yv q=Yv r).
{ pose proof(proj2 TSlot)as T;rewrite Field,(proj2 Slot)in T;now injection T. }
assert(B:Yv ni=Yv ix)by(rewrite Index,Name in N;now injection N).
pose proof(YE0 s t hp top r q Rr Rq A Hr)as ->.
pose proof(YE0 s t hp top ix ni(YaO s hp ix R)(YaO t top ni Rt)B Hi)as ->.
split;[|exact(conj Buf(conj AR AI))].
intros b len Part;specialize(Old b len Part);specialize(Bound top Pt b len Part);lia.
Qed.


Import Qac QaC2 QajU QN QT QJ.

Lemma YUe {F}(s t:state 64 F)bs bo buf X:
Yl t=Yl s ->Ylr s bs bo buf X ->
Ylr t bs bo buf X.
Proof.
intros Frame Facts hp r ix Heap Read Name Width Ready.
apply(Facts hp r ix).
- change(Yo(Yl s)hp);rewrite <-Frame;exact Heap.
- exact(Y4i t s hp bo bo bs r(eq_sym Frame)Read).
- change(FLOOKUP(globals(Yl s))(Yae true)=Some(ValWord(Yv ix)));rewrite <-Frame;exact Name.
- exact Width.
- exact(ready_frame t s hp ix(eq_sym Frame)Ready).
Qed.
End QalG.

Module QaQz.
Import QOr QdL.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix.
Import Qawp.
Import QWn QaLg.
Import QaBV QDZ QaMU.
Import QsV Qasx QTr QPS Qak.
Import QAk Qxh QMP QaFC Qcst QaHu QbA Qi4.
Import QwY Qagz QalG Qyv Q9o Qzi QyA QnP.
Theorem Ya49 {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X(Extra:word 64->N->Prop):
let Reg:=fun u=>YdB u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X u dir packet)in
Reg s ->Reg t ->Ydc s bs tx buf arr msg owns X ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
named_storage_index_covered s X ->(forall b len,Extra b len ->X b len) ->
Ylr s bs bo buf Extra ->Yb0 X s t ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
Ylr t bs bo buf Extra.
Proof.
intros Reg Rs Rt Work Order Floor L Before Fit Named Cover Peers Kept Name.
destruct(YTm s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X Rs Work Order Floor L Before Fit)
as(origin & registry & R & ks & ns & ord & half & parts & records & zones & hp & r & ix & Ni & Size & (Ri & _) & H & _ & _ & _ & _ & _ & Bind & Ready & _ & _ & _ & _ & _ & Ret & _).
pose proof Work as(_ & _ & _ & Index & Lookup).
pose proof(proj1 Rs)as(h & os & fs & ws & Hh & _ & _ & _ & Tx & _ & _ & _ & _ & _ & B & T & W & Group & _).
specialize(Lookup h os fs ws Hh B T W Group).
apply(Ylix s t bs bo buf Extra hp r ix Peers H Ret Ni Size Ri);[|exact Name| | |].
- unfold Yj;destruct(Lookup(bs+n2w 72)%w ltac:(left;unfold YA;rewrite Yq by(pose proof(w2n_lt tx);lia);lia))as(b & len & O & C);exact(Kept b len _ O C).
- intros a C;apply(Kept(Yv r)88 a);[exact(Index hp r H Ready(or_introl(proj2 Bind))_ _(or_introl(conj eq_refl eq_refl)))|exact C].
- intros a C;apply(Kept(Yv ix)88 a);[exact(Named hp ix H Ni Ri _ _(or_introl(conj eq_refl eq_refl)))|exact C].
- intros ht Pt b len Part.
destruct Rt as(_ & h0 & pts & recs & zs & old & fresh & idx & P & Dir0 & B0 & T0 & G0 & Strong0 & Sep0 & Name0 & Width0 & Start0 & Ready0 & IXapart & Scratch & SI & Floor0 & Limit & Regions & (Heat & (origin0 & registry0 & reg0 & ((St & XS & Frozen) & _) & _) & index0 & _) & IX).
unfold Yo in Pt,P;rewrite P in Pt;injection Pt as <-.
exact(proj1(proj2(proj2(XS b len(Cover b len Part))))).
Qed.
End QaQz.

Module QcbF.
Import QOr QdL.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QWn QaLg.
Import QaBV QDZ QaMU.
Import QsV Qasx QTr QPS Qak.
Theorem Yhc4 {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Ydc s bs tx buf arr msg owns X ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall b len a,X b len ->YA b len a ->memory t a=memory s a) ->
Ydc t bs tx buf arr msg owns X.
Proof.
intros(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Rest) ((Key & Mark) & Buf & Prefix & Index & Cover)Dom Byte NameEq Keep.
assert(Frame:forall os fs ws,List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->List.Forall2(YaP s msg)message_access_rows ws ->
YcS s hp owns((os++fs)++ws) ->forall a,YhQ bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros os fs ws Bl Tr Warm Gr a C;destruct(Cover hp os fs ws H Bl Tr Warm Gr a C)as(p & k & A & S);exact(Keep p k a A S). }
pose proof(Yb24 s t bs tx msg fence first hp hp owns X Runtime H(N.le_refl _)Dom Byte Cover Frame)as Cf.
destruct(YyX s bs tx msg fence first hp owns Runtime H)as(os & fs & ws & Bl & Tr & Warm & Gr & Recover).
pose proof(Frame os fs ws Bl Tr Warm Gr)as Words.
pose proof Runtime as(h & oo & ff & ww & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
set(spec:=Build_record_table 40 52 56 8);assert(Mem:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg s tx _ _ spec T Mem)as(xs & r & ys & Eq & Slot & W & Str).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 G r InR))as R.
pose proof(proj2 Slot)as Field;change(Yj s tx 40=Word(Yv r))in Field.
assert(F40:Yj t tx 40=Yj s tx 40).
{ unfold Yj;apply Words;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(Mk:YaDb t bs tx X).
{ split;[exact Key|];intros top q Pt Q SlotT;assert(E:Yv q=Yv r)by congruence.
assert(Same:q=r)by(apply(YE0 s t hp top r q R Q E);intros a C;exact(Keep _ _ a(Mark hp r H R Field _ _(or_introl(conj eq_refl eq_refl)))C)).
subst q;exact(Mark hp r H R Field). }
refine(conj Mk(conj Buf(conj Prefix(conj _ Cf)))).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC B Member)as(xs0 & row & ys0 & Er & Bound & _).
assert(Old:List.In row old)by(rewrite Er;apply in_elt).
assert(Rdy:Yay s hp row)by(apply Strong;[apply in_or_app;auto|auto]).
eapply(Ydgf s t hp bs row ix X);[exact H|exact Rdy|exact Ready|exact(proj2 Bound)|exact Name| |exact NameEq| | |exact Index].
- unfold Yj;apply Words;left;unfold YA;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros a C;exact(Keep _ _ a(Index hp row H Rdy(or_introl(proj2 Bound))_ _(or_introl(conj eq_refl eq_refl)))C).
- intros a C;exact(Keep _ _ a(Index hp ix H Ready(or_intror Name)_ _(or_introl(conj eq_refl eq_refl)))C).
Qed.
End QcbF.

Module QdAZ.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QUC QnP QNM QaIe QcD QHy QWX Qjo QbT Qxe QrJ.
Lemma Ylnk {F}(s:state 64 F)hp R out l(frame:heap_assertion):
Y4x s hp R out ->R l 24 ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->
(forall a,cells frame a ->forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->
YdRt s frame.
Proof.
intros(Below & Data & Disj & Formed & Ro & H & Al & Limit)Rl L W Apart.
destruct(Formed l Rl)as(data & used & slots & Sl).
pose proof Sl as((L0 & L8 & L16) & UsedLe & Slots & _ & Before & SepL & (_ & DLim)).
pose proof(Data l data used slots Rl Sl)as Rd.
destruct(Below l 24 Rl)as(L1 & L2 & L3);destruct(Below data(slots*40)Rd)as(D1 & D2 & D3).
pose proof(w2n_lt hp)as Top.
exists l,data,used,40;split;[exact L|split;[exact W|split;[exact L0|split;[exact L8|]]]].
split;[lia|split;[change(72<18446744073709551616);lia|split;[nia|]]].
intros a Cell;pose proof(Apart a Cell l 24 Rl)as Header;pose proof(Apart a Cell data(slots*40)Rd)as Array.
split;[intros ->;rewrite Yq in Header by lia;lia|nia].
Qed.
End QdAZ.

Module QdA0.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QnP QdAZ Qjo QaL.
Theorem Ylmu {F} X(s0 s z:state 64 F)rows rec0 r heap R out key idx ret a:
let tab:=Yv r in
Yfd X s0 s heap rows R out ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->
FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
(forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->~YCM r a ->
evaluate(YcyK,s)=(Some(panSem.Return ret),z) ->memory z a=memory s a.
Proof.
intros tab Inv H0 M T K I Avoid Apart Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Yfd X s0 en heap rows R out)by(apply(YrS X s0 s);[reflexivity|exact Inv]).
pose proof(YAJ en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "sl")val(set_locals(locals s)z1))in *.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(I1:Yfd X s0 s1 heap rows R out)by(apply(YrS X s0 s);[exact F1|exact Inv]).
assert(Ss:FLOOKUP(locals s1)(strlit "sl")=Some val)by(unfold s1;apply YD1).
assert(Os1:forall k,k<>strlit "sl" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yrf by exact Nk;reflexivity).
clearbody s1.
change(memory u a=memory s a).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(remove_guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _ <-.
assert(Fu:Yl u1=Yl s1).
{ unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _ <-;reflexivity).
destruct(negb _);[exact(YbOu _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _ <-;reflexivity]. }
exact(f_equal(fun x=>memory x a)(eq_trans Fu F1)). }
unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YOj en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ss,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YbxW _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ss,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(YaB Yb8R _ _ _ _ eq_refl Tail)as(u2 & Cl & Rest).
destruct(call_none _ _ _ _ Cl)as(b2 & ls2 & rt2 & v2 & z2 & Entry & Body & ->).
pose proof Entry as(vs2 & Args2 & Look2 & _).
change(extra.OPT_MMAP(eval s1)[RField 1(Var Local(strlit "sl"));Const(n2w 40);Var Local(strlit "idx")]=Some vs2)in Args2.
assert(Is1:FLOOKUP(locals s1)(strlit "idx")=Some(ValWord idx))by(rewrite Os1 by discriminate;exact I).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ss,Hit,Is1 in Args2;cbn in Args2;injection Args2 as <-.
unfold lookup_code in Look2;rewrite(proj1 M1),remove_decl in Look2.
destruct v as[[x]|vs'|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2;
[injection Look2 as <- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? H _];cbn in H;discriminate H..].
assert(Outer:Ywi en tab(fun l=>R l 24)).
{ destruct Ien as(((Rows & _) & _) & _);destruct(Rows rec0 r H0)as(_ & _ & (B32 & Row & _ & Owned) & _).
exact(YaCd en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row Owned). }
rewrite Hit in Get.
pose proof(YQM en z1 tab key x _ Cen Te Ke Outer Get)as Rx.
lazymatch type of Body with evaluate(_,?x)=_=>set(en2:=x)in * end.
assert(Ie2:Yfd X s0 en2 heap rows R out)by(apply(YrS X s0 s1);[reflexivity|exact I1]).
pose proof(Yd6z X s0 en2 z2 heap rows R out x v2 Ie2 Rx(proj1 M1)eq_refl eq_refl Body)as I2.
assert(Kept:memory z2 a=memory s a).
{ pose proof(Ylnk en2 heap R out x(Yij a(memory s a))(proj2 Ie2)Rx eq_refl eq_refl
(fun p Eq=>ltac:(change(p=a)in Eq;subst p;exact Avoid)))as(l0 & data & n & width & Ll & Ww & L0 & L8 & Pos & Small & Fit & Ex).
destruct(Ex a eq_refl)as(Hd & Ar).
pose proof(YbDl en2 z2 l0 data n width v2(proj1 M1)Ll Ww L0 L8 Pos Small Fit Body a Hd Ar)as E.
exact(eq_trans E(f_equal(fun z=>memory z a)F1)). }
destruct(evaluate_invariants _ _ _ _ Body)as(_ & _ & _ & _ & _ & _ & C2 & _).
set(w2:=set_locals(locals s1)z2)in *.
assert(Iw:Yfd X s0 w2 heap rows R out)by(apply(YrS X s0 z2);[reflexivity|exact I2]).
assert(Cw:code w2=Yi)by(change(code z2=Yi);rewrite C2;exact(proj1 M1)).
assert(Tw:FLOOKUP(locals w2)(strlit "t")=Some(ValWord tab))by(change(FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab));rewrite Os1 by discriminate;exact T).
assert(Kw:FLOOKUP(locals w2)(strlit "slot")=Some(ValWord key))by(change(FLOOKUP(locals s1)(strlit "slot")=Some(ValWord key));rewrite Os1 by discriminate;exact K).
assert(W2Kept:memory w2 a=memory s a)by exact Kept. clearbody w2.
destruct(YaB Yb8S _ _ _ _ eq_refl Rest)as(u3 & Dr & Rt).
rewrite(return_state _ _ _ _ Rt);change(memory u3 a=memory s a).
unfold Yb8S in Dr;rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr.
destruct(eval w2 _)as[[[w]| | ]|];try discriminate Dr.
destruct(negb _).
- destruct(call_none _ _ _ _ Dr)as(b3 & ls3 & rt3 & v3 & z3 & Entry3 & Body3 & ->).
pose proof Entry3 as(vs3 & Args3 & Look3 & _).
change(extra.OPT_MMAP(eval w2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs3)in Args3.
cbn[extra.OPT_MMAP eval]in Args3;rewrite Tw,Kw in Args3;injection Args3 as <-.
destruct del_decl as(ps & Dd & ->).
unfold lookup_code in Look3;rewrite Cw,Dd in Look3;destruct(_ && _)%bool in Look3;[injection Look3 as <- <- _|discriminate Look3].
lazymatch type of Body3 with evaluate(_,?x)=_=>set(en3:=x)in * end.
assert(Ie3:Yfd X s0 en3 heap rows R out)by(apply(YrS X s0 w2);[reflexivity|exact Iw]).
pose proof Ie3 as(((Gr & _) & _) & _);destruct(Gr rec0 r H0)as(_ & _ & (_ & Ready & _) & _).
exact(eq_trans(Yu7 en3 z3 r heap v3(proj1 Ready)Cw eq_refl Body3 a Apart)W2Kept).
- rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr;injection Dr as <-;exact W2Kept.
Qed.
End QdA0.

Module QbgE.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QnP QdA0 Qjo.
Theorem Yhcv {F} X(s0 s z:state 64 F)rows heap R out acc addr key idx ret a:
Yfd X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->
Ywi s acc(fun rec=>exists r,rows rec r) ->
Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
(forall b n,R b n ->w2n a+8<=w2n b \/w2n b+n<=w2n a) ->(forall rec r,rows rec r ->~YCM r a) ->
evaluate(Yh guestFn_remove_storage_write,s)=(Some(panSem.Return ret),z) ->memory z a=memory s a.
Proof.
intros Inv M Acc Outer A K I Avoid Apart Run.
rewrite remove_body_exact in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & val & z1 & u & Args & Look & Get & Tail & ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,A in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),get_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")addr)by reflexivity.
pose proof(YAJ en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in *.
assert(F1:Yl s1=Yl s)by(transitivity(Yl z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yl s1));rewrite F1;exact M).
assert(I1:Yfd X s0 s1 heap rows R out)by(apply(YrS X s0 s);[exact F1|exact Inv]).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YD1).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yrf by exact Nk;reflexivity).
assert(Mem1:memory s1=memory s)by exact(f_equal(@memory 64 F)F1).
assert(Dom1:memaddrs s1=memaddrs s)by exact(f_equal(@memaddrs 64 F)F1).
clearbody s1.
change(memory u a=memory s a).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _ <-.
assert(Fu:Yl u1=Yl s1).
{ unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _ <-;reflexivity).
destruct(negb _);[exact(YbOu _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _ <-;reflexivity]. }
exact(f_equal(fun x=>memory x a)(eq_trans Fu F1)). }
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YOj en z1 val Get)as[Missing|(st & v & _ & _ & Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YbxW _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as <-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv & last & Read & Rest & ->).
change(memory last a=memory s a).
cbn[eval extra.OPT_MMAP]in Read;rewrite Ms,Hit in Read.
destruct v as[[rec]|vs'|nm fs];cbn in Read;try discriminate Read.
rewrite !(proj1 WORD_ADD_0)in Read.
rewrite Hit in Get.
destruct(YQM en z1 acc addr rec _ Cen Te Ke Outer Get)as(r & Hr).
pose proof I1 as(((Rows & _) & _) & _);destruct(Rows rec r Hr)as(Gr & Mr & _).
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as <-.
set(s2:=set_var(strlit "t")(ValWord(Yv r))s1)in *.
assert(I2:Yfd X s0 s2 heap rows R out)by(apply(YrS X s0 s1);[reflexivity|exact I1]).
assert(T2:Ya s2(strlit "t")(Yv r))by(unfold Ya,s2;apply YD1).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yrf,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yrf,Os1 by discriminate;exact I).
exact(eq_trans(Ylmu X s0 s2 _ rows rec r heap R out key idx ret a I2 Hr M1 T2 K2 I2' Avoid(Apart rec r Hr)Rest)(f_equal(fun st=>memory st a)F1)).
Qed.
End QbgE.

Module QaXY.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QAQ QvM QdJ Qxe Qc4 QmA QpL QnP QnS QbgE QQ QN QT QU QY QaI Qar Qjo Qaq QUC QiI QJ QgC Qae Qaf.
Open Scope N_scope.
Theorem YeTq {F} X(origin s t:state 64 F)hp rows R out dir parts records zones key slot idx ret:
Yfd X origin s hp rows R out ->YiX s hp dir rows R X ->YkA rows R records zones ->
YcF s hp dir parts records zones ->mapped s ->
Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
evaluate(Yh guestFn_remove_storage_write,s)=(Some(panSem.Return ret),t) ->
YcF t hp dir parts records zones /\Yfd X origin t hp rows R out /\YiX t hp dir rows R X.
Proof.
intros Group Accounts Apart Dir M A K I Name Run.
destruct(YdfK X origin s t hp rows R out dir key slot idx ret Group Accounts M A K I Run)as(Final & Out).
split;[|exact(conj Final Out)].
pose proof(proj2 Final)as(_ & _ & _ & _ & _ & H & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
apply(YoN s t hp hp dir parts parts records zones Dir M D Be H(N.le_refl _) (or_introl eq_refl)Name).
intros b n Piece a W.
destruct Accounts as(Acc & _ & Owner).
assert(Away:forall c k,(R c k \/exists p q,rows p q /\YV q c k) ->YS b n c k).
{ intros c k Src;destruct Piece as[Tab|[(Known & ->)|(ad & kind & Known & Off & ->)]].
- apply(YIf s hp dir(Yuv rows R X)(YE3 rows)parts b n c k Owner Tab).
destruct Src as[L|(p & q & O & Sg)];[left;exact L|right;right;exists p,q;auto].
- exact(proj1(Apart c k Src)b Known).
- destruct(Ya2Q s hp parts records zones ad kind b(proj2(proj2(proj2(proj2(proj2 Dir)))))Known Off)as(v & len & Z & Start & End).
destruct(proj2(Apart c k Src)v len(ex_intro _ ad(ex_intro _ kind(conj Known Z))));unfold YS;lia. }
refine(Yhcv X origin s t rows hp R out dir key slot idx ret a Group M Acc(YaSZ s hp dir rows R X Owner)A K I _ _ Run).
- intros c k S;pose proof(Away c k(or_introl S));unfold YS,YA in *;lia.
- intros p q Member(c & k & Seg & Cell);pose proof(Away c k(or_intror(ex_intro _ p(ex_intro _ q(conj Member Seg)))));unfold YS,YA in *;lia.
Qed.
End QaXY.

Module Qbxe.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Local Abbreviation YTI := (Yh guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12[strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:
forallb(fun k=>forallb(Qah.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member YTI)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import QbgE QpL QnP QaLf Qa4.
End Qbxe.

Module Qa3f.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX Qarr QG QgC Qes Qd2.
Local Abbreviation YTI := (Yh guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12[strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:
forallb(fun k=>forallb(Qah.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member YTI)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import QyA Qix QaSs QaXY Qbxe QnS QpL QnP QvM QhO QgC.
End Qa3f.

Module QbrQ.
Import QhO.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX Qarr QG QgC Qes Qd2.
Import QsV QcbF QyA Qa3f Qix Qawp QaLg.
Lemma YhrH {F}(s:state 64 F)bs tx buf arr msg owns X lo a:
Ydc s bs tx buf arr msg owns X ->
w2n bs<=w2n arr+128 ->Yfx owns lo bs arr buf a ->
exists b n,X b n /\YA b n a.
Proof.
intros(_ & _ & Prefix & _)Order(Low & Start & End & _).
exists(n2w 88),(w2n arr+128-88);split;[exact Prefix|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QbrQ.

Module QbpV.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import Qazl Qar Qbx Qa4.
Import QCI QAk Qxh Qi4.
Lemma Yd6n {F}(s t:state 64 F)hp top parts records zones more rs zs ix(X:word 64->N->Prop):
Yq3 s hp parts records zones ix ->(forall b n,YV ix b n ->X b n) ->
YoA hp parts records zones more rs zs ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->Yb0 X s t ->
Yq3 t top more rs zs ix.
Proof.
intros(R & Prot)Cov Growth Hi Dom Byte Keep;split.
- destruct R as(Base & Width & Wide & Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes ix)_ Live Hi Width eq_refl Dom Byte).
intros b n a P C;exact(Keep b n a(Cov b n P)C).
- intros b n P;exact(YVE hp parts records zones more rs zs b n(Prot b n P)(proj2(Yc1 s hp ix b n R P))Growth).
Qed.
End QbpV.

Module QaIW.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX Qarr QG QgC Qes Qd2.
Local Abbreviation Yww := (Yh guestFn_add_storage_write).
Local Abbreviation after_ensure := (Dec(strlit "t")One(panLang.Load One(Op asm.Add[ProofBatch0071.QXE.loc "ad";Const(n2w 0)]))YSR).
Local Definition add_names:=Eval vm_compute in grow_preparation 18[strlit "add_storage_write"].
Local Definition add_member f:=existsb(fun k=>bool_decide(k=f))add_names.
Local Example add_keys:
forallb(fun k=>forallb(Qah.entry_ok k add_member)(functions guestAst) &&keeps_key k add_member Yww)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.
Import QbhV QdJ QaCj QgC QpL.
Import QbhW QvM Qix.
Import QaSs QaSt.
Import QbpV Qzi QAk QCI.
Local Example storage_add_keeps_true_index:
forallb(Qah.entry_ok(Yae true)add_member)(functions guestAst)=true /\keeps_key(Yae true)add_member Yww=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YjaB {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X(wanted:word 64->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X u dir packet)in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Yww s ->
Tables s ->named_storage_index_covered s X ->YbA s msg ->Yje s bs tx msg owns X ->
(forall h ix,Yo s h ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s h ix ->forall b n,YV ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n /\YA b n a) ->
Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
Yb5 20 X key ->Yb5 32 X slot ->
(exists outer,Yj s tx 32=Word outer /\YhJ s outer key) ->

evaluate(Yww,s)=(Some(panSem.Return ret),t) ->
(Tables t /\YbA t msg) /\Ymn s t tx wanted.
Proof.
intros owns Tables M Base At EntryTables Coverage Stable Cover Ic Wc Ad Sl Id V Shape(Fit & Q) (_ & Qs)KeyOwned Run.
pose proof(Yd7 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & (origin & src & R & Before & AI & _) & _) & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.

destruct(Yd6y X origin s t hp src R packet dir key slot idx nv ret Before AI Ms Ad Sl Id V Shape Q Fit Qs Run)
as(top & rows' & R' & Grow & _ & _ & After & _).
assert(Words:forall b n a,X b n ->YA b n a ->memory t a=memory s a)
by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_ & _ & _ & _ & _ & H & _);pose proof(proj2 After)as(_ & _ & _ & _ & _ & P & Al & Lim).
assert(Span:w2n hp<=w2n top<=w2n Yy)by lia.
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof add_keys as All;apply List.forallb_forall with(x:=k)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(Yao _ _ Closed(Yww,s)(proj1 Ms)AtKey _ _ Run). }
destruct storage_add_keeps_true_index as(Checked & AtTrue).
assert(TrueName:=Yao _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split;[split|split].
- refine(Yb8F s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X _ _ Ms EntryTables H P Al Span Cover _(fun ix=>Ic hp ix H)Names D Byte Words).
intros parts records zones old fresh((other & registry & regions & Before2 & AI2 & Sites) & st & Named & Width60 & CI)Dir B T Group Sep.
destruct KeyOwned as(outer & SlotField & Indexed).
set(spec:=Build_record_table 32 20 24 8).
destruct(Ybg s tx _ _ spec T ltac:(right;right;right;left;reflexivity))as(xs & peer & ys & Eq & (_ & Field) & Width & Stride).
change(Yj s tx 32=Word(Yv peer))in Field;rewrite SlotField in Field;injection Field as ->.
assert(Member:List.In peer fresh)by(rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Group peer(in_or_app _ _ _(or_intror Member))))as Ready.
destruct(YbIi s hp peer key Ready Indexed)as(_ & Read).
change(Yas peer=20)in Width;rewrite Width in Read.
assert(Qc:forall a,Yct key 20 a ->exists b n,parts b n /\YA b n a).
{ intros a A;destruct(Read a A)as(b & k & Seg & Cell);destruct(Sep peer(in_or_app _ _ _(or_intror Member))b k Seg)as((p & len & Known & Low & High) & _).
exists p,len;split;[exact Known|unfold YA in *;lia]. }
destruct(Yhbi X initial other s t hp registry regions packet dir key slot idx nv ret parts records zones M Base At Before2 AI2 Dir Ad Sl Id V Shape Fit Q Qc Qs
Sites Run)as(h & more & rs & zs & reg' & owners' & Le & Step & End & Sep' & Live & Owner).
pose proof(proj1 End)as Ph;unfold Yo in Ph,P;rewrite P in Ph;injection Ph as <-.
exists more,rs,zs;split;[exact Step|split;[exact End|split;[exists other,owners',reg';auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(Yd6n s t hp top parts records zones more rs zs st X CI(Coverage hp st H Named(proj1 CI))Step(proj1 Span)D Byte Words)]]]]].
- exact(Ybxp s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top X Ts Stable H(proj1 Span)(Names(Yae false)ltac:(cbn;tauto))D Byte Cover(fun ix=>Ic hp ix H)Words).
- exact(YbyC s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b & n' & O & W);exact(Words b n' a O W).
Qed.
End QaIW.

Module QaQA.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX Qarr QG QgC Qes Qd2.
Local Abbreviation YTI := (Yh guestFn_remove_storage_write).
Local Definition removal_names:=Eval vm_compute in grow_preparation 12[strlit "remove_storage_write"].
Local Definition removal_member f:=existsb(fun k=>bool_decide(f=k))removal_names.
Local Example removal_keys:
forallb(fun k=>forallb(Qah.entry_ok k removal_member)(functions guestAst) &&keeps_key k removal_member YTI)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Import QyA Qix QaSs QaXY Qbxe QnS QpL QnP QvM QhO QgC.
Import QbpV Qzi QAk QCI.
Local Example storage_remove_keeps_true_index:
forallb(Qah.entry_ok(Yae true)removal_member)(functions guestAst)=true /\keeps_key(Yae true)removal_member YTI=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YjaC {F}(initial scan s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X(wanted:word 64->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X u dir packet)in
mapped initial ->reached QG.entry_call initial YbX scan ->reached YbX scan YTI s ->
Tables s ->named_storage_index_covered s X ->YbA s msg ->Yje s bs tx msg owns X ->
(forall h ix,Yo s h ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s h ix ->forall b n,YV ix b n ->X b n) ->
(forall a,wanted a ->exists b n,X b n /\YA b n a) ->
evaluate(YTI,s)=(Some(panSem.Return ret),t) ->
(Tables t /\YbA t msg) /\Ymn s t tx wanted.
Proof.
intros owns Tables M Root At EntryTables Coverage Stable Cover Ic Wc Run.
destruct(YcyJ initial scan s(proj1 M)Root At)as(caller & key & slot & idx & _ & _ & _ & Ad & Sl & Id & _).
pose proof(Yd7 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ EntryTables)as Ts.
pose proof EntryTables as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & (origin & src & R & Before & AI & _) & _) & _).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Ms.

destruct(YdfK X origin s t hp src R packet dir key slot idx ret Before AI Ms Ad Sl Id Run)as(After & _).
assert(Words:forall b n a,X b n ->YA b n a ->memory t a=memory s a)
by(intros b k a O W;exact(eq_trans(proj2(proj2(proj1 After))b k a O W)(eq_sym(proj2(proj2(proj1 Before))b k a O W)))).
pose proof(proj2 Before)as(_ & _ & _ & _ & _ & H & _);pose proof(proj2 After)as(_ & _ & _ & _ & _ & P & Al & Lim).
assert(Span:w2n hp<=w2n hp<=w2n Yy)by lia.
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof removal_keys as All;apply List.forallb_forall with(x:=k)in All;[|cbn[List.In]in In |- *;clear -In;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(Yao _ _ Closed(YTI,s)(proj1 Ms)AtKey _ _ Run). }
destruct storage_remove_keeps_true_index as(Checked & AtTrue).
assert(TrueName:=Yao _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
split;[split|split].
- refine(Yb8F s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X _ _ Ms EntryTables H P Al Span Cover _(fun ix=>Ic hp ix H)Names D Byte Words).
intros parts records zones old fresh((other & registry & regions & Before2 & AI2 & Sites) & st & Named & Width60 & CI)Dir B T Group Sep.
destruct(YeTq X other s t hp registry regions packet dir parts records zones key slot idx ret Before2 AI2 Sites Dir Ms Ad Sl Id(Names(strlit "bal_accounts")ltac:(cbn;tauto))Run)as(End & Live & Owner).
exists parts,records,zones;split;[apply Y0Z|split;[exact End|split;[exists other,registry,regions;auto|exists st;split;[now rewrite TrueName|split;[exact Width60|exact(Yd6n s t hp hp parts records zones parts records zones st X CI(Coverage hp st H Named(proj1 CI)) (Y0Z _ _ _ _) (N.le_refl _)D Byte Words)]]]]].
- exact(Ybxp s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp hp X Ts Stable H(proj1 Span)(Names(Yae false)ltac:(cbn;tauto))D Byte Cover(fun ix=>Ic hp ix H)Words).
- exact(YbyC s t bs tx msg fence first owns X(proj1 Ts)Cover Words).
- intros a Wa;destruct(Wc a Wa)as(b & n' & O & W);exact(Words b n' a O W).
Qed.
End QaQA.

Module QaQB.
Import QaLm.
Import QhO.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX Qarr QG QgC Qes Qd2.
Import QsV QcbF QyA Qa3f Qix Qawp QaLg.
Import QbrQ QwY QaIW QaQA.
Theorem Ybf0 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X lo:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yh guestFn_add_storage_write)s ->
Tables s ->YbA s msg ->Ydc s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ya s(strlit "idx")idx ->
FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->
Yb5 20 X key ->Yb5 32 X slot ->
(exists outer,Yj s tx 32=Word outer /\YhJ s outer key) ->

evaluate((Yh guestFn_add_storage_write),s)=(Some(panSem.Return ret),t) ->
(Tables t /\YbA t msg) /\Ydc t bs tx buf arr msg owns X /\(Ymn s t tx(Yfx owns lo bs arr buf) /\YNA s t tx /\Yb0 X s t).
Proof.
intros owns Tables M Base At Ts Sep Work Order Ad Sl Id Value Shape Q S Key Run.
pose proof Work as(_ & _ & _ & Index & Cover).
set(all_words:=fun a=>exists b n,X b n /\YA b n a).
destruct(YjaB initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv ret X all_words M Base At(proj1 Ts) (proj1(proj2 Ts))Sep Cover
(fun h ix H Name R=>Index h ix H R(or_intror Name)) (fun a W=>W)Ad Sl Id Value Shape Q S Key Run)as(End & Desc & Words).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof ProofBatch0079.QyA.add_keys as All.
apply List.forallb_forall with(x:=Yae false)in All;[|cbn;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey).
pose proof(Yao _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run)as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct End as(Post & Stable).
destruct QaIW.storage_add_keeps_true_index as(Checked & AtTrue).
pose proof(Yao _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run)as TrueName.
assert(Keep:Yb0 X s t)by(intros b len a W C;apply Words;exists b,len;auto).
split;[exact(conj(Yf9R s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Ts Post Work TrueName Name Keep)Stable)|split].
- eapply(Yhc4 s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X);[exact(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ts))|exact Work|exact D|exact Byte|exact Name|].
intros b len a K C;apply Words;exists b,len;auto.
- split;[|exact(conj(Yfe3 s t bs tx msg fence first owns X(proj1(proj1 Ts))Cover Keep)Keep)].
split;[exact Desc|];intros a W;apply Words;exact(YhrH s bs tx buf arr msg owns X lo a Work Order W).
Qed.
Theorem Ybf2 {F}(initial scan s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X lo:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
mapped initial ->reached QG.entry_call initial YbX scan ->reached YbX scan(Yh guestFn_remove_storage_write)s ->
Tables s ->YbA s msg ->Ydc s bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->
evaluate((Yh guestFn_remove_storage_write),s)=(Some(panSem.Return ret),t) ->
(Tables t /\YbA t msg) /\Ydc t bs tx buf arr msg owns X /\(Ymn s t tx(Yfx owns lo bs arr buf) /\YNA s t tx /\Yb0 X s t).
Proof.
intros owns Tables M Root At Ts Sep Work Order Run.
pose proof Work as(_ & _ & _ & Index & Cover).
set(all_words:=fun a=>exists b n,X b n /\YA b n a).
destruct(YjaC initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret X all_words M Root At(proj1 Ts) (proj1(proj2 Ts))Sep Cover
(fun h ix H Name R=>Index h ix H R(or_intror Name)) (fun a W=>W)Run)as(End & Desc & Words).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))as Ms.
pose proof Qa3f.removal_keys as All.
apply List.forallb_forall with(x:=Yae false)in All;[|cbn;tauto].
apply Bool.andb_true_iff in All as(Closed & AtKey).
pose proof(Yao _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run)as Name.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct End as(Post & Stable).
destruct QaQA.storage_remove_keeps_true_index as(Checked & AtTrue).
pose proof(Yao _ _ Checked(_,s)(proj1 Ms)AtTrue _ _ Run)as TrueName.
assert(Keep:Yb0 X s t)by(intros b len a W C;apply Words;exists b,len;auto).
split;[exact(conj(Yf9R s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Ts Post Work TrueName Name Keep)Stable)|split].
- eapply(Yhc4 s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X);[exact(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ts))|exact Work|exact D|exact Byte|exact Name|].
intros b len a K C;apply Words;exists b,len;auto.
- split;[|exact(conj(Yfe3 s t bs tx msg fence first owns X(proj1(proj1 Ts))Cover Keep)Keep)].
split;[exact Desc|];intros a W;apply Words;exact(YhrH s bs tx buf arr msg owns X lo a Work Order W).
Qed.
End QaQB.

Module QaQC.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX Qarr QG QgC Qes Qd2.
Import QsV QcbF QyA Qa3f Qix Qawp QaLg.
Import Qasx QdL QOr.
Lemma Ybf1 {F}(s:state 64 F)bs tx buf arr msg fence first owns X addr outer:
YZ s bs tx msg fence first owns ->
Ydc s bs tx buf arr msg owns X ->
Yj s tx 32=Word outer ->YhJ s outer addr ->Yb5 20 X addr.
Proof.
intros Runtime(_ & _ & _ & _ & Cover)Slot Key.
pose proof Runtime as(hp & os0 & fs0 & ws0 & H & _).
destruct(YyX s bs tx msg fence first hp owns Runtime H)as(os & fs & ws & B & T & W & Group & _).
set(spec:=Build_record_table 32 20 24 8).
destruct(Ybg s tx _ _ spec T ltac:(right;right;right;left;reflexivity))as(xs & r & ys & Eq & (_ & Field) & Width & _).
change(Yj s tx 32=Word(Yv r))in Field;rewrite Slot in Field;injection Field as ->.
assert(Member:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(YbIi s hp r addr(proj1(proj1 Group r Member))Key)as(Fit & Words).
change(Yas r=20)in Width;rewrite Width in Fit,Words;split;[exact Fit|].
intros a Q;apply(Cover hp os fs ws H B T W Group a);right;right;right.
destruct(Words a Q)as(b & len & Seg & Cell);exists r,b,len;auto.
Qed.
End QaQC.

Module Qa0c.
Import QpJ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhO QiW Qcg QmM QdF Qac Qfo Qei Qaf QN QT QJ Qaa.

Import Qac1 QaLf QamW.
Example checked_storage_scan_scopes:
checked_frame_control Yah0(Yvy YauL)YbX=true /\
checked_frame_control(fun _=>false)Yaz1 YgD=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YbQZ {F}(initial s:state 64 F)P:
code initial=Yi ->reached QG.entry_call initial YbX s ->
(forall inner,reached YbX s YgD inner ->P(Yl inner) ->
YEH YgD inner P YgD) ->
YEH YbX s P YbX.
Proof.
intros Code Root Inner;pose proof(YN _ _ Code _ _ Root)as C.
assert(Read:YwI YbX s P(Yvy YauL)).
{ intros f vs cmd ls rt IsCall Lookup on off result At Exec Kept.
unfold Yvy in IsCall;apply existsb_exists in IsCall as(name & Listed & Name).
apply bool_decide_spec in Name;subst name.
change(List.In f[strlit "htab_item";strlit "u256_eq"])in Listed.
assert(Frame:Yl off=Yl on);[|now rewrite Frame].
destruct Listed as[<-|[<-|[]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_item). exact(YIJ(Yh guestFn_htab_item)eq_refl on off _(YN _ _ C _ _ At)Exec).
- lookup_merge_table_body Lookup(Yh guestFn_u256_eq). exact(YIJ(Yh guestFn_u256_eq)eq_refl on off _(YN _ _ C _ _ At)Exec). }
refine(YKw YbX s P C Yah0(Yvy YauL)Read _ YbX(proj1 checked_storage_scan_scopes)).
intros p Mark inner t r At Run Normal Pin.
pose proof(YdAW initial inner p Code(Yn _ _ _ _ _ _ Root At)Mark)as Eq;subst p.
exact(Inner inner At Pin inner t r(reached_root _ _)Run Normal Pin).
Qed.
End Qa0c.

Module Qa1Z.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaE0 QhO Qcg QcR Qdy QaU Qch Qax Qao Qac QbD QU QG QQ QN QT Qaf QJ Qaa.

Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Qaqr QaE0 QaZT Qag8 QaZ QpJ.

Import Qafv QaLf QDf QT3.
Local Opaque evaluate Yi guestAst.
Local Example inner_storage_index_caller_checks:
excludes_site(YhI YcCy Yl2)(fun _=>true)YgD=true /\YcCy YgD=false /\forallb(YaE YbzF YOU)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybf7 {F}(initial s en:state 64 F)addr:
code initial=Yi ->reached QG.entry_call initial YgD s ->
reached YgD s index_body en ->Ya en(strlit "addr")addr ->
eval s(RField 1(Var Local(strlit "s2")))=Some(ValWord addr).
Proof.
intros Code Root At Arg.
destruct storage_index_caller_checked as((Decl & Parents) & _ & _ & Mark & Only & Fn).
destruct inner_storage_index_caller_checks as(Allowed & Off & Closed).
pose proof(YN _ _ Code _ _ Root)as C.
destruct(Ygb _ _ _ Decl Parents YgD s en index_body C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "idx_start_storage")site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(Yc9 _ _ _ _ _ Code(Yn _ _ _ _ _ _ Root Site)IsCall)as Member.
change(List.In site(YWL(strlit "idx_start_storage")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "idx_start_storage"=strlit "idx_start_storage" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"))]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
assert(Same:FLOOKUP(locals caller)(strlit "s2")=FLOOKUP(locals s)(strlit "s2")).
{ eapply(YaAe YbzF YOU(strlit "s2")YgD s Closed C);[exact(proj1(proj2(proj2(proj2(proj2(proj2 storage_inner_bindings_checked))))))|exact Site|reflexivity]. }
change(Some a=Some(ValWord addr))in Arg;injection Arg as ->;cbn[eval]in Addr|-*;now rewrite <-Same.
Qed.
Local Example inner_add_entry_caller_checks:
excludes_site(YhI Yblw Yl2)(fun _=>true)YgD=true /\Yblw YgD=false /\forallb(YaE add_mark YOU)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybf6 {F}(initial s en:state 64 F)addr:
code initial=Yi ->reached QG.entry_call initial YgD s ->
reached YgD s Yww en ->Ya en(strlit "addr")addr ->
eval s(RField 1(Var Local(strlit "s2")))=Some(ValWord addr).
Proof.
intros Code Root At Arg.
destruct add_site_checked as((Decl & Parents) & _ & _ & Mark & Only & Fn).
destruct inner_add_entry_caller_checks as(Allowed & Off & Closed).
pose proof(YN _ _ Code _ _ Root)as C.
destruct(Ygb _ _ _ Decl Parents YgD s en Yww C Allowed Off At Mark)
as(site & caller & Site & _ & [Bad|(f & args & ls & rt & Name & Here & (vs & Args & Look & Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(IsCall:invokes_name(strlit "add_storage_write")site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
pose proof(Yc9 _ _ _ _ _ Code(Yn _ _ _ _ _ _ Root Site)IsCall)as Member.
change(List.In site(YWL(strlit "add_storage_write")))in Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(strlit "add_storage_write"=strlit "add_storage_write" /\
[RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"));Var Local(strlit "idx");Var Local(strlit "post_v")]=args)in Here.
destruct Here as[_ <-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "idx")))as[ix|]eqn:Ix in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "post_v")))as[pv|]eqn:Pv in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Site),Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[injection Look as <- <-|discriminate Look].
assert(Same:FLOOKUP(locals caller)(strlit "s2")=FLOOKUP(locals s)(strlit "s2")).
{ eapply(YaAe add_mark YOU(strlit "s2")YgD s Closed C);[exact(proj1(proj2(proj2(proj2(proj2(proj2 storage_inner_bindings_checked))))))|exact Site|reflexivity]. }
change(Some a=Some(ValWord addr))in Arg;injection Arg as ->;cbn[eval]in Addr|-*;now rewrite <-Same.
Qed.
End Qa1Z.

Module Qa0d.
Import Base.
Import panLang.
Import panSem panProps.
Import Ast.
Import QpJ QiW Qac1 Qei Qac Qaf QN QT QJ Qaa.

Local Lemma YgsH {F} root(start:state 64 F)P key sh exp body:
YEH root start P body ->YEH root start P(Dec key sh exp body).
Proof.
intros Body s t r At Run Good Inv;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s exp)as[v|]eqn:V;[|injection Run as <- <-;exact Inv].
destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H|injection Run as <- <-;exact Inv].
destruct(evaluate(body,_))as[o u]eqn:E;injection Run as <- <-.
exact(Body _ _ _(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ V H))E Good Inv).
Qed.

Theorem YbQ3 {F}(inner:state 64 F)P:
code inner=Yi ->
(forall x,reached YgD inner Yi1 x ->P(Yl x) ->
YwI Yi1 x P(Yvy YaiU)) ->
YEH YgD inner P YgD.
Proof.
intros Code Writes;rewrite storage_scan_shape at 2.
apply YgsH,YgsH,YaII.
intros x t r At Run Good Inv;pose proof(YN _ _ Code _ _ At)as C.
refine(YKw Yi1 x P C(fun _=>false)Yaz1
(YhRu Yi1 x P C(Writes x At Inv))_
Yi1 _ x t r(reached_root _ _)Run Good Inv).
- intros p Bad;discriminate Bad.
- vm_compute;reflexivity.
Qed.
End Qa0d.

Module QdA1.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE0 QaLf Qafv Qag8 Qax Qdy Qch QpJ QhO Qcg QcR QaZ QDf QT3 Qbi QJ QN QT Qaf Qaa QG Qac QU QaOC QbGm QAH Qad Qe0 Qa4 Qar QaI QaPS Qajq QaG Qavk Qlw QaZT Qaqr QaO9 QaPR Qaad Qazi Qd0 Qea Qdp Qaq QY.
Open Scope N_scope.

Import QcIA.


Local Example storage_iteration_checks:
excludes_site(YhI Yblw Yl2)(fun _=>true)Yi1=true /\
Yblw Yi1=false /\scope_route YdgQ add_mark Yi1 /\
scope_route YdZD YbzF Yi1 /\
excludes_site YcCA YOU YcbR=true /\
YOU(strlit "htab_item")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma Ylmf {F}(x y:state 64 F):
code x=Yi ->reached Yi1 x Yi1 y ->y=x.
Proof.
intros C At;destruct(Ya5 _ _ _ _ At)as[(_ & <-)|(p & u & Edge & Tail)];[reflexivity|].
destruct storage_iteration_checks as(_ & _ & _ & _ & Seq & Fn).
pose proof(proj1 storage_inner_bindings_checked)as Closed.
assert(E:excludes_site YcCA YOU p=true).
{ rewrite Yhb0 in Edge;inversion Edge;subst.
- eapply Yeh;[exact Closed|exact C|eassumption|exact Fn].
- exact Seq. }
pose proof(YaT _ _ Closed p u Yi1 y
(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge))E Tail)as Bad;discriminate Bad.
Qed.

Theorem Yhb2 {F}(initial x en:state 64 F)slot:
code initial=Yi ->reached QG.entry_call initial Yi1 x ->
reached Yi1 x Yww en ->Ya en(strlit "slot")slot ->
exists ptr j ls finish v,Ya x(strlit "inner")ptr /\
Ya(set_locals ls(dec_clock x))(strlit "t")ptr /\
Ya(set_locals ls(dec_clock x))(strlit "ordinal")j /\
evaluate(Yh guestFn_htab_item,set_locals ls(dec_clock x))=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord slot;v])),finish).
Proof.
intros Code Root At Arg.
destruct storage_iteration_checks as(Allowed & Off & Route & IndexRoute & _).
destruct(Yg2n Yi1 initial x en Allowed Off Code Root At)
as(c & addr & sl & idx & nv & C & Key & Ref & Ad & Sl & _).
unfold Ya in Arg,Sl;rewrite Arg in Sl;injection Sl as <-.
destruct(Yk3g Yi1 initial x c Route Code Root C)as(site & I & S2 & E).
assert(K:eval site(RField 1(Var Local(strlit "e")))=Some(ValWord slot))by(cbn[eval]in Ref|-*;rewrite <-E;exact Ref).
destruct(Yk3v Yi1 initial x site IndexRoute Code Root I)
as(y & item_en & finish & k & v & AtItem & (ls & rt & Call & ->) & Item & KeyRead & _).
rewrite K in KeyRead;injection KeyRead as <-.
pose proof(YN _ _ Code _ _ Root)as Cx.
pose proof(Ylmf x y Cx AtItem)as ->.
destruct(YhbY x(strlit "inner")(strlit "j")ls rt Cx Call)as(ptr & j & ArgPtr & T & Ord).
exists ptr,j,ls,finish,v;exact(conj ArgPtr(conj T(conj Ord Item))).
Qed.

Theorem Ylmh {F}(initial x en:state 64 F)hp row slot:
code initial=Yi ->reached QG.entry_call initial Yi1 x ->
reached Yi1 x Yww en ->Ya en(strlit "slot")slot ->
Ya x(strlit "inner")(Yv row) ->Ybb x hp row ->
YhJ x(Yv row)slot.
Proof.
intros Code Root At Arg Inner Ready.
destruct(Yhb2 initial x en slot Code Root At Arg)as(ptr & j & ls & finish & v & ArgPtr & T & Ord & Item).
unfold Ya in Inner,ArgPtr;rewrite Inner in ArgPtr;injection ArgPtr as <-.
assert(View:Ybb(set_locals ls(dec_clock x))hp row)by exact(Ya7Y x(set_locals ls(dec_clock x))hp row Ready eq_refl eq_refl eq_refl).
destruct(reusable_item_returns_indexed_address _ _ hp row j(ValWord slot)v View T Ord Item)as(actual & Eq & Indexed).
injection Eq as <-;exact Indexed.
Qed.
End QdA1.

Module QaQD.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qdp QaG QdA1 QtB QaLf Qvu QDf QT3 QNM Qu7 QaR QaPS Qe0 Qajq Qad QAH Qar Qaq QpJ QhO QG QJ Qaf QN QT Qcg QY Qafv Qaa Qac QU.
Open Scope N_scope.

Theorem Ya3O {F}(initial scan inner x en:state 64 F)bs tx msg fence first owns hp outer sources X slot:
code initial=Yi ->reached QG.entry_call initial YbX scan ->
reached YbX scan YgD inner ->reached YgD inner Yi1 x ->
reached Yi1 x Yww en ->Ya en(strlit "slot")slot ->
YZ scan bs tx msg fence first owns ->Yia scan tx hp outer sources ->
Ykj scan inner tx ->
(forall row,List.In row sources ->Yas row=32 ->Ya x(strlit "inner")(Yv row) ->Ybb x hp row) ->
(forall row,List.In row sources ->Yas row=32 ->forall b len a,YV row b len ->YA b len a ->exists pp k,X pp k /\ YA pp k a) ->
Yb5 32 X slot.
Proof.
intros Code Root Inner Item At Arg Runtime Dir Snapshot Ready Coverage.
pose proof(Yn _ _ _ _ _ _ Root Inner)as Enter.
pose proof(Yn _ _ _ _ _ _ Enter Item)as EnterItem.
destruct(Yhb2 initial x en slot Code EnterItem At Arg)as(ptr & j & ls & ret & v & Local & _).
destruct storage_inner_bindings_checked as(Closed & _ & _ & _ & Fixed & _ & _ & Mark & _).
pose proof(YaAe YcCA YOU(strlit "inner")YgD inner Closed(YN _ _ Code _ _ Enter)Fixed Yi1 x Item Mark)as Eq.
assert(AtInner:Ya inner(strlit "inner")ptr)by(unfold Ya;rewrite <-Eq;exact Local).
destruct(Yk5q initial scan inner bs tx msg fence first owns hp outer sources ptr Code Root Inner Runtime Dir Snapshot AtInner)as(row & In & Place & Width).
rewrite <-Place in Local.
pose proof(Ready row In Width Local)as Live.
pose proof(Ylmh initial x en hp row slot Code EnterItem At Arg Local Live)as Indexed.
destruct(YbIi x hp row slot Live Indexed)as(Fit & Words).
rewrite Width in Fit,Words;split;[exact Fit|intros a W;destruct(Words a W)as(b & len & R & CW);exact(Coverage row In Width b len a R CW)].
Qed.
End QaQD.

Module Qbus.
Import QwY QaQB.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Q9f Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qix Qalt Qac1 QiW Qei Q9f Qvv Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import QaLm.
Import Qvu.
Import Qa0c QaWb Qa1Z QapK QpJ.
Import Qa0d QaIW QaQA QaQz QalG Qyv.
Theorem YkRd {F}(initial scan last baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv(Carry:(word 64->N->Prop)->state 64 F->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\Carry X u) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
(forall X u v,Yl v=Yl u ->Carry X u ->Carry X v) ->
(forall X u v,memaddrs v=memaddrs u ->be v=be u ->Yb0 X u v ->Tables X u ->Tables X v ->Ydc u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(Yae true)=FLOOKUP(globals u)(Yae true) ->Carry X u ->Carry X v) ->
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbX scan ->Inv scan ->
w2n bs<=w2n arr+128 ->(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
(forall inner x s X key slot,reached YbX scan YgD inner ->Inv inner ->
reached YgD inner Yi1 x ->Inv x ->reached Yi1 x(Yh guestFn_add_storage_write)s ->
Inv s ->Tables X s ->Carry X s ->Ydc s bs tx buf arr msg owns X ->
Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->
Yb5 32 X slot) ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached YbX scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->YmU s tx a) ->Inv t) ->
evaluate(YbX,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index Run.
assert(Frames:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X & Ts & Work & Extra) & Sep) & Obs & Snap);split;[split|].
- exists X;split;[exact(Y3y u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(YyA u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(Ynm u v msg E Sep).
- exact(conj(YuP baseline u v tx wanted Obs(YF3 u v tx wanted E))(YCo scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yl(Yl u)=Yl u)by(intros[];reflexivity).
pose proof AtStart as(((X0 & T0 & _) & _) & _).
pose proof(proj1(proj1 T0))as Runtime.
assert(Calls:forall inner,reached YbX scan YgD inner ->Inv(Yl inner) ->
YEH YgD inner Inv YgD).
{ intros inner Inner StartInner.
destruct(Frames(Yl inner)inner(eq_sym(Id inner))StartInner)as(_ & _ & SInner).
destruct(Ya0t initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected & Field & SelectedKey).
pose proof(Yn _ _ _ _ _ _ Root Inner)as InnerRoot.
apply(YbQ3 inner Inv(YN _ _(proj1 M)_ _ InnerRoot));intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Pin;pose proof(Yn _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(Yn _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yl s)s(eq_sym(Id s))Pin)as Live.
unfold Yvy,YaiU in Allow;cbn[existsb]in Allow.
pose proof Live as(((X & Ts & Work & Extra) & Sep) & Obs & Snap).
pose proof(Yblr scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Live).
intros a Arg;unfold lookup_code in Look;destruct Qaqr.storage_index_caller_checked as(_ & _ & _ & _ & _ & Decl).
rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(Ybf7 initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as <-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct Qalt.add_decl as(ps & sh & Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(YaS4 initial scan s(proj1 M)Root R)as(caller & key & slot & idx & nv & _ & _ & _ & A & K & I & V & Shape & _).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(Ybf6 initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as <-.
rename selected into key;destruct CurrentKey as(outer & SlotField & Indexed).
pose proof(Ybf1 s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yj s tx 32=Word outer /\YhJ s outer key)by(exists outer;auto).
destruct(Ybf0 initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(Yn _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post & Stable) & Wt & (Desc & Words) & Outer & Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct QaIW.storage_add_keeps_true_index as(Checked & AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Extra)))|exact Stable]|exact(conj(YuP baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YHo scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps & sh & Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(Ybf2 initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post & Stable) & Wt & (Desc & Words) & Outer & Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct QaQA.storage_remove_keeps_true_index as(Checked & AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Extra)))|exact Stable]|exact(conj(YuP baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YHo scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yl last)last(eq_sym(Id last))).
exact(YbQZ initial scan Inv(proj1 M)Root Calls scan last _(reached_root _ _)Run Logic.I(Frames scan _(Id scan)AtStart)).
Qed.





Import QrX Qu7.



Import QaQD QtB.
End Qbus.

Module QbDx.
Import Qyv QalG.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY QaQB.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Q9f Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qix Qalt Qac1 QiW Qei Q9f Qvv Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import Qbus QavT QaW Q6F.





Import QrX Qu7 Qba1.
Import QaQD QtB.
End QbDx.

Module Qbut.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QWn QaLg.
Import QaBV QDZ QaMU.
Import QsV QaFC QK0 Qzi QaHu QaLM QMP Qxh QbA QaXQ Qa00.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=
forall hp st,Yo s hp ->FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv st)) ->
Yay s hp st ->forall b len,YV st b len ->X b len.
Import QAk.

 
Import Qbns QaPl.
Import Qa4u.



Import QbA Qxh.
Import QDZ Qa3b.
Import Qa3c.
Import QWn.
Import QaO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaAA QaPk Qaz4 QaG QaA QY Qas QbC QU QbJ QhO Qiw Qcg QfG QC4 Qaf Qa3 Qei QeP Qak QZ Q78 QaAk Qbf QUI QJ.
Import alignment.
Import QaNx Qvv Qfn Q9f QaPi QTc QaLJ QaKd Qvd Qew Qcs Qan Qai QaW QeY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QaNy QaP3.
Import QsV QaPV Qix QyA.
Import QNs QbT QaG Qar Qaq Qad Qf8.
Import Qawp Q6F Qa3d Qa3e.
Import QAk Qa0b QaTQ Qzi QMP QaFC QK0.
Import QaPl.
End Qbut.

Module Qcku.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QWm Qes Q6V QqU.
Import Qalu QhX.

Import QTq QbpM QqW Qaz.

 
Theorem YkEO(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->YaLk s spec dst ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Yct key(record_key_size spec)x ->exists b len,owns b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YeL s bs arr ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,Yo t hp /\Yv row=dst /\Yay t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\YeL t bs arr.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value R0 Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YxM s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(YYu s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply Yc48;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YcJB s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:YcS s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybg s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:Yay s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv front)(map Yv post)(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,Yct key(Yas item)x ->exists b len,Ymx extended peers b len /\YA b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yas item<=dimword 64)by congruence.
destruct(Ya6s s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(Yz2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=Yvu parts hp top)in *.
set(new:=Ydt item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(Yz2 t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:Yay t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(BlT:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->Yay t top r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L & Wd & Wide & Live).
split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;refine(Keep b len a(or_intror(ex_intro _ r(conj _ Seg)))C).
unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact I. }
pose proof(rows_transfer_same_old s t hp top bs arr old Block BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split.
{ exists top,new;split;[exact P|split;[change(Yv item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact(conj Protected RowsT)].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(YSN t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes[Prefix|[TxPart|(r & I & R)]]Part.
** exact(IndexApart b len p bytes(or_introl Prefix)Part).
** exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YS in *;tauto.
++ split;[exact IndexBuf|split;[exact(YXd s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,Ycr parts records zones b len ->Ycr more records zones b len).
{ intros b len((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:Ycr parts records zones packet(w2n stop-w2n packet) ->
Ycr more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet & Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Ya2T s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in *;lia].
Qed.
End Qcku.

Module QbYK.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.

Import Q18 QbpM QqW Qaz.

 
Theorem YgRd {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(p=buf /\len=64 \/p=YE bs /\len=52 /\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->YeL s bs arr ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\YeL t bs arr.
Proof.
intros M(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX)Choice Before After Own G Dom Byte Write R0.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tr & Fence & Msg & Top & _).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Stop:Yo t hp)by(unfold Yo;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[-> _]]];lia).
assert(WordFrame:forall b n a,YS b n p len ->YA b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YyX s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YS;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(Yg8 s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->YA b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:YZ t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs & TxR & Pivot & Buf & Key).
assert(Protected:Ycr parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> & _)];assumption).
assert(Dt:YcF t hp dir parts records zones).
{ destruct Protected as(Cover & Rows & Zones);pose proof Dir as(_ & _ & _ & _ & _ & C).
eapply(YoN s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YA7 s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,Yay s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->Yay t hp r).
{ intros r(Base & W & Wide & Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yfr s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:Yay t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> & E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Yc1 s hp index b k Ready S);lia. }
assert(HeatT:YzQ t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YaiY s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ylh s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
assert(BlT:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->Yay t hp r).
{ intros r I;apply(Move r(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
exact(RowWords r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))). }
pose proof(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply Yki;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- exact(conj Packet HeatT).
Qed.
End QbYK.

Module QblQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.

Import Qaz4 QTq Qcku QbYK QPD QqW Qaz.

 
Theorem YkES {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret:
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Yct key(record_key_size spec)x ->exists b len,regular b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YeL s bs arr ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\YeL t bs arr.
Proof.
intros regular owns M Init Tin Supported Slot Fit Q D K V R0 Run.
assert(Q2:forall x,Yct key(record_key_size spec)x ->exists b len,owns b len /\YA b len x).
{ intros a W;destruct(Q a W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R))C). }
destruct(YkEO true s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns(fun _ _ H=>H)M Init Tin(or_introl Supported)Slot Fit Q2 D K V R0 Run)as(_ & Tt & _ & Rt).
exact(conj Tt Rt).
Qed.

Theorem Yeiy {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag base packet stop in let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yah bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YeL s bs arr ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\YeL t bs arr.
Proof.
intros base owns key M Sk(Before & After)Early Inv R0 Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,mapped u ->registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->
registered_scan_tables v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
{ intros u v Mu T Mem G D B;apply(YaQY u v bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 Mu T
(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B);intros a _;now rewrite Mem. }
destruct(Yaaq s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Same & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- split;[exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte)|].
exact(Yb9Y s t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Same))R0).
- destruct(YgRd s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv
(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write R0)as(Iu & Ru).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(YkP u mid 40 "k" tx(Yv q)key(proj1 Mu)Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(Yq8 u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yv q)).
{ change(Yj(Yl en)tx 40=Word(Yv q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,Yct key(record_key_size spec)a ->exists b len,Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len /\YA b len a).
{ intros a(j & J & ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold YA;rewrite(Ynn key 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
destruct(YkES en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec(Yv q)key(n2w 1)r Me Ie Member ltac:(cbn;tauto)Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia)Query Tab Key Val(Ypa u en bs _ Entry Ru)Ev)as(Done & Rfin).
pose proof(Yq8 fin mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain & _ & _ & _ & _ & _ & Code & _);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte)|].
exact(Yb9Y mid t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Final))(Ypa fin mid bs _ Exit Rfin)).
Qed.
End QblQ.

Module Qbxf.
Import Qas.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import lemmas.
Import QbX Qbn Qb5 Qbm Qar QaG QaT Qa9 Qbb Qad Qe0 Qa4 Qaq QcV QfT QcT Qfy Qck QT QU QJ Qmy QQ QY QaO Qaj Qab Qa8 Qak Qae.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qb4 QeB Qeb Qfy QaD.
Import QFq.
Import Qas.
Import Qbn Qa9 Qar Qaz QaG Qe2 Qhy Qaq QbT Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qmy QaG QamY.

 
Theorem Yg4W {F}(s t:state 64 F)hp r key value ret(x:word 64):
Ybb s hp r ->Yo s hp ->w2n hp<=w2n Yy ->mapped s ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
88<=w2n x ->w2n x+24<=w2n(Yv r) ->memory t x=memory s x.
Proof.
intros Ready H Hi M T K V Run Lo Below.
pose proof Ready as Ready0.
destruct Ready0 as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & _).
destruct Lay as((Rn & Ro & _) & Rk & _).
apply(YjU s t hp r key value ret Ready H Hi M T K V Run x 24 x Lo(N.le_refl _)).
- unfold YcT in *;lia.
- unfold Ynz,YS;lia.
- unfold YA;lia.
Qed.
End Qbxf.

Module QbrR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv QdV Qt4 Q18 QaEy Qf8 QIu.
Lemma scan_words_same_memory {F}(s t:state 64 F)tx:memory t=memory s ->YnK s t tx.
Proof. unfold YnK,Yj;intros E;rewrite E;auto. Qed.
Lemma scan_words_trans {F}(s u t:state 64 F)tx:
YnK s u tx ->YnK u t tx ->YnK s t tx.
Proof.
intros(A & Fields)(B & Next);split;[exact(eq_trans B A)|intros aw H off I;exact(eq_trans(Next aw(eq_trans A H)off I)(Fields aw H off I))].
Qed.

Import Qbxf Qbes QbrO QbA.
Import Qk2 QaG.

 
Theorem YcLC {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag base packet stop in let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yah bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
YbR2 buf tx s ->forall x:word 64,88<=w2n x ->w2n x+24<=w2n buf ->w2n key+52<=w2n x ->memory t x=memory s x.
Proof.
intros base owns key M Sk(Before & After)Early Inv Run Floor x X88 XBuf XKey.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
destruct(Yaaq s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Same & _)|(u & mid & At & K & G & D & B & Write & Mark & Final & _)].
- pose proof(f_equal fst Same:memory t=memory s)as E;now rewrite E.
- pose proof(YaQY s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv
(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
pose proof(YcAr s u bs tx msg fence first owns key 52(proj1 Inv)Own ltac:(lia)ltac:(lia)Write)as Prefix.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h & os & fs & ws & Hu & _ & Hlim & _ & T72 & _ & _ & _ & _ & Ts & _ & Rows & _ & Grp & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(YkP u mid 40 "k" tx(Yv q)key(proj1 Mu)Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(Yq8 u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Fields:YDl en transaction_code tx(Yv q)key).
{ split;[change(FLOOKUP(globals(Yl en))(strlit "ts")=Some(ValWord tx));now rewrite Entry|].
split;[change(memaddrs(Yl en)(tx+n2w 40)%w);rewrite Entry;exact(proj1 Slot)|].
split;[change(Yj(Yl en)tx 40=Word(Yv q));rewrite Entry;exact(proj2 Slot)|auto]. }
destruct(YeiE en fin bs pl rows n bo arr tx log buf msg fence first packet stop r(ex_intro _ tx(ex_intro _(Yv q)(ex_intro _ key Fields)))Me(proj1 Ie)Ev)as(Head & Keep).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory u)as A.
pose proof(f_equal(@memory 64 F)Exit:memory mid=memory fin)as Z.
pose proof(f_equal fst Final:memory t=memory mid)as E.
assert(Inq:List.In q((os++fs)++ws))by(rewrite Eq;apply List.in_or_app;left;apply List.in_or_app;right;apply List.in_or_app;right;left;reflexivity).
assert(Ready:Ybb en h q).
{ destruct(proj1(Grp)q Inq)as((LowQ & WidthQ & WideQ & ContentQ) & _).
split;[exact LowQ|split;[exact WidthQ|split;[exact WideQ|]]].
apply(Ylh u en h h(Yv q)(Yas q)(table_stride q)(table_lanes q)(table_arrays_at q)ContentQ(N.le_refl _)WidthQ eq_refl).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cellQ _ _;change(memory(Yl en)cellQ=memory u cellQ);now rewrite Entry. }
assert(He:Yo en h)by(change(Yo(Yl en)h);rewrite Entry;exact Hu).
assert(T40:memory s(tx+n2w 40)%w=Word(Yv q)).
{ rewrite<-(Write(tx+n2w 40)%w ltac:(right;rewrite Yq by(pose proof(w2n_lt fence);lia);lia));exact(proj2 Slot). }
assert(Below:w2n x+24<=w2n(Yv q)).
{ unfold YbR2,Y8 in Floor;rewrite T40 in Floor;cbn in Floor;lia. }
rewrite E,Z,(Yg4W en fin h q key(n2w 1)r x Ready He Hlim Me Tab Key Val Ev X88 Below),A.
exact(Write x(or_intror XKey)).
Qed.
End QbrR.

Module QbnF.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns :=
YZ s bs tx msg fence first owns /\YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>Ycr parts records zones packet bytes /\YzQ s hp parts records zones msg).

Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC Qan.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.
Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QhX QbpM QqW Qaz.

 
Theorem YlCB {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes(extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) -> YzA -> Prop):
YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
(forall hp parts records zones old fresh,YcF s hp dir parts records zones ->
YPY parts records zones bs tx buf cell ->
List.Forall2(YaP s tx)tx_rows fresh ->
YcS s hp(Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) ->
(forall r,List.In r(old++fresh) ->Ytz parts records zones r) ->
extra hp parts records zones ->
exists top more rs zs,w2n hp<=w2n top /\ YoA hp parts records zones more rs zs /\
YcF t top dir more rs zs /\
(forall base len a,Ycr parts records zones base len ->YA base len a ->memory t a=memory s a) /\
ending top more rs zs) ->YeL s bs arr ->
YSj t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending /\YeL t bs arr.
Proof.
intros(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads & IX)Dom Byte Global Advance R0.
destruct(Advance hp parts records zones old fresh Dir Regions T Group Sep Reads)as(top & more & rs & zs & Grow & Step & End & Keep & Next).
assert(Below:forall b len,Ycr parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q & cap & Known & Lower & Upper) & _);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,Ycr parts records zones b len ->Ycr more rs zs b len).
{ intros b len R;exact(YVE hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
assert(Move:forall r,Yay s hp r ->Ytz parts records zones r ->Yay t top r).
{ intros r(Base & W & Wide & Live)S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a(S b len Seg)Inside). }
pose proof Regions as(Bs & Tx & Cell & Buf & Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
assert(BlT:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a Bs))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->Yay t top r).
{ intros r I;exact(Move r(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))(Sep r(in_or_app _ _ _(or_introl I)))). }
pose proof(rows_transfer_same_old s t hp top bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a Bs))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep tx 72 a Tx))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* eapply Yki;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a(Sep r I b len Seg)).
* split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|exact(Sep r I)].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply(Keep tx 72 _ Tx).
unfold YA;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready Safe)|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(YauQ hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.

 
Theorem Yd77 {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes
msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->reached YbG b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\
Ybb u h r /\Yj u tx 16=Word(Yv r)) ->
YeL u bs arr ->
registered_scan_tables z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns /\YeL z bs arr.
Proof.
intros M Base Root Target Look Build At Run Low Inv Index R0.
split;[exact(Yd78 start en b u z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build At Run Low Inv Index)|].
destruct Inv as(Tables & Cat).
pose proof Tables as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & After & Bound & _).
pose(Operand:=fun hp old fresh reg parts records zones Rows Group Sep=>
Yale u tx hp old fresh reg parts records zones Rows Group Sep Index).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build At)))as Code.
assert(Key:keeps_key(Yae false)Y9v cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
refine(proj2(YlCB u z bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>Ycr parts records zones packet bytes /\YzQ u hp parts records zones msg)
(fun hp parts records zones=>Ycr parts records zones packet bytes /\YzQ z hp parts records zones msg)
Cat Dom Byte(Yao _ _ vector_index_closed(cmd,u)Code Key _ _ Run)_ R0)).
intros hp parts records zones old fresh Dir Regions T G Sep(Packet & Heat).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Yaih start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (Operand _ _ _ _ _ _ _ T G Sep))
as(top & more & rs & zs & Grow & Step & End & Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split]]]].
+ exact(proj1(YbNT u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End)).
+ exact(Ya2S u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Heat Keep).
Qed.
End QbnF.

Module QcJX.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qa1S QKs Qvd.
Import alignment.
Import Qfn Q9f Qa6P QbOl QbC1 Qau.

Import Qba2 QcjL QbpM Qbeu QqW Qaz.

 
Theorem YjdV input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yq2 false)s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA s msg ->
YeL s bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
evaluate(Yq2 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t /\YbA t msg /\
YeL t bs arr /\forall x:word 64,YA(YE bs)(w2n bo-w2n(YE bs))x ->lo<=w2n x ->memory t x=memory s x.
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yq8 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Yamc false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:YhJ g aw addr)by(change(YhJ(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaD=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaD=Some(ValWord nib));now rewrite En).
pose proof(YcpB input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
pose proof(YbsY input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init) (Ynm s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(Ynm m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YF)with 2701132496 in L;unfold sourceBase;lia).
pose proof(Yn _ _ _ _ _ _ Full A)as AR.
destruct(YdAQ input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia)(Ypa s g bs _ En R0)K88 KBo BoArr)as(RowsM & XM).
destruct(YgQB start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yad _ _ _ D)AR B Low Hi Align Key
(Frame m a After Ready)Sa(Ypa m a bs _ After RowsM)Alloc)as(TabZ & RowsZ).
destruct(YeYU start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yad _ _ _ D)AR B Low Hi Align Key
(Frame m a After Ready)Alloc)as(_ & KeepA).
split;[exact(Frame z t Exit TabZ)|split;[|split;[exact(Ypa z t bs _ Exit RowsZ)|]]].
- exact(Ynm z t msg Exit(Yd65 start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yad _ _ _ D)AR B Low Hi Align Key(Frame m a After Ready)Sa Alloc)).
- intros x XGap Lo.
assert(X88:88<=w2n x)by(unfold YA in XGap;lia).
assert(XBo:w2n x+8<=w2n bo)by(unfold YA in XGap;lia).
change(memory(Yl t)x=memory s x);rewrite Exit;change(memory z x=memory s x).
rewrite(KeepA x X88 ltac:(right;split;[lia|left;lia])).
change(memory(Yl a)x=memory s x);rewrite After;change(memory m x=memory s x).
rewrite(XM x XGap Lo).
change(memory(Yl g)x=memory s x);now rewrite En.
Qed.
End QcJX.

Module QbnG.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qa1S QKs Qvd.
Import Qa8x QaQ4 QaWK Q3n Qew QhO.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import Qfn Q9f QaVc Qba2.
Import Qvv QbeJ.

Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import QaHt Q78 Qpv QdV Qt4 Q18 QaEy Qf8 QIu.
Import Q3n Qbn Qb5 ProtectedGlobal Qc7.
Import QaNx QaQ4 QbYK QcJX QqW Qaz.

 
Theorem Yf8Y {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag base packet stop in
YAK p ->mapped s ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YeL s bs arr ->evaluate(p,s)=(None,t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\
YnK s t tx /\(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) /\YeL t bs arr.
Proof.
intros base owns Piece M K Low Hi Inv R0 Run.
destruct(YKu s t buf p Piece(proj1 M)K ltac:(pose proof(w2n_lt tx);lia)Run)as(_ & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Own:owns buf 64).
{ left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yvk k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(YgRd s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns buf 64 M Inv(or_introl(conj eq_refl eq_refl))Low Hi Own G D Byte Words R0)as(Tb & Rb).
split;[exact Tb|split;[exact(YcAr s t bs tx msg fence first owns buf 64(proj1 Inv)Own ltac:(lia)Hi Words)|split;[exact Words|exact Rb]]].
Qed.

 
Theorem Ygan input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->reached Ydw x index_body en ->
FLOOKUP(globals en)Ybz=Some(ValWord buf) ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Tables en ->
aligned 3 buf ->YbA en msg ->
YeL en bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->((Tables t /\YbA t msg) /\Ymn en t tx(Yfx owns lo bs arr buf)) /\
YeL t bs arr /\forall x:word 64,YA(YE bs)(w2n bo-w2n(YE bs))x ->lo<=w2n x ->memory t x=memory en x.
Proof.
intros owns Tables D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable R0 K88 KBo BoArr ArrBuf Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx.
pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yq8 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(wanted:=Yfx owns lo bs arr buf).
set(Gap:=fun x:word 64=>YA(YE bs)(w2n bo-w2n(YE bs))x).
set(Inv:=fun u=>((Tables u /\YbA u msg) /\Ymn en u tx wanted) /\
YeL u bs arr /\forall x,Gap x ->lo<=w2n x ->memory u x=memory en x).
assert(Transfer:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((Tu & Su) & O) & Ru & Xu).
split;[exact(conj(conj(Frame u v E Tu)(Ynm u v msg E Su))(YuP en u v tx wanted O(YF3 u v tx wanted E)))|].
split;[exact(Ypa u v bs _ E Ru)|].
intros y G Ly;rewrite<-(Xu y G Ly);exact(f_equal(fun z=>memory z y)E). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
apply(Transfer(Yl t)t(eq_sym(Id t))).
refine(YceB en buf Inv Me _ _ t ret KB(Transfer en _(Id en)
(conj(conj(conj Init Stable)(YF3 en en tx wanted eq_refl))(conj R0(fun y _ _=>eq_refl))))Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YKu a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(((Ta' & Sa) & O) & Ra & Xa).
destruct(Yf8Y a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ra Ev)as(Tb & Fd & Words & Rb).
split;[split;[exact(conj Tb(Yanr a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev))|]|split;[exact Rb|]].
+ apply(YuP en a b tx wanted O);split;[exact Fd|intros w(_ & _ & _ & Away & _);exact(Words w Away)].
+ intros y G Ly;rewrite(Words y ltac:(left;unfold Gap,YA in G;lia));exact(Xa y G Ly).
- intros a b v Reach Key Ta Ev.
destruct(YaL0 start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1 Init)KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(Yn _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out a _ D Root OA),
<-(YkW input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en(Yq2 false)a)in Reach.
pose proof(YaN _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(((Ta' & Sa) & O) & Ra & Xa).
destruct(YjdV input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ra K88 KBo BoArr ArrBuf Ev ltac:(lia))
as(Tb & Sb & Rb & Xb).
split;[split;[exact(conj Tb Sb)|]|split;[exact Rb|]].
+ exact(YuP en a b tx wanted O(YeAs input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ev ltac:(lia))).
+ intros y G Ly;rewrite(Xb y G Ly);exact(Xa y G Ly).
Qed.
End QbnG.

Module QbrS.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QaLg.
Import QaBV QaMU.
Import QsV QaFC QK0 Qzi QaHu QaLM QMP QaXQ Qa00.
Import QAk.
Import Qbns QaPl.
Import Qa4u.
Import QbA Qxh.
Import QDZ Qa3b.
Import Qa3c.
Import QWn.
Import QaO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QXn QaR QQ QG Qaa Qac Qab QN QT Qm8 QbR Qaz Qzu QdF Qym QiW Qa6 Qaj.
Import QaAA QaPk Qaz4 QaG QaA QY Qas QbC QU QbJ QhO Qiw Qcg QfG QC4 Qaf Qa3 Qei QeP Qak QZ Q78 QaAk Qbf QUI QJ.
Import alignment.
Import QaNx Q9f QaPi QTc QaLJ QaKd Qvd QaW QeY.
Import QaNy QaP3.
Import QsV QaPV.
Import QNs QbT QaG Qar Qaq Qad Qf8.
Import Qawp Qa3d Qa3e.
Import Qa0b QaTQ QaFC.
Import QaPl.
Import Qbut QqW.
Import Qxh.
Import QMP.
Import QK0.
Import Qfn.
Import Qai.
Import Qan.
Import Qcs.
Import Qew.
Import Q6F.
Import Qm8.
Import Qaj.
Import Qaz.
Import QbR.
Import QbC.
Import Qi4.

Import Qes QyA QaAB QaIp.
Import Qa4 Qzi QCI.
Import QAk QPz QwS QaXQ Qix QaR QhX Qem Qbm.
Import QblQ QbrR QbnF QaAk Qbco QbnG Qbes QbA.
Import Qck Qfy QaA Qbn Qvv.

 
Theorem YhXW input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n YF)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->
Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n(YE bs)+52<=w2n bo ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydw x(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yl caller) ->Inv(Yl fin) ->
YeL(Yl caller)bs arr ->YeL((Yl fin))bs arr /\(forall y:word 64,YA(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory(Yl fin)y=memory(Yl caller)y) /\forall off,16<=off /\off+8<=72 ->memory(Yl fin)(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan Ord Low BoArr ArrBuf KBo52 caller ls fin rv u At Ev Pre _ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ ToScan At)as To.
destruct Pre as(((X & Inc & T & Mk) & Sc) & _ & _).
destruct(Yav5(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoV input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
destruct(proj1 Tu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
pose proof(Ypa(Yl caller)u bs _ eq_refl Rc)as Ru.
destruct(Yeiy u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ru Ev)as(_ & Rf).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
split;[exact(Ypa fin(Yl fin)bs _(Id fin)Rf)|split].
2:{ pose proof(proj1 Ord)as Ob.
intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w).
rewrite(YcLC u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ReadFloor(bo+n2w off)%w ltac:(lia)ltac:(lia)ltac:(lia));reflexivity. }
intros y G Ly Ky.
assert(Y88:88<=w2n y)by(unfold YA in G;destruct Ord as(Ob & _);lia).
assert(YBuf:w2n y+24<=w2n buf)by(unfold YA in G;lia).
change(memory fin y=memory(Yl caller)y).
rewrite(YcLC u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ReadFloor y Y88 YBuf Ky).
reflexivity.
Qed.

Theorem Yilq(start en b x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n YF)in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
reached Ybk en YbG b ->reached YbG b Ydw x ->
sourceBase<=w2n msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
88<=w2n(YE bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(YE bs)<=w2n bo ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ydw x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->
YeL u bs arr ->YeL(z)bs arr /\(forall y:word 64,YA(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory z y=memory u y) /\forall off,16<=off /\off+8<=72 ->memory z(bo+n2w off)%w=memory u(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X & Inc & Rg & Mk) & Su) & Ret & _)_ Ru.
destruct Rg as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\ Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(Y83 x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
destruct(Yd77 start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv
M Base Root Target Look Build(Yn _ _ _ _ _ _ Scan At)Run Low Tu Key Ru)as(_ & Rz).
destruct(YYu u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tu)as(Group & Cat).
destruct(Yc8g start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv
M Base Root Target Look Build Scan At Run Group Cat Rx Capture Ret)as(Keep & _).
split;[exact Rz|split].
- intros y G Ly Ky;unfold YA in G;exact(Keep y ltac:(lia)ltac:(lia)).
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
exact(Keep(bo+n2w off)%w ltac:(lia)ltac:(lia)).
Qed.

Theorem Yh11 input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n YF)in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->
FLOOKUP(globals x)Ybz=Some(ValWord buf) ->FLOOKUP(globals x)YaD=Some(ValWord nib) ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
registered_scan_tables x bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
aligned 3 buf ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n bo+88<=w2n arr ->lo<=w2n bo ->
forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydw x(Yh guestFn_idx_start_account)u ->
evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yl caller) ->Inv(Yl fin) ->
YeL(Yl caller)bs arr ->YeL((Yl fin))bs arr /\(forall y:word 64,YA(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory(Yl fin)y=memory(Yl caller)y) /\forall off,16<=off /\off+8<=72 ->memory(Yl fin)(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan KB Nib L F I Before Hi U P Capture Init Align K88 KBo BoArr ArrBuf BoArr88 LoBo caller ls fin rv u At Ev Time((_ & Sc) & _)_ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(Ya1H start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybz=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))Ybz=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaD=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaD=Some(ValWord nib));now rewrite Fr).
pose proof(Ypa(Yl caller)u bs _ eq_refl Rc)as Ru.
destruct(Ygan input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture
(Ypw x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))
(Yq8 x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(Ynm(Yl caller)u msg eq_refl Sc)Ru K88 KBo BoArr ArrBuf Ev Time)
as((_ & Obs) & Rf & Xf).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
split;[exact(Ypa fin(Yl fin)bs _(Id fin)Rf)|split].
- intros y G Ly Ky;change(memory fin y=memory(Yl caller)y);rewrite(Xf y G Ly);reflexivity.
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w).
rewrite(proj2 Obs(bo+n2w off)%w);[reflexivity|].
split;[unfold lo in *;lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists bo,72;split;[left;left;left;unfold Ybp,journal_output_regions,YJu;right;right;right;left;left;right;left;split;reflexivity|unfold YA;lia].
Qed.
End QbrS.

Module QGa.
Import QsV.
Import QWn.
Import Qawp Q4N Q8q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaAA QaPk Qaz4 QaG QaA QY Qas QbC QU QbJ QhO Qiw Qcg QfG QC4 Qaf Qa3 Qei QeP Qak QZ Q78 QaAk Qbf QUI QJ.
Import alignment.
Import QaNx Qvv Qfn Q9f QaPi QTc QaLJ QaKd Qvd Qew Qcs Qan Qai QaW QeY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QaNy QaP3.
Import panLang.
Import QaYY QT3 QcE Qf2 Qah QQA Qvv QUI Qbx QaO Qn4 QdV Qbm QbI QaT Qa9 QaP.
Local Abbreviation scan_loop:=(While outer_guard Ydw).
Import QAO QKU.
Import QyA QNs QbT QaG Qar Qaq Qad Qf8.

Import Qa1d Qa1Y Qbco QwS QAk QsV Q9f QaR Qix.

 

Import QbrS QqW Qaz.

 
Definition YnL(b:state 64 HostMemory.HostMemory)(bs bo arr tx buf:word 64)(lo:N)(u:state 64 HostMemory.HostMemory):Prop:=
YjJ u bs tx buf arr /\YeL u bs arr /\
(forall y:word 64,YA(YE bs)(w2n bo-w2n(YE bs))y ->lo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory u y=memory b y) /\
forall off,16<=off /\off+8<=72 ->memory u(bo+n2w off)%w=memory b(bo+n2w off)%w.
End QGa.

Module QbHb.
Import Q9o.
Import QaQz.
Import QapK.
Import Qyv QalG.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY QaQB.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Q9f Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qix Qalt Qac1 QiW Qei Q9f Qvv Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import Qbus QavT QaW Q6F.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QrX Qu7 Qba1.
Import QaQD QtB.
Import QbDx QwS Qare Qa1X QaR Qix.

 



 
End QbHb.

Module QaWd.
Import QOr QdL.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QWn QaLg.
Import QaBV QDZ QaMU.
Import QsV Qasx QTr QPS Qak.

Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC Qan.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import QaA QY QT QU Qck QZ QaD Qge QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.
Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QcbF QbpM Q18 QqW Qaz Qi4.
Import QmF.

 
Theorem Ya60 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop):
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Ydc s bs tx buf arr msg owns X ->
memaddrs t=memaddrs s ->be t=be s ->Yb0 X s t ->YeL s bs arr ->YeL t bs arr.
Proof.
intros(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & _)(_ & _ & _ & _ & Cover)Dom Byte Keep R0.
pose proof Runtime as(h & oo & ff & ww & Ptr & Al & Max & BsTx & TxF & FM & MF & FH & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(YyX s bs tx msg fence first hp owns Runtime H)as(os & fs & ws & Bl & Tr & Warm & Gr & _).
assert(Frame:forall a,YhQ bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os fs ws H Bl Tr Warm Gr a C)as(p & k & A & S);exact(Keep p k a A S). }
assert(BoEq:old=os).
{ apply(Yg8 s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->Yay t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
exact(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0).
Qed.
End QaWd.

Module QbKC.
Import Q9o.
Import QaQz.
Import QapK.
Import Qyv QalG.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY QaQB.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Q9f Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qix Qalt Qac1 QiW Qei Q9f Qvv Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import Qbus QavT QaW Q6F.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QrX Qu7 Qba1.
Import QaQD QtB.
Import QbDx QwS Qare Qa1X QaR Qix.

 

Import QbHb QGa QaWd QqW Qaz Qi4.

 
End QbKC.

Module QbYL.
Import Q9o.
Import QaQz.
Import QapK.
Import Qyv QalG.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY QaQB.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Q9f Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qix Qalt Qac1 QiW Qei Q9f Qvv Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import Qbus QavT QaW Q6F.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QrX Qu7 Qba1.
Import QaQD QtB.
Import QbDx QaR Qix.

 

Import QbHb QbKC QGa QaWd QqW Qaz Qi4.
Import Qare QwS QajU Qagz QgA QmF Qa1X.

 
End QbYL.

Module QaVs.
Import Q9o.
Import QaQz.
Import QapK.
Import Qyv QalG.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY QaQB.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Q9f Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qix Qalt Qac1 QiW Qei Q9f Qvv Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import Qbus QavT QaW Q6F.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QrX Qu7 Qba1.
Import QaQD QtB.
Import QbDx QwS Qare Qa1X QaR Qix.

 

Import QbHb QGa QaWd QbKC QqW Qaz Qi4.
Import QOr QcbF QDZ QdL QsV.

 
Lemma Ya61 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X:word 64->N->Prop):
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
Ydc s bs tx buf arr msg owns X ->Yb0 X s t ->
forall a,YA tx 72 a ->memory t a=memory s a.
Proof.
intros(Runtime & _)(_ & _ & _ & _ & Cover)Keep a C.
pose proof Runtime as(h & oo & ff & ww & Ptr & _).
destruct(YyX s bs tx msg fence first h owns Runtime Ptr)as(os & fs & ws & Bl & Tr & Warm & Gr & _).
destruct(Cover h os fs ws Ptr Bl Tr Warm Gr a(or_intror(or_introl C)))as(p & k & A & S);exact(Keep p k a A S).
Qed.

 
End QaVs.

Module Qcvt.
Import Q9o.
Import QaQz.
Import QapK.
Import Qyv QalG.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY QaQB.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Q9f Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qix Qalt Qac1 QiW Qei Q9f Qvv Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import Qbus QavT QaW Q6F.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QrX Qu7 Qba1.
Import QaQD QtB.
Import QbDx QaR Qix.

 

Import QbHb QbKC QaVs QbYL QGa QaWd QqW Qaz Qi4.
Import Qare QwS QajU Qagz QgA QmF Qa1X.

 
End Qcvt.

Module QdA2.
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
Import QbrP QWn QayO QaA Qf8 QbR Qbb QbM Qeb Qew Qas QhO Qm8 QY QT Qah QaTQ QarM Q6F QU QbC Qan Qaj Qfn QAk QavM QQ Qa6 QlT Qyn Qcs QK0 Qab Qai Qdp QJ QbW QbA Qzi Qes Qix Qaa QaG Qac0 QN QMP QXn Qaq Qar QG Qaz QsV Qxh QaO Qcg QbJ Qad Qbm QaT Qcb Qazl QNs.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qah.entry_ok(Yae true)Y9v)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
 

Import SourceSemantics.
 
Theorem Yk2Q {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X Y:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
YOd u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
YOd z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
YnK x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
forall(stop:word 64)len0(sources:word 64->N->Prop)b0,w2n msg+176<=w2n fence+len0 ->
Yj1 b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources ->
Ybx u msg ->Ybx z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Low Ru Rz Rx Capture Retained BsBuf BufTx stop len0 sources b0 Fit((Runtime & Cat) & _).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\ Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(Y83 x u bs tx msg fence first _ Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & _ & _ & _ & _ & _ & _ & _ & _ & _ & Regions & (_ & Slab) & _).
pose proof Runtime as(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tl & _ & Gr & ND & _).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(Yale u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(Yaih start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)
as(top & more & rs & zs & Grow & _ & End & Keep).

apply(YqU u z msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep fence len0 a);[exact Slab|unfold YA in *;lia].
Qed.
Theorem Yk0V input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->
YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydc u bs tx buf arr msg owns X ->
YOd fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Ybx u msg ->Ybx fin msg.
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong & Span & Apart & ReadFloor & CovIx).
destruct Rf as(StrongF & SpanF & SepF & FloorF & _).
destruct Wu as(Cover & Xb & Xp & Cov & LC).
pose proof(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoV input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
pose proof(proj1 Tu)as(hu & os & fs & ws & H & A & L & BsTx & TxF & FM & MF & FH & Block & Ts & Bl & Tl & _ & Gr & ND & _).
rewrite Block in B;injection B as <-.
destruct(Yeiw u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Ygy u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>YaJH u fin hp top X H T))as(_ & Origin & _ & _).
set(key:=YE bs)in *.
destruct Ord as(KeyLo & KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg u tx _ fs spec Tl Member)as(xs & q & ys & Eq & Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->Ybb u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,YV q p size ->YS key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold YS in *;lia. }
destruct Rq as(Slot & _).
pose proof(w2n_lt fence).
destruct(YaM6 u fin hu tx key q rv Mu H A L Sk ltac:(lia)ltac:(lia)Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top & Pt & _ & Grow & _) & _ & Keep).

apply(YqU u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep msg 176 a);[lia|lia|lia|unfold YS;lia| |exact C].
intros c w Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold YS in *;lia.
Qed.
Theorem Yk1u input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->reached Ydw x(Yh guestFn_idx_start_account)u ->
FLOOKUP(globals u)Ybz=Some(ValWord buf) ->FLOOKUP(globals u)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YAy u bs X ->
YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
aligned 3 buf ->YbA u msg ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
YOd fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
Ybx u msg ->Ybx fin msg.
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf.
destruct Ru as(Input & Span & Apart & ReadFloor & CovIx).
assert(Initial:YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X u dir packet) /\ YLt u dir buf /\YrR u bs /\Y8(memory u)tx 40=Y8(memory u)tx 40 /\Yq0 u u)
by exact(conj Input(conj Span(conj Apart(conj eq_refl(YB5 u u eq_refl))))).
pose proof(proj1 Input)as(hu & os & fs & ws & H & A & Lim & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & _ & Gr & ND & _).

set(K:=fun(b:word 64)(len:N)=>b=msg /\len=176).
assert(KBd:forall h b len,Yo u h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b).
{ intros h b len Hh(-> & ->);assert(h=hu)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in *;change(w2n YF)with 2701132496 in *. lia. }
assert(KBf:forall b len,K b len ->YS b len buf 64)by(intros b len(-> & ->);right;lia).
assert(K72:forall h r,Yo u h ->Ybb u h r ->Yj u bs 72=Word(Yv r) ->Yat K r).
{ intros h r Hh R Gr72.
destruct(YCD _ _ _ 6%nat YaC Bl eq_refl)as(q & J & ((_ & Slot) & _)).
change(Yj u bs 72=Word(Yv q))in Slot.
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;eapply List.nth_error_In;exact J).
assert(r=q)by(apply(Ya6 u h hu r q R(proj1(proj1 Gr q Iq)));congruence);subst r.
intros b len c w(-> & ->)Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold YS in *;lia. }
assert(KAI:forall h r,Yo u h ->Yay u h r ->FLOOKUP(globals u)(Yae false)=Some(ValWord(Yv r)) ->Yat(YtV K buf)r).
{ intros h r Hh R N b len c w[(-> & ->)|(-> & ->)]Sc.
- pose proof(proj1(Stable h r Hh N R c w Sc));unfold YS in *;lia.
- destruct(proj2 Input)as(hc & parts & records & zones & old & fresh & ai & Pc & Dir & B & T & G & Strong & Sep & NameAI & WidthAI & StartAI & ReadyAI & ApartAI & BufAI & _).
assert(r=ai).
{ apply(Ya6 u h hc r ai(YaO u h r R)(YaO u hc ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;exact(BufAI buf 64 c w(conj eq_refl eq_refl)Sc). }
pose proof(Yfl2 input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
apply(YqU u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;exact(Kept msg 176 a(conj eq_refl eq_refl)C).
Qed.
End QdA2.

Module QcJY.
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
Import Qxh.
Import QMP.
Import QK0.
Import Qfn.
Import Qai.
Import Qan.
Import Qcs.
Import Qew.
Import Q6F.
Import Qm8.
Import Qaj.
Import Qaz.
Import QbR.
Import QbC.
Import Qi4.
Import QbA.
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes Qix QyA QaAB QaIp.
Import Qa4 Qzi QCI.
Example vector_storage_index_closed:forallb(Qah.entry_ok(Yae true)Y9v)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import QAk QPz QwS QaXQ Qix QaR QhX Qem Qbm.

 

Import SourceSemantics.
Import QaTQ QarM Qf8 Qa6 Qawp QsV Qbf.
Import QWn Qa0b QbrP Qcm QbO Qcu Qax QfC Qf1 Qeb QjS.
Import Qbco.


Import QaBI QaLm QakC.

 
Lemma YcAv {F}(s t:state 64 F)bs tx hp os fs ws:
List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybb s hp r) ->
List.NoDup(map Yv((os++fs)++ws)) ->
w2n tx+72<dimword 64 ->Yb0(scan_kept s bs tx(os++fs))s t ->
YNA s t tx.
Proof.
intros Bl Tl Rd ND Fit Keep.
split;[exact(YaH0 s t _ tx 72 32 Keep(or_intror(or_introl(conj eq_refl eq_refl)))ltac:(lia)Fit)|].
intros h src Live Slot.
destruct(Ybg s tx _ fs(Build_record_table 32 20 24 8)Tl ltac:(cbn;tauto))
as(xs & q & ys & Eq & (_ & Stamp) & Width & _).
assert(Q:List.In q fs)by(rewrite Eq;apply List.in_elt).
assert(Qi:List.In q(os++fs))by(apply List.in_or_app;now right).
change(Yj s tx 32=Word(Yv q))in Stamp.
assert(src=q)by(apply(Ya6 s h hp src q Live(Rd q Qi));congruence);subst src.
destruct(Ybg s bs _ os YaC Bl ltac:(apply List.in_or_app;right;now left))
as(us & mark & vs & B & (_ & M) & _).
change(Yj s bs 72=Word(Yv mark))in M.
assert(NeB:Yv q<>Y8(memory s)bs 72).
{ change(Yv q<>theWord(Yj s bs 72));rewrite M.
rewrite <-List.app_assoc in ND.
intros E;apply(YaGM os(fs++ws)mark q ND);[rewrite B;apply List.in_elt|apply List.in_or_app;now left|symmetry;exact E]. }
destruct(Ybg s tx _ fs(Build_record_table 40 52 56 8)Tl ltac:(cbn;tauto))
as(us1 & codeRow & vs1 & C & (_ & Code) & W & _).
change(Yj s tx 40=Word(Yv codeRow))in Code.
assert(NeT:Yv q<>Y8(memory s)tx 40).
{ change(Yv q<>theWord(Yj s tx 40));rewrite Code;intro E.
assert(I:List.In codeRow(os++fs))by(apply List.in_or_app;right;rewrite C;apply List.in_elt).
pose proof(Ya6 s hp hp q codeRow(Rd q Qi)(Rd codeRow I)E)as Same.
change(Yas q=20)in Width;change(Yas codeRow=52)in W;congruence. }
intros p n a S A;apply(Keep p n a);[right;right;exists q;auto|exact A].
Qed.

Theorem YlIh {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X Y:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
YOd u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
YOd z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
YnK x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YjJ u bs tx buf arr ->(YNA u z tx /\(Ywa u bs ->Ywa z bs)) /\YjJ z bs tx buf arr /\(forall a,YA tx 72 a ->memory z a=memory u a).
Proof.
intros M Base Root Target Look Build Scan At Run Low Ru Rz Rx Capture Retained BsBuf BufTx P.
destruct Ru as(Input & Span & Apart & ReadFloor & CovIx).
destruct Rz as(InputZ & SpanZ & SepZ & FloorZ & _).
destruct(YfmJ start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv X M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span)as(Origin & _ & _).
destruct Input as(Runtime & Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\ Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(Y83 x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp & parts & records & zones & old & fresh & ix & Ptr & Dir & B & T & G & Strong & Sep & _ & _ & _ & _ & _ & _ & _ & _ & _ & Regions & _).
pose proof Runtime as(h & os & fs & ws & H & Al & Max & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tl & _ & Gr & ND & _).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(Yale u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(Yaih start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)
as(top & more & rs & zs & Grow & _ & End & Keep).
assert(Rd:forall r,List.In r(os++fs) ->Ybb u hp r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(Eo:old=os).
{ apply(Yr0 u hp hp bs _ old os B Bl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl I))))|intros r I;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(Yr0 u hp hp tx _ fresh fs T Tl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror I))))|intros r I;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct Regions as(Bs & Trr & _).
assert(Kept:Yb0(scan_kept u bs tx(os++fs))u z).
{ intros b0 len a K C;apply(Keep b0 len a);[|exact C].
destruct K as[(-> & ->)|[(-> & ->)|(r & Ir & _ & _ & S)]];[exact Bs|exact Trr|exact(Sep r Ir b0 len S)]. }
assert(Grows:forall h',Yo z h' ->w2n hp<=w2n h').
{ intros h' P';pose proof(proj1 End)as Pt;unfold Yo in Pt,P';rewrite Pt in P';injection P' as <-;exact(proj1 Grow). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[split;[exact(YcAv u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(Ye4F u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(Yfa0 u z bs tx buf arr dir hp os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanZ FloorZ
(YbNQ z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputZ)SepZ P).
Qed.




Theorem YiVK input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->
YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydc u bs tx buf arr msg owns X ->
YOd fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YjJ u bs tx buf arr ->(YNA u fin tx /\(Ywa u bs ->Ywa fin bs)) /\YjJ fin bs tx buf arr /\(forall a,YA tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx P.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong & Span & Apart & ReadFloor & CovIx).
destruct Rf as(StrongF & SpanF & SepF & FloorF & _).
destruct Wu as(Cover & Xb & Xp & Cov & LC).
pose proof(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoV input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
pose proof(proj1 Tu)as(hu & os & fs & ws & H & A & L & BsTx & TxF & FM & MF & FH & Block & Ts & Bl & Tl & _ & Gr & ND & _).
rewrite Block in B;injection B as <-.
destruct(Yeiw u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Ygy u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>YaJH u fin hp top X H T))as(_ & Origin & _ & _).
set(key:=YE bs)in *.
destruct Ord as(KeyLo & KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg u tx _ fs spec Tl Member)as(xs & q & ys & Eq & Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->Ybb u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,YV q p size ->YS key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold YS in *;lia. }
destruct Rq as(Slot & _).
pose proof(w2n_lt fence).
destruct(YaM6 u fin hu tx key q rv Mu H A L Sk ltac:(lia)ltac:(lia)Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top & Pt & _ & Grow & _) & _ & Keep).
assert(Q40:Yv q=Y8(memory u)tx 40).
{ destruct Slot as(_ & G40);change(Yj u tx 40=Word(Yv q))in G40;change(Yv q=theWord(Yj u tx 40));rewrite G40;reflexivity. }
assert(Kept:Yb0(scan_kept u bs tx(os++fs))u fin).
{ intros b0 len a K C;destruct K as[(-> & ->)|[(-> & ->)|(r & Ir & N72 & N40 & S)]].
- apply(Keep bs 80 a);[lia|lia|lia|unfold YS;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)bs 80 c w BsOwn Sc).
- apply(Keep tx 72 a);[lia|lia|lia|unfold YS;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)tx 72 c w TxOwn Sc).
- assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr & Wr & Wide & Live).
destruct(Ycu u hu _ _ _ _ Live Lr Wide b0 len S)as(B1 & B2 & B3).
apply(Keep b0 len a B1 B2 B3);[|intros c w Sc|exact C].
+ pose proof(proj2(proj1 Gr r Ir')key 64 b0 len KeyOwn S)as Ap;unfold YS in *;lia.
+ refine(proj2 Gr q r Iq Ir' _ b0 len c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
assert(Grows:forall h',Yo fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yo in Pt,P';rewrite Pt in P';injection P' as <-;lia. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
split;[split;[exact(YcAv u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(Ye4F u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(Yfa0 u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF
(YbNQ fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ StrongF)SepF P).
Qed.




Theorem Yi7z input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->reached Ydw x(Yh guestFn_idx_start_account)u ->
FLOOKUP(globals u)Ybz=Some(ValWord buf) ->FLOOKUP(globals u)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YAy u bs X ->
YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
aligned 3 buf ->YbA u msg ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
YOd fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
YjJ u bs tx buf arr ->(YNA u fin tx /\(Ywa u bs ->Ywa fin bs)) /\YjJ fin bs tx buf arr /\(forall a,YA tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf Prot.
destruct Ru as(Input & Span & Apart & ReadFloor & CovIx).
destruct Rf as(InputF & SpanF & SepF & FloorF & _).
assert(Initial:YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X u dir packet) /\ YLt u dir buf /\YrR u bs /\Y8(memory u)tx 40=Y8(memory u)tx 40 /\Yq0 u u)
by exact(conj Input(conj Span(conj Apart(conj eq_refl(YB5 u u eq_refl))))).
destruct(Ygam input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable Ev Cut)
as(Y' & _ & _ & _ & (_ & _ & _ & _ & Origin)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ ToScan At)))as Cu.
pose proof(proj1 Input)as(hu & os & fs & ws & H & A & Lim & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & _ & Gr & ND & _).
destruct(proj2 Input)as(hc & parts & records & zones & old & fresh & ai & Pc & Dir & B & T & G & Strong & Sep & NameAI & WidthAI & StartAI & ReadyAI & ApartAI & BufAI & _).
assert(hc=hu)by(unfold Yo in Pc,H;rewrite H in Pc;now injection Pc);subst hc.
assert(Rd:forall r,List.In r(os++fs) ->Ybb u hu r)by(intros r Ir;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl Ir))))).
assert(Eo:old=os).
{ apply(Yr0 u hu hu bs _ old os B Bl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(Yr0 u hu hu tx _ fresh fs T Tl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct(Ybg u bs _ _ YaC Bl ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & (Slot72 & _ & _)).
assert(Iq:List.In q(os++fs))by(apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(Q72:Yv q=Y8(memory u)bs 72).
{ destruct Slot72 as(_ & G72);change(Yj u bs 72=Word(Yv q))in G72;change(Yv q=theWord(Yj u bs 72));rewrite G72;reflexivity. }
assert(PreOwn:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold Ybp;right;right;right;right;right;split;reflexivity).
assert(BufOwn:owns buf 64)by(left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(InAll:forall r,List.In r(os++fs) ->List.In r((os++fs)++ws))by(intros r Ir;apply List.in_or_app;now left).
assert(Above:forall r b len,List.In r(os++fs) ->YV r b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hu /\24<=len).
{ intros r b len Ir S;destruct(Rd r Ir)as(Lr & Wr & Wide' & Live).
destruct(Ycu u hu _ _ _ _ Live Lr Wide' b len S)as(B1 & B2 & B3).
pose proof(proj2(proj1 Gr r(InAll r Ir))_ _ b len PreOwn S)as Ap;unfold YS in Ap;change(w2n(n2w 88:word 64))with 88 in Ap;lia. }
set(K:=scan_kept u bs tx(os++fs)).
assert(LoB:lo<=w2n bs)by exact L.
assert(KBd:forall h b len,Yo u h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b).
{ intros h b len Hh Kb;assert(h=hu)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in LoB;change(w2n YF)with 2701132496 in LoB.
destruct Kb as[(-> & ->)|[(-> & ->)|(r & Ir & _ & _ & S)]];[lia|lia|destruct(Above r b len Ir S);unfold lo;lia]. }
assert(KBf:forall b len,K b len ->YS b len buf 64).
{ intros b len[(-> & ->)|[(-> & ->)|(r & Ir & _ & _ & S)]];unfold YS;[lia|lia|].
pose proof(proj2(proj1 Gr r(InAll r Ir))buf 64 b len BufOwn S)as Ap;unfold YS in Ap;lia. }
assert(K72:forall h r,Yo u h ->Ybb u h r ->Yj u bs 72=Word(Yv r) ->Yat K r).
{ intros h r Hh R Gr72;assert(h=hu)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=q).
{ apply(Ya6 u hu hu r q R(Rd q Iq));rewrite Q72;change(Yv r=theWord(Yj u bs 72));rewrite Gr72;reflexivity. }
subst r;intros b len c w Kb Sc;destruct(Above q c w Iq Sc)as(Cq & _).
destruct Kb as[(-> & ->)|[(-> & ->)|(r & Ir & N72 & _ & S)]].
- unfold YS;lia.
- exact(proj2(proj1 Gr q(InAll q Iq))tx 72 c w TxOwn Sc).
- refine(proj2 Gr q r(InAll q Iq)(InAll r Ir)_ b len c w S Sc);rewrite Q72;intros E;apply N72;now rewrite E. }
assert(KAI:forall h r,Yo u h ->Yay u h r ->FLOOKUP(globals u)(Yae false)=Some(ValWord(Yv r)) ->Yat(YtV K buf)r).
{ intros h r Hh R N;assert(h=hu)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=ai).
{ apply(Ya6 u hu hu r ai(YaO u hu r R)(YaO u hu ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;intros b len c w[Kb|Bf]Sc;[|exact(BufAI b len c w Bf Sc)].
destruct Kb as[(-> & ->)|[(-> & ->)|(r & Ir & _ & _ & S)]].
- pose proof(ApartAI(n2w 88)(w2n bs+80-88)c w(or_introl(conj eq_refl eq_refl))Sc)as Ap;unfold YS in Ap|-*;change(w2n(n2w 88:word 64))with 88 in Ap;unfold lo in LoB;change(w2n YF)with 2701132496 in LoB;lia.
- exact(ApartAI tx 72 c w(or_intror(or_introl(conj eq_refl eq_refl)))Sc).
- exact(ApartAI b len c w(or_intror(or_intror(ex_intro _ r(conj Ir S))))Sc). }
pose proof(Yfl2 input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
destruct(Yhk(Yh guestFn_idx_start_account)u fin(w2n hu)rv Cu eq_refl eq_refl eq_refl(ex_intro _ hu(conj H(conj(N.le_refl _)Lim)))Ev)as(top & Pt & GrowT).
assert(Grows:forall h',Yo fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yo in P';rewrite Pt in P';injection P' as <-;exact(proj1 GrowT). }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
pose proof(w2n_lt fence).
split;[split;[exact(YcAv u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(Ye4F u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(Yfa0 u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF
(YbNQ fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputF)SepF Prot).
Qed.
End QcJY.

Module QU0.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns :=
YZ s bs tx msg fence first owns /\YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>Ycr parts records zones packet bytes /\YzQ s hp parts records zones msg).

Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC Qan.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.
Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QgC Qxe.
Import Qes QbpM QqW Qaz.

 
Import QbnF QhX Qix QMW.

 
Theorem YfmH {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes
msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv(fence0:word 64)(len0:N):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->reached YbG b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
YdB u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>Ycr parts records zones fence0 len0) ->
(forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\
Ybb u h r /\Yj u tx 16=Word(Yv r)) ->
YdB z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>Ycr parts records zones fence0 len0).
Proof.
intros M Base Root Target Look Build At Run Low Inv Index.
pose proof(Yd7 u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns _ Inv)as InvT.
split;[exact(proj1(Yd78 start en b u z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build At Run Low InvT Index))|].
destruct Inv as(Tables & Cat).
pose proof Tables as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & After & Bound & _).
pose(Operand:=fun hp old fresh reg parts records zones Rows Group Sep=>
Yale u tx hp old fresh reg parts records zones Rows Group Sep Index).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build At)))as Code.
assert(Key:keeps_key(Yae false)Y9v cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
refine(Yddf u z bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>(Ycr parts records zones packet bytes /\YzQ u hp parts records zones msg) /\Ycr parts records zones fence0 len0)
(fun hp parts records zones=>(Ycr parts records zones packet bytes /\YzQ z hp parts records zones msg) /\Ycr parts records zones fence0 len0)
Cat Dom Byte(Yao _ _ vector_index_closed(cmd,u)Code Key _ _ Run)_).
intros hp parts records zones old fresh Dir Regions T G Sep((Packet & Heat) & Slab0).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Yaih start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (Operand _ _ _ _ _ _ _ T G Sep))
as(top & more & rs & zs & Grow & Step & End & Keep).
exists top,more,rs,zs;split;[exact(proj1 Grow)|split;[exact Step|split;[exact End|split;[exact Keep|split;[split|exact(proj1(YbNT u z h top dir parts records zones more rs zs fence0 len0 Dir Slab0 Step End))]]]]].
+ exact(proj1(YbNT u z h top dir parts records zones more rs zs packet bytes Dir Packet Step End)).
+ exact(Ya2S u z h top dir parts records zones more rs zs msg Dir Step(proj1 Grow)Dom Byte Heat Keep).
Qed.
End QU0.

Module Qbxg.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Definition registered_scan_tables {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns :=
YZ s bs tx msg fence first owns /\YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>Ycr parts records zones packet bytes /\YzQ s hp parts records zones msg).

Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC Qan.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.
Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QgC Qxe.
Import Qes QbpM QqW Qaz.

 
Import QbnF QhX Qix QMW.

Import QU0 Qazl QF9 QrX Qi4.

 
Theorem YfmI {F}(start en b u z b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes
msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->reached YbG b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
YdB u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>Ycr parts records zones fence0 len0) ->
(forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\
Ybb u h r /\Yj u tx 16=Word(Yv r)) ->
(forall b1 len,sources b1 len ->w2n fence0<=w2n b1 /\w2n b1+len<=w2n fence0+len0) ->
Yb0(sources)b0 u ->
Yb0(sources)b0 z.
Proof.
intros M Base Root Target Look Build At Run Low Inv Index Inside Kb.
destruct Inv as(Tables & Cat).
pose proof Tables as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & After & Bound & _).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H2 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & CatBound & Regions & ((Packet & Heat) & Slab0) & IX).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Yaih start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)
(Yale u tx h old fresh _ parts records zones T Group Sep Index))
as(top & more & rs & zs & Grow & Step & End & Keep).
intros b1 len a S C;destruct(Inside b1 len S)as(Lo & Hi).
rewrite(Keep b1 len a(Ybwp parts records zones fence0 len0 b1 len Slab0 Lo Hi)C);exact(Kb b1 len a S C).
Qed.
End Qbxg.

Module QdA3.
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
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QaLg.
Import QaBV QaMU.
Import QsV QaFC QK0 Qzi QaHu QaLM QMP QaXQ Qa00.
Import QAk.
Import Qbns QaPl.
Import Qa4u.
Import QbA Qxh.
Import QDZ Qa3b.
Import Qa3c.
Import QWn.
Import QaO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QXn QaR QQ QG Qaa Qac Qab QN QT Qm8 QbR Qaz Qzu QdF Qym QiW Qa6 Qaj.
Import QaAA QaPk Qaz4 QaG QaA QY Qas QbC QU QbJ QhO Qiw Qcg QfG QC4 Qaf Qa3 Qei QeP Qak QZ Q78 QaAk Qbf QUI QJ.
Import alignment.
Import QaNx Q9f QaPi QTc QaLJ QaKd Qvd QaW QeY.
Import QaNy QaP3.
Import QsV QaPV.
Import QNs QbT QaG Qar Qaq Qad Qf8.
Import Qawp Qa3d Qa3e.
Import Qa0b QaTQ QaFC.
Import QaPl.
Import Qbut QqW.
Import Qxh.
Import QMP.
Import QK0.
Import Qfn.
Import Qai.
Import Qan.
Import Qcs.
Import Qew.
Import Q6F.
Import Qm8.
Import Qaj.
Import Qaz.
Import QbR.
Import QbC.


Import QyA QaAB QaIp.
Import Qa4 Qzi QCI.
Import QAk QPz QwS QaXQ QaR QhX Qem Qbm.
Import QblQ QbrR QbnF QaAk Qbco QbnG Qbes QbA.
Import Qck Qfy QaA Qbn Qvv.

 

Import QbrS QU0 Qbxg Qix Qd2 QrX Qi4.


Import Qyn QaRd QTr Qcb QPS QavM Qazl Qes Qah.
 
Theorem Yilp(start en b x b0:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
let lo:=N.max(w2n nib+64)(w2n YF)in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
reached Ybk en YbG b ->reached YbG b Ydw x ->
sourceBase<=w2n msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
88<=w2n(YE bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(YE bs)<=w2n bo ->
forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ydw x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->
(forall b1 len,sources b1 len ->w2n fence0<=w2n b1 /\w2n b1+len<=w2n fence0+len0) ->
Yj1 b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->
Yj1 b0 z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X & Inc & Rg & Mk) & Su) & Ret & _) (((Y & _ & Rz & _) & _) & _)Inside(SlabU & Ex & Kb & Kai).
destruct Rg as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\ Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(Y83 x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
set(ext:=fun p k=>owns p k \/ sources p k).
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
destruct(YfmH start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first ext f vs cmd ls rt rv fence0 len0
M Base Root Target Look Build Here Run Low(conj Ex(proj2 SlabU))Key)as(Next & CatZ).
refine(conj(conj(proj1(proj1 Rz))CatZ) (conj Next(conj _ _))).
- exact(YfmI start en b u z b0 bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv fence0 len0 sources
M Base Root Target Look Build Here Run Low SlabU Key Inside Kb).
- destruct SlabU as(Rt & Cat).
pose proof Rt as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & After & Bound & _).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H2 & Dir & B & T & Group & StrongU & Sep & Name & Width & Start & Ready & Away & Scratch & Safe & Floor & CatBound & Regions & ((Packet & Heat) & Slab0) & IX).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Yaih start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)
(Yale u tx h old fresh _ parts records zones T Group Sep Key))
as(top & more & rs & zs & Grow & Step & End & Keep).
assert(Closed:keeps_key(Yae false)Y9v cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Here)))as Code.
intros hz q Hz ReadyQ Nq.
pose proof(eq_trans(Yao _ _ vector_index_closed(cmd,u)Code Closed _ _ Run)Name)as Nz.
rewrite Nz in Nq;injection Nq as AddrEq.
assert(E:q=index).
{ refine(YE0 u z h hz index q(YaO u h index Ready)
(YaO z hz q ReadyQ)ltac:(congruence)_).
intros a W;exact(Keep(Yv index)88 a(Safe _ _(or_introl(conj eq_refl eq_refl)))W). }
subst q;exact(Kai h index H Ready Name).
Qed.
End QdA3.

Module QcJZ.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.

Import Q18 QbpM QqW Qaz.

 
Import QbYK Qix.

 
Import QaRd QYY.
Theorem YgRe {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len(fence0:word 64)(len0:N):
mapped s ->YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>Ycr parts records zones fence0 len0) ->
(p=buf /\len=64 \/p=YE bs /\len=52 /\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->YeL s bs arr ->
YKt s t /\
YdB t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>Ycr parts records zones fence0 len0) /\YeL t bs arr.
Proof.
intros M(Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & SlabE) & IX)Choice Before After Own G Dom Byte Write R0.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tr & Fence & Msg & Top & _).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Stop:Yo t hp)by(unfold Yo;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_[-> _]]];lia).
assert(WordFrame:forall b n a,YS b n p len ->YA b n a ->memory t a=memory s a).
{ intros b k a Far[L U];apply Write;destruct Far;[left|right];lia. }
destruct(YyX s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,YV r b n ->YA b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold YS;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(Yg8 s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->YA b n a ->memory t a=memory s a).
{ intros b k a[[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:YZ t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al(conj(N.le_refl _)Max)ltac:(now rewrite G)ltac:(now rewrite G)Dom Byte).
intros a[C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _(or_introl(conj eq_refl eq_refl))C)|apply(FKeep _ _ _(or_intror(or_introl(conj eq_refl eq_refl)))C)|apply(FKeep _ _ _(or_intror(or_intror(conj eq_refl eq_refl)))C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs & TxR & Pivot & Buf & Key).
assert(Protected:Ycr parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> & _)];assumption).
assert(Dt:YcF t hp dir parts records zones).
{ destruct Protected as(Cover & Rows & Zones);pose proof Dir as(_ & _ & _ & _ & _ & C).
eapply(YoN s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _) (or_introl eq_refl)ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(YA7 s hp dir parts records zones p len C Cover Rows Zones b k Piece)W). }
assert(Move:forall r,Yay s hp r ->(forall b k a,YV r b k ->YA b k a ->memory t a=memory s a) ->Yay t hp r).
{ intros r(Base & W & Wide & Live)Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Yfr s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte Kept). }
assert(Ix:Yay t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> & E)].
- destruct(Scratch buf 64 b k(conj eq_refl eq_refl)S);[right|left];lia.
- right;pose proof(Yc1 s hp index b k Ready S);lia. }
assert(HeatT:YzQ t hp parts records zones msg).
{ split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as R.
split;[|exact(YaiY s hp parts records zones msg Heat ws0 Warm(fun q J=>proj1(proj1 Gr q(in_or_app _ _ _(or_intror J))))r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ylh s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _(or_intror I))b k a)). }
assert(BlT:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->Yay t hp r).
{ intros r I;apply(Move r(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
exact(RowWords r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))). }
pose proof(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[exact(YdUm s t hp hp index H Ready Name Stop Ix ltac:(now rewrite G))|].
split;[|exact RowsT].
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply Yki;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _(or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _(or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YA;assert(i+8<=72)by(cbn in Off;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
- exact(conj(conj Packet HeatT)SlabE).
Qed.
End QcJZ.

Module QcJ0.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QWm Qes Q6V QqU.
Import Qalu QhX.

Import QTq QbpM QqW Qaz.

 
Import Qcku Qix.

 
Import QaRd QYY.
Theorem YkEP {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop)(fence0:word 64)(len0:N):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->YdB s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>Ycr parts records zones fence0 len0) ->
List.In spec tx_rows ->YaLk s spec dst ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Yct key(record_key_size spec)x ->exists b len,owns b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YeL s bs arr ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YKt s t /\
(exists hp row,Yo t hp /\Yv row=dst /\Yay t hp row) /\
YdB t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>Ycr parts records zones fence0 len0) /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\YeL t bs arr.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value R0 Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YxM s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ exact(proj2(YYu s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yd7 s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init))). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YcJB s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:YcS s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybg s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:Yay s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv front)(map Yv post)(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,Yct key(Yas item)x ->exists b len,Ymx extended peers b len /\YA b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yas item<=dimword 64)by congruence.
destruct(Ya6s s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(Yz2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=Yvu parts hp top)in *.
set(new:=Ydt item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(Yz2 t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:Yay t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
assert(BlT:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->Yay t top r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L & Wd & Wide & Live).
split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;refine(Keep b len a(or_intror(ex_intro _ r(conj _ Seg)))C).
unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact I. }
pose proof(rows_transfer_same_old s t hp top bs arr old Block BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[exact(YdUm s t hp top index H IndexReady IndexName P Ix ltac:(rewrite(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto));exact IndexName))|].
split.
{ exists top,new;split;[exact P|split;[change(Yv item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact(conj Protected RowsT)].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(YSN t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes[Prefix|[TxPart|(r & I & R)]]Part.
** exact(IndexApart b len p bytes(or_introl Prefix)Part).
** exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YS in *;tauto.
++ split;[exact IndexBuf|split;[exact(YXd s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,Ycr parts records zones b len ->Ycr more records zones b len).
{ intros b len((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:Ycr parts records zones packet(w2n stop-w2n packet) ->
Ycr more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet & Heat) & SlabE);split;[split;[now apply MovePacket|]|].
2:{ destruct SlabE as((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
apply(Ya2T s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in *;lia].
Qed.
End QcJ0.

Module Qc3P.
Import Base.
Import words.
Import panSem.
Import QaG QaI Qad Qe0 Qk2 Qar Qaq Qi4 QY Qim Qu7 Qac QN QT QJ.
Open Scope N_scope.

Import QrX Qi4 Qaq.

 
Lemma Yk37 {F}(s t b0:state 64 F)(sources:word 64->N->Prop)(p:word 64)(len:N):
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
(forall b n,sources b n ->w2n p+len<=w2n b) ->
Yb0(sources)b0 s ->Yb0(sources)b0 t.
Proof.
intros W Above Kb b n a S(Lo & Hi);pose proof(Above b n S)as Ab.
rewrite(W a ltac:(right;lia));exact(Kb b n a S(conj Lo Hi)).
Qed.
End Qc3P.

Module QbYM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.

Import Qaz4 QTq Qcku QbYK QPD QqW Qaz.

 
Import QblQ QcJZ Qb3Q QcJ0 Qix Qd2.


Import Qyn QaRd Qc3P QrX Qi4 QaR.

Lemma Yc7x {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):
YZ s bs tx msg fence first(fun b n=>owns b n \/ X b n) ->
YZ s bs tx msg fence first owns.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & (Gr & Pairs) & ND & Bounds).
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k O;exact(Bounds b k(or_introl O))]].
intros r I;destruct(Gr r I)as(R & Ap);split;[exact R|intros b k c l O P;exact(Ap b k c l(or_introl O)P)].
Qed.

Lemma YdVz {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p len fence0 len0(sources:word 64->N->Prop)(b0:state 64 F):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Carry:=fun u=>Yj1 b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
mapped s ->Carry s ->
(p=buf /\len=64 \/p=YE bs /\len=52 /\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->YeL s bs arr ->
(forall b k,sources b k ->w2n p+len<=w2n b) ->
Carry t /\YeL t bs arr.
Proof.
intros owns Carry M(Sl & Ex & Kb & Kai)Choice Before After Own G Dom Byte Write Rows Above.
set(ext:=fun b k=>owns b k \/sources b k).
destruct(YgRe s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first ext p len fence0 len0
M(conj Ex(proj2 Sl))Choice Before After(or_introl Own)G Dom Byte Write Rows)as(O & (Et & Cat) & Rt).
refine(conj(conj(conj(Yc7x t bs tx msg fence first owns _ Et)Cat) (conj Et(conj _(Yb13 _ _ _ _ O Kai))))Rt).
refine(Yk37 s t b0 sources p len Write Above Kb).
Qed.

Theorem YlAF {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 F):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Carry:=fun u=>Yj1 b0 u bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence first fence0 len0 sources in
mapped s ->Carry s ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Yct key(record_key_size spec)x ->exists b len,regular b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->YeL s bs arr ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Carry t /\YeL t bs arr.
Proof.
intros regular owns Carry M(Sl & Ex & Kb & Kai)Tin Supported Slot Fit Q D K V R0 Run.
set(ext:=fun b k=>owns b k \/sources b k).
assert(Q2:forall x,Yct key(record_key_size spec)x ->exists b len,ext b len /\YA b len x).
{ intros a W;destruct(Q a W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl(or_introl R)))C). }
destruct(YkEP s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret ext fence0 len0
(fun _ _ H=>or_introl H)M(conj Ex(proj2 Sl))Tin(or_introl Supported)Slot Fit Q2 D K V R0 Run)as(O & _ & (Et & Cat) & Words & Rt).
refine(conj(conj(conj(Yc7x t bs tx msg fence first owns _ Et)Cat) (conj Et(conj _(Yb13 _ _ _ _ O Kai))))Rt).
intros b l a S W;rewrite(Words b l a(or_intror S)W);exact(Kb b l a S W).
Qed.
End QbYM.

Module QdA4.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qa1S QKs Qvd.
Import Qa8x QaQ4 QaWK Q3n Qew QhO.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import Qfn Q9f QaVc Qba2.
Import Qvv QbeJ.
Import QaO QaT QaE1 QblP Qb5 Qbn Qas QZ.
Import QWn QbgC QyA Qix.
Import QaBV QbaT QDZ.
Import QaFC QK0 Qzi QaHu QaLM QMP Qxh QbA QbjH QbgD QbnE.
Import QaNx QaQ4 QbYK QcJX.


Import ProtectedGlobal Qyn QbYM QrX QqW Qaz QbnG.

Theorem Yi8w input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix fence0 len0 sources(b0:state 64 HostMemory.HostMemory):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y u dir packet) /\ YLt u dir buf /\YrR u bs /\Y8(memory u)tx 40=Y8(memory en)tx 40 /\Yq0 en u in
let Carry:=fun u=>Yj1 b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->reached Ydw x index_body en ->
FLOOKUP(globals en)Ybz=Some(ValWord buf) ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YAy en bs X ->Reg en X ->
aligned 3 buf ->YbA en msg ->
YeL en bs arr ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry en ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t -> Carry t.
Proof.
intros owns Reg Carry D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable R0 K88 KBo BoArr ArrBuf Above Cen Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx;pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X /\(Yje en bs tx msg owns X ->Yje a bs tx msg owns X) /\YAy a bs X /\YbA a msg).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T & Span & S & W & OrU);split;[exact(YHG u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(YaCz u v dir buf E Span)(conj(YKc u v bs E S)(conj(eq_trans(f_equal(fun z=>Y8(memory z)tx 40)E)W)(YDH en u v OrU(YB5 u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(T & Cx & Mk & A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YQF a b bs tx msg owns X E(Cx Ce))(conj(Yazw a b bs X E Mk)(Ynm a b msg E A)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Move:forall a b,Yl b=Yl a ->Carry a ->Carry b).
{ intros a b E;exact(Yalt a b b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources E). }
set(Full:=fun u=>Pre u /\YeL u bs arr /\Carry u).
assert(Transfer:forall a b,Yl b=Yl a ->Full a ->Full b).
{ intros a b E(T & R & C);exact(conj(Fr a b E T)(conj(Ypa a b bs _ E R)(Move a b E C))). }
apply(Move(Yl t)t(eq_sym(Id t))).
refine(YbDk false en buf Full Carry _ Me _ _ t ret KB
(Transfer en _(Id en)(conj(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))) (conj R0 Cen)))Run).
- intros a(_ & _ & Ca);exact Ca.
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(YKu a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc & Words).
split;[exact Loc|apply(Transfer b _(Id b))].
destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa) & RowsA & CarryA).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
assert(Own:owns buf 64).
{ left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals b=globals a).
{ apply fmap_ext;intro g;refine(ProtectedGlobal.globals_check_sound g _(Yvk g 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(YdVz a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first buf 64 fence0 len0 sources b0 Ma CarryA
(or_introl(conj eq_refl eq_refl))Low Hi Own G Dom Byte Words RowsA Above)as(CarryB & RowsB).
split;[|exact(conj RowsB CarryB)].
destruct(Yd7n a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib & Origin & SpanB & WB).
pose proof(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YbBF a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:YrR b bs).
{ apply(Yao3 a b bs Origin);[|exact(Yach b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 Rq S0 W CW;exact(Adv W CW h r P0 Rq S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YDH en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yanr a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YbBE a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(YaL0 start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(Yn _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaD=Some(ValWord nib))by(rewrite(YkW input ctxt s0 k out a _ D Root OA),<-(YkW input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached index_body en(Yq2 false)a)in Reach;pose proof(YaN _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Move b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa) & RowsA & CarryA).
exact(YjH4 input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix fence0 len0 sources b0 D Root OA Na L F I U P
(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Arg Slot Row Key Low Hi Align Sa RowsA K88 KBo BoArr ArrBuf Xp Wide
(fun h r H R S=>Ca h r H R(or_introl S))Ra SpanA SepA Above CarryA Ev ltac:(lia)).
Qed.
End QdA4.

Module QbrT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.

Import Qaz4 QTq Qcku QbYK QPD QqW Qaz.

 
Import QblQ QcJZ Qb3Q QcJ0 Qix Qd2.


Import Qyn QbYM QrX.
Theorem YdnG {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 F):
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag base packet stop in let key:=YE bs in
let Carry:=fun u=>Yj1 b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
(forall b k,sources b k ->w2n key+52<=w2n b) ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yah bs tx ->w2n key+52<=w2n arr+128 ->
Carry s ->YeL s bs arr ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
Carry t /\YeL t bs arr.
Proof.
intros base owns key Carry Above M Sk(Before & After)Early Inv R0 Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,mapped u ->Carry u ->
YeL u bs arr ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u -> Carry v).
{ intros u v Mu T Ru Mem G D B;refine(proj1(YdVz u v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key 52 fence0 len0 sources b0 Mu T
(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B _ Ru Above));intros a _;now rewrite Mem. }
destruct(Yaaq s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Same & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- split;[exact(Frame s t M Inv R0(f_equal fst Same)(f_equal snd Same)Dom Byte)|].
exact(Yb9Y s t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Same))R0).
- destruct(YdVz s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key 52 fence0 len0 sources b0 M Inv
(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write R0 Above)as(Iu & Ru).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(YkP u mid 40 "k" tx(Yv q)key(proj1 Mu)Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(Yalt u en b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yv q)).
{ change(Yj(Yl en)tx 40=Word(Yv q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,Yct key(record_key_size spec)a ->exists b len,Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len /\YA b len a).
{ intros a(j & J & ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold YA;rewrite(Ynn key 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
destruct(YlAF en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec(Yv q)key(n2w 1)r fence0 len0 sources b0 Me Ie Member ltac:(cbn;tauto)Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia)Query Tab Key Val(Ypa u en bs _ Entry Ru)Ev)as(Done & Rfin).
pose proof(Yalt fin mid b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain & _ & _ & _ & _ & _ & Code & _);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End(Ypa fin mid bs _ Exit Rfin)(f_equal fst Final)(f_equal snd Final)Dom Byte)|].
exact(Yb9Y mid t bs _ Dom Byte(fun a=>f_equal(fun mm=>mm a)(f_equal fst Final))(Ypa fin mid bs _ Exit Rfin)).
Qed.
End QbrT.

Module QbjY.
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
Import Qbb Qd2 QqU QY Qjc QU QZ QhX Qg6 QQ Qa9 Qdp QJ QbW Qes QaG QaR QN Qaq Qar QG QaO Qcg QbJ Qad Qbm QeE Qazl QNs QU0.
Open Scope N_scope.
Import list.
Import QDZ Qi4 QdL.
Lemma YcMJ {F}(s t:state 64 F)bs hp top os rest owns(cover:word 64->N->Prop):
Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n bs+80<=w2n hp ->
memaddrs t=memaddrs s ->be t=be s ->
List.Forall2(YaP s bs)(block_rows++[YaC])os ->
YcS s hp owns(os++rest) ->
cover bs 80 ->(forall r,List.In r os ->forall b len,YV r b len ->cover b len) ->
(forall b len x,cover b len ->YA b len x ->memory t x=memory s x) ->
YcB s bs ->YcB t bs.
Proof.
intros H Top Grow Limit Dom Byte Block Group Base Rows Keep R.
destruct R as(h & item & P0 & (D & Cell) & R & W).
unfold Yo in H,P0;rewrite H in P0;injection P0 as <-.
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Block In)as(pre & q & post & ListEq & Sq & _).
assert(Member:List.In q os)by(rewrite ListEq;apply in_elt).
assert(I:List.In q(os++rest))by(apply in_or_app;auto).
destruct(proj1 Group q I)as(Ready & Apart).
assert(E:item=q).
{ apply(Ya6 s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaC record_offset]in Q;congruence. }
subst item.
exists top,q;split;[exact Top|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- unfold Yj in *;rewrite(Keep bs 80 _ Base);[exact Cell|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YpT t hp top q Grow);apply(Yed s t hp q R Dom Byte).
intros b len x Seg;exact(Keep b len x(Rows q Member b len Seg)).
Qed.

Theorem Ydgo {F}(start en b u z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes
msg fence first owns f(vs:list(panSem.v 64))cmd ls rt rv:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->reached YbG b cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\
Ybb u h r /\Yj u tx 16=Word(Yv r)) ->
YcB u bs ->YcB z bs.
Proof.
intros M Base Root Target Look Build At Run Low Inv Index.
destruct Inv as(Tables & Cat).
pose proof Tables as(h & os & fs & ws & H & Al & Max & Bl & Tx & Fence & After & Bound & _).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H2 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & CatBound & Regions & (Packet & Heat) & IX).
pose proof(proj1 Dir)as Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Yaih start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build At Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)
(Yale u tx h old fresh _ parts records zones T Group Sep Index))
as(top & more & rs & zs & Grow & Step & End & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(YcMJ u z bs h top old fresh _(Ycr parts records zones)
H(proj1 End) (proj1 Grow)ltac:(lia)Dom Byte B Group(proj1 Regions)_ Keep).
intros r I;apply Sep;apply in_or_app;auto.
Qed.
End QbjY.

Module QbrU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qf8 Qas Q78 QY QT QbC Qg6 QQ Qa6 Qab Qag Q18 Qes QaR Qaq Qaz QaO Qad QTw QeE QbjY.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import lemmas.
Import alignment.

 

Lemma Yg0f {F}(s t:state 64 F)bs:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
YcB s bs ->YcB t bs.
Proof.
intros Same Dom Byte(hp & r & H & (D & Cell) & R & W).
assert(M:memory t=memory s)by exact(f_equal fst Same).
assert(G:globals t=globals s)by exact(f_equal snd Same).
exists hp,r;split;[unfold Yo;now rewrite G|].
split;[split;[now rewrite Dom|unfold Yj;now rewrite M]|].
split;[apply(Yed s t hp r R Dom Byte);intros;now rewrite M|exact W].
Qed.

Theorem YdnH {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag base packet stop in let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yah bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YcB s bs ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YcB t bs.
Proof.
intros base owns key M Sk(Before & After)Early Inv R0 Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
destruct(Yaaq s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Same & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- exact(Yg0f s t bs Same Dom Byte R0).
- pose proof(YaQY s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv
(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
apply(Yg0f mid t bs Final Dom Byte).
refine(Y4G u mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(Build_record_table 40 52 56 8) "k" key
(Ypw u _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Iu))_ ltac:(cbn;tauto) (path_mapped _ _ _ _ M At)K Mark).
destruct(proj1 Inv)as(h & os & fs & ws & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
refine(YcMJ s u bs h h os(fs++ws)owns(fun c len=>w2n c+len<=w2n key \/w2n key+64<=w2n c)
H _(N.le_refl _)ltac:(lia)D B Block _(or_introl Before)_ _ R0).
+ unfold Yo;now rewrite G.
+ now rewrite app_assoc.
+ intros r Ir c len Seg;apply or_comm;exact(proj2(proj1 Gr r ltac:(apply in_or_app;left;apply in_or_app;auto))key 64 c len Own Seg).
+ intros c len y Sep C;unfold YA in C;apply Write;lia.
Qed.
End QbrU.

Module QdA5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qbb QON Qas QY QT QU QlY QbC QZ Qg6 QAH QbGj QQ Qac QbW QUI Qes QaG QaR Qaq Qar Qfv QaO Qad Qbm QaT.
Open Scope N_scope.
Import alignment.

Local Abbreviation setter := (Yh guestFn_htab_set).

Lemma YhLN {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->mapped s ->YZ s bs tx msg fence first owns ->
Yj s bs 72=Word dst ->Yaqg s tx YaC owns key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YcB s bs ->YcB t bs.
Proof.
intros BsO M(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
D Operand ArgD Key Val Run(h & q & H & (DomQ & Slot) & Rq & Width).
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(Ybg s bs _ _ YaC Block Bin)as(pre & target & post & Old & ((_ & Dptr) & Dw & _)).
change(Yj s bs 72=Word(Yv target))in Dptr;rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Ya6 s hp hp q target(proj1 Rq)Rt);congruence);subst q.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybb s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(YbC1 s hp tx YaC owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit & Q).
destruct(Yb2I s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
exists top,(Ydt target arrays);split;[exact P|split;[split|exact(conj Ready Width)]].
- now rewrite Dom.
- unfold Yj in *;rewrite(W bs 80 _ BsO);[exact Slot|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Theorem YkCG {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->
YcB s bs ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YcB t bs.
Proof.
intros owns M Inv Addr Aw Indexed Index Run.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(Yoj s t bs(Yv q)ret(proj1 M)Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(Yq8 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaC)=Word(Yv q))by(change(Yj(Yl en)bs 72=Word(Yv q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:YhJ en aw addr)by(change(YhJ(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
apply(YmT fin t bs Exit).
refine(YhLN en fin bs tx msg fence first _ addr(n2w 1)rv owns _ Me(proj1 Ie)D _ T K V Body(YmT s en bs Entry Index)).
- left;left;left;left;auto.
- right;exists spec,aw;auto.
Qed.
End QdA5.

Module QdA6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qcp QbR QdA5 Qas QY QT QU Qau QbC Qan Qaj Qg6 QAH QQ Qcs QQA Qab Qai Qbn Qip Qaf QJ QaW Qac QaLL QUI Qes Qcm Qaa Qbf QN Qaq Qar QG QbjY QfN QfW.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.

Theorem YhvI input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YcB en bs ->YcB last bs.
Proof.
intros owns D start At Nib lo L U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & Bg & Tg & Br & Tr & Warm & Gr & ND & Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybp;right;right;right;right;right;auto. }
assert(SegLo:forall m,List.In m((os++fs)++ws) ->forall c kl,YV m c kl ->w2n bs+80<=w2n c /\w2n c+kl<=w2n hp).
{ intros m Im c kl Seg.
destruct(proj1 Gr m Im)as((V & Wd & Wide & Live) & Apart).
destruct(Ycu en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb & Min & End).
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold YS in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
lia. }
destruct(Yhk after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
refine(YcMJ en last bs hp next os(fs++ws)owns
(fun p len=>lo<=w2n p /\w2n p+len<=w2n hp)Hp H(proj1 Span)ltac:(lia)Dom Byte Br _ _ _ _).
- now rewrite app_assoc.
- split;lia.
- intros r I0 b len Seg.
destruct(SegLo r ltac:(apply in_or_app;left;apply in_or_app;left;exact I0)b len Seg);split;lia.
- intros b len x[Lb Hb] [Lx Hx];apply Old;lia.
Qed.
Theorem YjdA input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YcB s bs ->YcB t bs.
Proof.
intros owns D start Root At Nib lo L U P Init Arg Slot Row Run Cut R0.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YoL block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- exact(YmT s t bs Eq R0).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yq8 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YhJ en aw addr)by(change(YhJ(Yl en)aw addr);rewrite Entry;exact Row).
pose proof(YkCG en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE(YmT s en bs Entry R0)Exec)as RowsF.
destruct(Yc43 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf & _).
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out before _ D Root To),<-(YkW input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(Yq8 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
apply(YmT last t bs Exit).
exact(YhvI input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L U P Tb RunW ltac:(lia)(YmT fin before bs Next RowsF)).
Qed.
End QdA6.

Module QdA7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbR Qbb Qvd Qeb QdA6 Qas QjS QY QT QU Qau QbC Qan QZ Qb5 Qaj Qg6 QAH Qa1S QQ QKs Qcs Qa9 Qai Qbn Qaf QJ Qac QUI Qes Qaa Qbf QN Qaq Qar QG Qad Qaun QbjY.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Local Abbreviation allocation:=(Yhh false).

Theorem YkCI {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
Tables s ->YcB s bs ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->YcB t bs.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Index Run.
destruct Init as(Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as <-.
set(pinned:=YLc bs tx(old++fresh)).
assert(Range:forall b k,YtV pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k[[(-> & ->)|[(-> & ->)|(r & I & S)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L & W & Wide & Live);exact(Ycu s hp _ _ _ _ Live L Wide b k S).
- unfold sourceBase in Low;lia. }
assert(Away:Yat(YtV pinned buf)index).
{ intros b k q m[P|P]Seg;[exact(Apart b k q m P Seg)|exact(Scratch b k q m P Seg)]. }
destruct(Yac8 initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top & arrays & Ptr & A & Span & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(OwnBuf:Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,YV r b k ->YA b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a(or_intror(or_intror(ex_intro _ r(conj I Seg))))Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold YA in Cell;[right|left];lia. }
assert(Fb:forall a,YA bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a(or_introl(conj eq_refl eq_refl)));unfold YA in *;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
refine(YcMJ s t bs hp top old fresh _(fun b len=>forall a,YA b len a ->memory t a=memory s a)
H Ptr(proj1 Span)ltac:(lia)Dom Byte Bl G Fb _(fun b len x K=>K x)Index).
intros r I b k Seg x;exact(RowWords r(in_or_app _ _ _(or_introl I))b k x Seg).
Qed.
Theorem YjbE input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yq2 false)s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
YcB s bs ->evaluate(Yq2 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcB t bs.
Proof.
intros owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align R0 Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yq8 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Yamc false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:YhJ g aw addr)by(change(YhJ(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaD=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaD=Some(ValWord nib));now rewrite En).
pose proof(YcpB input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YF)with 2701132496 in L;unfold sourceBase;lia).
pose proof(YjdA input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia)(YmT s g bs En R0))as Rm.
apply(YmT z t bs Exit).
exact(YkCI start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yad _ _ _ D)
(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Frame m a After Ready)(YmT m a bs After Rm)Alloc).
Qed.
End QdA7.

Module QbrV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaWK Qa8x QaA QbR Q3n Qew QdA7 Qas QhO QY QT QU QbC Qan QZ Qaj Qg6 QaQ4 Qfn QaVc Q9f Qba2 QQ QKs Qcs QQA Qab Qai Qbn ProtectedGlobal QJ QaW Qac QUI Qes Qaa QaG Qaq QG Qad QbjY.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).

Theorem YdAK input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->reached Ydw x index_body en ->
FLOOKUP(globals en)Ybz=Some(ValWord buf) ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Tables en ->
aligned 3 buf ->YbA en msg ->
YcB en bs ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcB t bs.
Proof.
intros owns Tables D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable R0 Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx.
pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yq8 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(Inv:=fun u=>Tables u /\YbA u msg /\YcB u bs).
assert(Transfer:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(Tu & Su & Ru);exact(conj(Frame u v E Tu)(conj(Ynm u v msg E Su)(YmT u v bs E Ru))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
refine(proj2(proj2(Transfer(Yl t)t(eq_sym(Id t))_))).
refine(YceB en buf Inv Me _ _ t ret KB(Transfer en _(Id en)(conj Init(conj Stable R0)))Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YKu a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(Ta' & Sa & Ra).
destruct(YaBJ a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ev)as(Tb & Fd & Words).
split;[exact Tb|split;[exact(Yanr a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev)|]].
destruct(proj1 Ta')as(h & os & fs & ws & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
assert(Own:owns buf 64).
{ left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals b=globals a).
{ apply fmap_ext;intro k';refine(ProtectedGlobal.globals_check_sound k' _(Yvk k' 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
refine(YcMJ a b bs h h os(fs++ws)owns(fun c len=>w2n c+len<=w2n buf \/w2n buf+64<=w2n c)
H _(N.le_refl _)ltac:(lia)Dom Byte Block _(or_introl Low)_ _ Ra).
+ unfold Yo;now rewrite G.
+ now rewrite app_assoc.
+ intros r Ir c len Seg;apply or_comm;exact(proj2(proj1 Gr r ltac:(apply in_or_app;left;apply in_or_app;auto))buf 64 c len Own Seg).
+ intros c len y Sep C;unfold YA in C;apply Words;lia.
- intros a b v Reach Key Ta Ev.
destruct(YaL0 start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1 Init)KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(Yn _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out a _ D Root OA),
<-(YkW input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en(Yq2 false)a)in Reach.
pose proof(YaN _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(Ta' & Sa & Ra).
destruct(YeAW input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ev ltac:(lia))as(Tb & Sb).
exact(conj Tb(conj Sb(YjbE input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ra Ev ltac:(lia)))).
Qed.
End QbrV.

Module Qcvu.
Import QdA2 QlT.
Import QsV.
Import QWn.
Import Qawp Q4N Q8q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaAA QaPk Qaz4 QaG QaA QY Qas QbC QU QbJ QhO Qiw Qcg QfG QC4 Qaf Qa3 Qei QeP Qak QZ Q78 QaAk Qbf QUI QJ.
Import alignment.
Import QaNx Qvv Qfn Q9f QaPi QTc QaLJ QaKd Qvd Qew Qcs Qan Qai QaW QeY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QaNy QaP3.
Import panLang.
Import QaYY QT3 QcE Qf2 Qah QQA Qvv QUI Qbx QaO Qn4 QdV Qbm QbI QaT Qa9 QaP.
Local Abbreviation scan_loop:=(While outer_guard Ydw).
Import QAO QKU.
Import QyA QNs QbT QaG Qar Qaq Qad Qf8.

Import Qa1d Qa1Y Qbco QwS QAk QsV Q9f QaR Qix.

 

Import QbrS QGa QcJY QqW Qaz.

Import Qvu QaLm Qyn QdA3 QdA4 QbrT QrX Qxh Qm8.
 
Import QaBI.
Import Qg6 QbrU QbrV QbjY QayO QXn.
 
Theorem YiZX input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (slab:word 64)(len0:N)(sources:word 64->N->Prop):
let WarmAt:=fun u:state 64 HostMemory.HostMemory=>slab=fence ->w2n msg+176<=w2n fence+len0 ->Ybx u msg in
let Carry:=fun u=>Yj1 b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/YgB pl bo a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->
YjJ b bs tx buf arr ->YeL b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
(forall p k,sources p k ->w2n slab<=w2n p /\ w2n p+k<=w2n slab+len0) ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->WarmAt b ->Carry b ->
evaluate(YbG,b)=(None,final) ->
exists mid,reached YbG b YbX mid /\(Inv mid /\(YcB b bs ->YcB mid bs) /\WarmAt mid /\Carry mid /\Ykj b mid tx /\(Ywa b bs ->Ywa mid bs) /\YnL b bs bo arr tx buf lo mid /\(forall a,YA tx 72 a ->memory mid a=memory b a)) /\
(Yo5 mid ->Yl final=Yl mid) /\exists last ret,evaluate(YbX,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last /\clock final=clock last.
Proof.
intros WarmAt Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above Warm Seed Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(BsLow:88<=w2n bs)by(unfold lo in L;change(w2n YF)with 2701132496 in L;lia).
destruct Ord as(OrdA & OrdB);pose proof(conj OrdA OrdB:Yah bs tx)as Ord.
assert(K88:88<=w2n(YE bs))by lia.
assert(LoBo:lo<=w2n bo)by lia.
assert(BoArr128:w2n bo<=w2n arr+128)by lia.
assert(KBo24:w2n(YE bs)+24<=w2n bo)by lia.
assert(KeyBo:w2n(YE bs)<=w2n bo)by lia.
assert(Move:forall u v,Yl v=Yl u ->Carry u ->Carry v).
{ intros u v E;exact(Yalt u v b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources E). }
assert(KeyAbove:forall p k,sources p k ->w2n(YE bs)+52<=w2n p).
{ intros p l S;specialize(Above p l S);lia. }
refine(YhQ4 input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed(fun u=>(YcB b bs ->YcB u bs) /\WarmAt u /\Carry u /\Ykj b u tx /\(Ywa b bs ->Ywa u bs) /\YnL b bs bo arr tx buf lo u /\(forall a,YA tx 72 a ->memory u a=memory b a))
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut _ _ _ _(conj(fun I=>I)(conj Warm(conj Seed(conj(YSI b tx)(conj(fun H=>H)(conj(conj Cb(conj Rb(conj(fun _ _ _ _=>eq_refl)(fun _ _=>eq_refl))))(fun _ _=>eq_refl)))))))Run).
- intros u v E(Link & Mu0 & Src & Snap & Emp & (C1 & C2 & C3 & C4) & C5);split;[intro R;exact(YmT u v bs E(Link R))|];split;[intros Eq Fit;change(Ybx(Yl v)msg);rewrite E;exact(Mu0 Eq Fit)|];split;[exact(Move u v E Src)|];split;[exact(YCo b u v tx E Snap)|];split;[intros EB;exact(YaTw u v bs E(Emp EB))|];split;[split;[exact(YKV u v bs tx buf arr E C1)|split;[exact(Ypa u v bs _ E C2)|split]]|].
+ intros y G Ly Ky;rewrite<-(C3 y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+ intros off FitOff;rewrite<-(C4 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
+ intros a Ca;rewrite<-(C5 a Ca);exact(f_equal(fun z=>memory z a)E).
- intros x Xr Cap Tx Kx Nx u z f vs cmd ls rt rv Tg Lk At Ex Iu Iz(Link & Mu0 & Src & Snap & Emp & (Cu & C2 & C3 & C4) & C5).
pose proof Iu as IuK;pose proof Iz as IzK.
destruct Iu as(((X & _ & Ru & _) & _) & Ret & _);destruct Iz as(((Y & _ & Rz & _) & _) & _).
destruct Tx as(X0 & _ & R0 & _).
pose proof(Ypw x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(Yd7 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
split.
{ intro Rb0.
refine(Ydgo start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base
(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build(Yn _ _ _ _ _ _ Xr At)Ex Msg
(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))_(Link Rb0)).
intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr)))Tg At K Cap Rx)as(h & r & Ptr & Row & Field & W & Read).
destruct(Y83 x u bs tx msg fence first owns(proj1(proj1 Ru))Ret h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto.
}
split;[intros Eq Fit;specialize(Mu0 Eq Fit);subst slab;exact(Yk2Q start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi stop len0 sources b Fit Src Mu0)|].
pose proof(YlIh start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(Yn _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi Cu)as((Outer & Em) & P1 & T1).
destruct(Yilq start en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed M Base(Yn _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK C2)as(Rz2 & Wz & Bz).
split;[exact(Yilp start en b x b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed slab len0 sources M Base(Yn _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK Inside Src)|].
split;[exact(YHo b u z _ _ tx Snap Ex Outer)|].
split;[intros EB;exact(Em(Emp EB))|].
split;[split;[exact P1|split;[exact Rz2|split;[intros y G Ly Ky;rewrite(Wz y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bz off FitOff);exact(C4 off FitOff)]]]|intros a Ca;rewrite(T1 a Ca);exact(C5 a Ca)].
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ct Ip If(Link & Mu0 & Src & Snap & Emp & (Cp & C2 & C3 & C4) & C5).
pose proof Ip as IpK;pose proof If as IfK;pose proof Tx as TxK.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr))as ToScan.
pose proof(Yn _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(Ya1H start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybz=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))Ybz=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaD=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaD=Some(ValWord nib));now rewrite Fr).
destruct Ip as(((X & _ & T & Mk) & Sc) & _).
pose proof(Yav5(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
destruct(YyA(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as(_ & Xb & Xp & IndexCov & _).
destruct If as(((Y & _ & Tf & _) & _) & _).
pose proof(Yav5(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
destruct Tx as(X0 & _ & R0 & _).
pose proof(Ypw x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(Yd7 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
pose proof(YKV(Yl caller)u bs tx buf arr eq_refl Cp)as Cu.
split.
{ intro Rb0.
apply(YmT fin _ bs(Id fin)).
exact(YdAK input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx
(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))Align
(Ynm(Yl caller)u msg eq_refl Sc) (YmT(Yl caller)u bs eq_refl(Link Rb0))Ev Ct).
}
destruct TxK as(X1 & _ & R1 & _).
destruct(Yh11 input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed D Root ToScan Kx Nx L F I Before Hi U P Cap
(Yd7 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R1))Align K88 KBo24 BoArr128 ArrBuf BoArr88 LoBo caller ls fin rv At Ev Ct IpK IfK C2)as(Rf2 & Wf & Bf).
split;[intros Eq Fit;specialize(Mu0 Eq Fit);change(Ybx fin msg);exact(Yk1u input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in *;lia)IndexCov Ru Align
(Ynm(Yl caller)u msg eq_refl Sc)Ev Ct Rf Mu0)|].
split.
{ apply(Move fin _(Id fin)).
destruct Ru as(RegU & SpanU & SepU & _).
exact(Yi8w input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)slab len0 sources b D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in *;lia)IndexCov
(conj RegU(conj SpanU(conj SepU(conj eq_refl(YB5 u u eq_refl)))))Align
(Ynm(Yl caller)u msg eq_refl Sc)(Ypa(Yl caller)u bs _ eq_refl C2)
K88 KBo24 BoArr128 ArrBuf Above(Move(Yl caller)u eq_refl Src)Ev Ct). }
enough(PT:(YNA u fin tx /\(Ywa u bs ->Ywa fin bs)) /\YjJ(Yl fin)bs tx buf arr /\(forall a,YA tx 72 a ->memory fin a=memory(Yl caller)a)).
{ destruct PT as((Outer & Em) & PT1 & PT2);split.
{ apply(YCo b fin _ tx(Id fin)).
exact(YHo b u fin _ _ tx(YCo b(Yl caller)u tx eq_refl Snap)Ev Outer). }
split;[intros EB;exact(YaTw fin _ bs(Id fin)(Em(YaTw _ u bs eq_refl(Emp EB))))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
refine((fun Q=>conj(proj1 Q)(conj(YKV fin(Yl fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q))))
(Yi7z input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in *;lia)IndexCov Ru Align
(Ynm(Yl caller)u msg eq_refl Sc)Ev Ct Rf Cu)).
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ip If(Link & Mu0 & Src & Snap & Emp & (Cp & C2 & C3 & C4) & C5).
pose proof Ip as IpK;pose proof If as IfK.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Xr))as ToScanC.
destruct(YhXW input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed D Root ToScanC Ord Low BoArr88 ArrBuf BO caller ls fin rv At Ev IpK IfK C2)as(Rf2 & Wf & Bf).
split.
{ intro Rb0.
pose proof(Yn _ _ _ _ _ _ ToScanC At)as To.
destruct Ip as(((X & _ & T & _) & _) & _).
pose proof(Yav5(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))as Tu.
destruct(YoV input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
destruct(proj1 Tu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
apply(YmT fin _ bs(Id fin)).
exact(YdnH u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(YmT(Yl caller)u bs eq_refl(Link Rb0))Ev).
}
split.
{ intros Eq Fit;specialize(Mu0 Eq Fit);change(Ybx fin msg).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build(Yn _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X & _ & T & Mk) & Sc) & _).
pose proof(Yav5(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(YyA(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y & _ & Tf & _) & _) & _).
pose proof(Yav5(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
exact(Yk0V input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Mu0). }
split.
{ pose proof(Yn _ _ _ _ _ _ ToScanC At)as To.
destruct(YoV input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
pose proof(Move(Yl caller)u eq_refl Src)as Su.
pose proof(proj1(proj1 Su))as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
exact(Move fin _(Id fin)(proj1(YdnG u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv slab len0 sources b KeyAbove Mu Sk Ord Low Su
(Ypa(Yl caller)u bs _ eq_refl C2)Ev))). }
enough(PT:(YNA u fin tx /\(Ywa u bs ->Ywa fin bs)) /\YjJ(Yl fin)bs tx buf arr /\(forall a,YA tx 72 a ->memory fin a=memory(Yl caller)a)).
{ destruct PT as((Outer & Em) & PT1 & PT2);split.
{ apply(YCo b fin _ tx(Id fin)).
exact(YHo b u fin _ _ tx(YCo b(Yl caller)u tx eq_refl Snap)Ev Outer). }
split;[intros EB;exact(YaTw fin _ bs(Id fin)(Em(YaTw _ u bs eq_refl(Emp EB))))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build(Yn _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X & _ & T & Mk) & Sc) & _).
pose proof(Yav5(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(YyA(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y & _ & Tf & _) & _) & _).
pose proof(Yav5(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
pose proof(YKV(Yl caller)u bs tx buf arr eq_refl Cp)as Cu.
refine((fun Q=>conj(proj1 Q)(conj(YKV fin(Yl fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q))))
(YiVK input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Cu)).
Qed.

Theorem Yf5E input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (len0:N)(sources:word 64->N->Prop):
let Carry:=fun u=>Yj1 b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/YgB pl bo a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->
YjJ b bs tx buf arr ->YeL b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
(forall p k,sources p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0) ->
Ybx b msg ->w2n msg+176<=w2n fence+len0 ->Carry b ->
evaluate(YbG,b)=(None,final) ->
exists mid,reached YbG b YbX mid /\(Inv mid /\(YcB b bs ->YcB mid bs) /\Ybx mid msg /\Carry mid /\Ykj b mid tx /\(Ywa b bs ->Ywa mid bs) /\YnL b bs bo arr tx buf lo mid /\(forall a,YA tx 72 a ->memory mid a=memory b a)) /\
(Yo5 mid ->Yl final=Yl mid) /\exists last ret,evaluate(YbX,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last /\clock final=clock last.
Proof.
intros Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Warm Fit Seed Run.
assert(Above:forall p k,sources p k ->w2n buf+64<=w2n p).
{ pose proof(proj1(proj1 Seed))as(h & os & fs & ws & _ & _ & _ & _ & HT & _).
intros p l S;destruct(Inside p l S);lia. }
destruct(YiZX input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed fence len0 sources
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above(fun _ _=>Warm)Seed Run)
as(mid & Site & (At & Link & Order & Rest) & End).
exists mid;exact(conj Site(conj(conj At(conj Link(conj(Order eq_refl Fit)Rest)))End)).
Qed.
End Qcvu.

Module QazM.
Import Q9o.
Import QaQz.
Import QapK.
Import Qyv QalG.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY QaQB.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Q9f Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qix Qalt Qac1 QiW Qei Q9f Qvv Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import Qbus QavT QaW Q6F.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QrX Qu7 Qba1.
Import QaQD QtB.
Import QbDx QaR Qix.

 

Import QbHb QbKC QaVs QbYL QGa QaWd QqW Qaz Qi4.
Import Qare QwS QajU Qagz QgA QmF Qa1X.

Import QtA QdL QaBI.

 
Definition YTX {F}(s:state 64 F)bs tx sources:=
exists h os fs,List.Forall2(YaP s bs)block_rows os /\
List.Forall2(YaP s tx)tx_rows fs /\
(forall r,List.In r(os++fs) ->Ybb s h r) /\
(forall r,List.In r(os++fs) ->Yat(Ydu sources)r) /\Ywa s bs.

Lemma Ye9W {F}(s:state 64 F)bs tx sources:
YTX s bs tx sources ->Ywa s bs.
Proof. intros(_ & _ & _ & _ & _ & _ & _ & E);exact E. Qed.

Lemma Ye9X {F}(s:state 64 F)bs tx sources h os fs:
YTX s bs tx sources ->
List.Forall2(YaP s bs)block_rows os ->
List.Forall2(YaP s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybb s h r) ->
forall r,List.In r(os++fs) ->Yat(Ydu sources)r.
Proof.
intros(h0 & os0 & fs0 & B & T & R & Apart & _)Bl Tr Ready.
assert(Eo:os0=os)by(exact(Yr0 s h0 h bs _ _ _ B Bl
(fun r I=>R r(in_or_app _ _ _(or_introl I)))(fun r I=>Ready r(in_or_app _ _ _(or_introl I))))).
assert(Ef:fs0=fs)by(exact(Yr0 s h0 h tx _ _ _ T Tr
(fun r I=>R r(in_or_app _ _ _(or_intror I)))(fun r I=>Ready r(in_or_app _ _ _(or_intror I))))).
now subst os0 fs0.
Qed.

Lemma Ye9Y {F}(s t:state 64 F)bs tx sources h os fs:
YTX s bs tx sources ->
List.Forall2(YaP s bs)block_rows os ->
List.Forall2(YaP s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybb s h r) ->
w2n bs+72<dimword 64 ->w2n tx+72<dimword 64 ->
memaddrs t=memaddrs s ->be t=be s ->Yb0(YOG bs tx(os++fs))s t ->
YTX t bs tx sources.
Proof.
intros St B T R LB LT D Byte Keep.
exists h,os,fs;split;[|split;[|split]].
- exact(Y1W s t bs _ _ 72 D LB Yacj
(fun a C=>Keep bs 72 a(or_introl(conj eq_refl eq_refl))C)B).
- exact(Y1W s t tx _ _ 72 D LT YBv
(fun a C=>Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C)T).
- exact(YaDV s t h h bs tx _ D Byte(N.le_refl _)Keep R).
- split;[exact(Ye9X s bs tx sources h os fs St B T R)|].
refine(Yedv s t bs _ 72 os h B(fun r I=>R r(in_or_app _ _ _(or_introl I)))LB ltac:(lia)
(or_introl(conj eq_refl eq_refl))_ Keep(Ye9W s bs tx sources St)).
intros q I _ _;right;right;exists q;split;[apply in_or_app;now left|left;split;reflexivity].
Qed.

Lemma Yg93 {F}(s t:state 64 F)bs tx msg fence first owns X sources:
YZ s bs tx msg fence first owns ->
Yje s bs tx msg owns X ->
memaddrs t=memaddrs s ->be t=be s ->Yb0 X s t ->
YTX s bs tx sources ->YTX t bs tx sources.
Proof.
intros(h & old & fs & ws & H & _ & _ & B & T & MF & Fst & Limit & _ & _ & Bl & Tr & W & Group & _)Cover D Byte Keep St.
specialize(Cover h old fs ws H Bl Tr W Group).
destruct(List.Forall2_app_inv_l _ _ Bl)as(os & tail & Bo & _ & ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
refine(Ye9Y s t bs tx sources h os fs St Bo Tr
(fun r I=>proj1(proj1 Group r(Incl r I)))_ _ D Byte _);try(pose proof(w2n_lt h);lia).
intros b n a Owned C.
assert(Cell:YhQ bs tx msg(((os++tail)++fs)++ws)a).
{ destruct Owned as[(-> & ->)|[(-> & ->)|(r & I & S)]].
- left;unfold YA in *;lia.
- right;left;exact C.
- right;right;right;exists r,b,n;exact(conj(Incl r I)(conj S C)). }
destruct(Cover a Cell)as(p & k & A & L);exact(Keep p k a A L).
Qed.
Import QXp.

Lemma Ya0q {F}(s t:state 64 F)bs tx sources:
Yl t=Yl s ->YTX s bs tx sources ->YTX t bs tx sources.
Proof.
intros Frame(h & os & fs & B & T & R & Apart & Em). exists h,os,fs;split;[|split;[|split]].
- change(List.Forall2(YaP(Yl t)bs)block_rows os);now rewrite Frame.
- change(List.Forall2(YaP(Yl t)tx)tx_rows fs);now rewrite Frame.
- intros r I;exact(YGK s t h r Frame(R r I)).
- exact(conj Apart(YaTw s t bs Frame Em)).
Qed.

Lemma Yg92 {F}(s:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)sources:
YZ s bs tx msg fence first(fun b n=>owns b n \/Ydu sources b n) ->
Ywa s bs ->YTX s bs tx sources.
Proof.
intros(h & old & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & _ & Group & _)Em.
destruct(List.Forall2_app_inv_l _ _ Bl)as(os & tail & Bo & _ & ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
exists h,os,fs;split;[exact Bo|split;[exact Tr|split]].
- intros r I;exact(proj1(proj1 Group r(Incl r I))).
- split;[|exact Em];intros r I b n c k S;exact(proj2(proj1 Group r(Incl r I))b n c k(or_intror S)).
Qed.
End QazM.

Module Qc3Q.
Import QbnA Q6F Q4N.
Import QE4 QRO QlT.
Import Q9o.
Import QaQz.
Import QapK.
Import Qyv QalG.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY QaQB.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Q9f Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qix Qalt Qac1 QiW Qei Q9f Qvv Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import Qbus QavT QaW Q6F.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QrX Qu7 Qba1.
Import QaQD QtB.
Import QbDx QwS Qare Qa1X QaR Qix.

 

Import QbHb QGa QaWd QbKC QqW Qaz Qi4.
Import QOr QcbF QDZ QdL QsV.

 
Import QazM QaVs.
Theorem YkQ8(initial scan last baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv hp outer sources(wlo:N):
let Carry:=fun X u=>YhU u hp sources X /\Ylr u bs bo buf(Ydu sources) /\YTX u bs tx sources /\(Ybx scan msg ->Yl6 u msg) /\Yabw scan u bs pl msg X /\(YnL bentry bs bo arr tx buf wlo u /\(forall a,YA tx 72 a ->memory u a=memory bentry a))in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\Carry X u) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbX scan ->Inv scan ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
Yia scan tx hp outer sources ->88<=w2n(YE bs) ->w2n bo+88<=w2n arr ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached YbX scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Inv s ->(forall a,Ya s(strlit "addr")a ->YmU s tx a) ->Inv t) ->
evaluate(YbX,scan)=(Some(panSem.Return rv),last) ->Inv last.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index Run.
refine(YkRd initial scan last baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv Carry _ _ M Base Root Start Order Selected _ Index Run).
- intros X u v E(R & P & St & Hdr & Payload & (Q & Rw & Wy & W24) & Tx);split;[exact(YRe u v hp sources X E R)|split;[exact(YUe u v bs bo buf _ E P)|split;[exact(Ya0q u v bs tx sources E St)|]]].
split;[intro Seed;exact(YaD0 u v msg E(Hdr Seed))|split;[exact(Yk1W scan u v bs pl msg X E Payload)|split]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YKV u v bs tx buf arr E Q)|split;[exact(Ypa u v bs _ E Rw)|split]].
+ intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+ intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name(R & P & St & Hdr & Payload & (Q & Rw & Wy & W24) & Tx);split;[exact(Yalw u v hp sources X R D B W)|split].
+ refine(Ya49 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row & Member & Width & Seg);exact(proj2(R row Member Width)b len Seg).
+ split;[exact(Yg93 u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)|].
split;[intro Seed;exact(Ya9a u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(Yk1Y scan u v bs pl msg tx buf arr owns X Order D B W Work Payload)|]].
split;[|intros a Ca;rewrite(Ya61 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Ya91 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_ & _ & Prefix & _ & _).
split;[exact(Ya60 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X
(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
* intros y G Ly Ky;unfold YA in G.
rewrite(W _ _ y Prefix ltac:(unfold YA;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YA;lia)Ly Ky).
* intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YA;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0 & T0 & _) & _) & _).
destruct Ii as(_ & _ & Snapshot).
destruct Ix as(((Xi & Ti & Wi & RowsI & _) & _) & _).
apply(Ya3O initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+ intros row In Width Local;exact(proj1(RowsI row In Width)).
+ intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.
End Qc3Q.

Module Qcvv.
Import QbnA Q6F Q4N.
Import QU.
Import QE4 QRO QlT.
Import Q9o.
Import QaQz.
Import QapK.
Import Qyv QalG.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY QaQB.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Q9f Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qix Qalt Qac1 QiW Qei Q9f Qvv Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import Qbus QavT QaW Q6F.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Import QrX Qu7 Qba1.
Import QaQD QtB.
Import QbDx QaR Qix.

 

Import QbHb QbKC QaVs QbYL QGa QaWd QqW Qaz Qi4.
Import Qare QwS QajU Qagz QgA QmF Qa1X.

 
Import QazM Qc3Q.
Theorem Yjd4 input ctxt s0 k sys scan last baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo rv lower hp0 outer sources(wlo:N):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YbX scan ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\YTX u bs tx sources /\(Ybx scan msg ->Yl6 u msg) /\Yabw scan u bs pl msg X /\(YnL bentry bs bo arr tx buf wlo u /\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YF<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
Yia scan tx hp0 outer sources ->
88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
(forall s X,reached YbX scan(Yh guestFn_idx_start_storage)s ->Inv s ->Tables X s ->Ydc s bs tx buf arr msg owns X ->Yabw scan s bs pl msg X ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->YmU s tx addr) ->
YTO start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuO s sources) /\
forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Yabw scan t bs pl msg(Ygy s t X)) ->
evaluate(YbX,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(YkQ8 start scan last baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo rv hp0 outer sources wlo M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _ Run).
intros vs p ls rt Look s t v Here E Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof Live as(((X & Ts & Work & Rows & G & St & Hdr & Cache & ((Prot & Rws & Wy & W24) & TxS)) & Stable) & Obs & Snap).
assert(KB:FLOOKUP(globals s)Ybz=Some(ValWord buf))by(rewrite(YTZ sys s _(YN _ _(proj1 M)_ _ Sys)(Yn _ _ _ _ _ _ At Here));exact Key).
pose proof(Sites s X Here Live Ts Work Cache KB KeyAt)as(S & NextData).
destruct Ts as(Reg & Cov & Sep & Header).
assert(Room:forall h,Yo s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_ & h0 & parts & records & zones & old & fresh & ix & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & _).
unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as <-;lia. }
pose proof(YaN _ _ _ _ Here)as Time;rewrite Run,E in Time;cbn[snd]in Time.
pose proof(proj1(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybp;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Ya0s s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)
as(hu & os0 & r72 & fs & Hu & B0 & B72 & Tr & Rd & TxHu & Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YE bs /\len=Yc5(YE bs)arr).
set(extra:=fun b len=>(Ydu sources b len \/YOG bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaP s bs)(block_rows++[YaC])(os0++[r72]))
by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybb s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->Yay s hu r).
{ pose proof(proj2(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq & parts0 & records0 & zones0 & old0 & fresh0 & ix0 & Hq & _ & Bp & _ & Gp & StrongP & _).
assert(Ehq:hq=hu)by(unfold Yo in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(Yg8 s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yo s hp ->YnP s hp bo bo bs r ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->Yas ix=60 ->Yay s hp ix ->
(forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\
(forall b len,extra b len ->YS b len buf 64) /\Yat extra r /\Yat extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1 & A1 & R1 & I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2 & A2 & R2 & I2).
assert(Ehp:hp=hu)by(unfold Yo in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Ya6 s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_ & (_ & S1) & _);destruct B72 as((_ & S2) & _);change(Yj s bs 72=Word(Yv r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Yc5;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Yc5;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1 & _).
pose proof(YQV s hu ix Ready c w Sg)as Up;left;unfold Yc5;lia. }
destruct(YdAt input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(YuO s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both
(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[
left;left;exact C0|
right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|
right;left;exact C0]))S E ltac:(lia))as((Wt & Post) & StableT & Observed & Outer & Kept & NewGeometry & Moved & Row72 & MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(YayM s t hp0 sources X(Ygy s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(YaFX t bs bo buf extra(Ydu sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Ya0z s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YE bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YA,Yc5;lia. }
assert(WyT:forall y:word 64,YA(YE bs)(w2n bo-w2n(YE bs))y ->wlo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YA in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YA;lia)Ly Ky). }
assert(W24T:forall off,16<=off /\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YA tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow & MovedIx).
assert(KeepStart:Yb0(YOG bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YTm t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygy s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)
as(origin & registry & Rr & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & NameT & SizeT & (LiveT & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _ & _).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_ & _ & ApRow & _).
assert(Bt:List.Forall2(YaP t bs)block_rows os0).
{ apply(Y1W s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yacj);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybb t hpt r).
{ intros r I;apply(YaDV s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:YeL t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1 & o2 & B1' & B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(Yr0 t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaO t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Ya6 t hp' hpt r' row(YaO t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaO t hpt row ReadyRow)).
destruct Br as((_ & S1) & _);destruct SlotRow as(_ & S2);change(Yj t bs 72=Word(Yv r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(StT:YTX t bs tx sources).
{ refine(Ye9Y s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:Ybx scan msg ->Yl6 t msg).
{ intro Seed.
refine(YaZS s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0 & oss & fss & wss & PtrR & _ & _ & _ & _ & _ & MFR & FHR & _).
apply(YaKH s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
exact(conj(conj(ex_intro _(Ygy s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj StT(conj HdrT(conj(NextData t v E)(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT)))))))))StableT)(conj(YuP baseline s t tx wanted Obs Observed)(YHo scan s t _ _ tx Snap E Outer))).
Qed.
End Qcvv.

Module Qc3R.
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
Import Qxh.
Import QMP.
Import QK0.
Import Qfn.
Import Qai.
Import Qan.
Import Qcs.
Import Qew.
Import Q6F.
Import Qm8.
Import Qaj.
Import Qaz.
Import QbR.
Import QbC.
Import Qi4.
Import QbA.
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes Qix QyA QaAB QaIp.
Import Qa4 Qzi QCI.
Import QaBI QaR Qeu QtA QZ Qi4 QPz.

Theorem YgHT {F}(s t:state 64 F)bs tx msg fence first owns packet bytes:
YZ s bs tx msg fence first owns ->owns packet bytes ->96<=bytes ->
w2n msg+176<=w2n packet ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->
YbT s tx ->Ywa s bs ->
YbT t tx /\Ywa t bs.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & W & Group & ND & Bounds)
Own Len Msg Keep Fields Empty.
pose proof(Bounds packet bytes Own)as(_ & _ & End);pose proof(w2n_lt h).
set(K:=fun b n=>YS packet bytes b n).
assert(Kept:Yb0 K s t).
{ intros b n a S C;apply Keep;intros i Li E;subst a;unfold YA in C.
rewrite Yq in C by lia;unfold K,YS in S;lia. }
split.
- apply(Yhg s t tx Fields).
intros spec I;exact(YaH0 s t K tx 72 _ Kept ltac:(right;lia)(YBv spec I)ltac:(lia)).
- destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix & tail & B & _ & ->).
assert(Incl:forall q,List.In q prefix ->List.In q(((prefix++tail)++fs)++ws)).
{ intros q I;apply in_or_app;left;apply in_or_app;left;apply in_or_app;now left. }
refine(Yedv s t bs K 80 prefix h B(fun r I=>proj1(proj1 Group r(Incl r I)))ltac:(lia)ltac:(lia)
ltac:(right;lia)_ Kept Empty).
intros q I _ _;exact(proj2(proj1 Group q(Incl q I))packet bytes _ _ Own(or_introl(conj eq_refl eq_refl))).
Qed.
End Qc3R.

Module Qc3S.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import QOr QdL.
Import Qk2.
Import QVL QbA QqU Qes Qc9 Qe0 Qd2 Qa9 Qpv Qayn QUj QTK.
Import QF9 QhX Q4L.
Definition bounded_scan_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:=
YSj s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun hp parts records zones=>Y2S s hp dir parts records zones(w2n fence) /\
forall ad k p len,records ad ->zones ad k p len ->w2n p+len<=w2n fence).
Import Qbpj Qix.

 
Theorem YgQz {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(h0:word 64):
YZ s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->Yo s h0 ->
bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->
w2n msg+176<=w2n(Y8(memory s)msg 152) ->
w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>Ycr parts records zones fence(w2n h0-w2n fence)).
Proof.
intros Tables Own Gap H0(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Reads & Zones) & IX)A K.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tx & Fence & After & Top & _ & _ & _ & _ & _ & _ & _ & Fits).
unfold Yo in Ptr,H,H0;rewrite H in Ptr;injection Ptr as <-;rewrite H in H0;injection H0 as E0;subst h0.
set(more:=Y8C parts fence(w2n hp-w2n fence)).
destruct(YeTQ s hp dir parts records zones fence(w2n hp-w2n fence)Dir(proj1 Reads)Zones ltac:(lia)ltac:(lia)ltac:(lia))as(D & Slab).
assert(Ret:forall p len,Ycr parts records zones p len ->Ycr more records zones p len).
{ intros p len R;exact(YaKj _ _ _ _ _ _ _ R). }
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs & Tr & Cell & Buf & Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[apply(Ybwp _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|]|exact Slab].
exact(Yhnu s hp more records zones msg fence first bs tx owns Tables H Slab A K).
Qed.
End Qc3S.

Module Qc3T.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import QOr QdL.
Import Qk2.
Import QVL QbA QqU Qes Qe0 Qd2 Qa9 Qpv Qayn QUj QTK.
Import Qbpj QfL Qc9 QfJ Qx1 Qang Qaw2 Qc4 Qv9.

Import Qbpk Qc3S Qix.

 
Theorem YiAm {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(h0:word 64):
YZ s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->Yo s h0 ->
YEc s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yj s dir 24=Word(n2w 0) ->
w2n msg+176<=w2n(Y8(memory s)msg 152) ->
w2n(Y8(memory s)msg 152)+88<=w2n(Y8(memory s)msg 160) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>Ycr parts records zones fence(w2n h0-w2n fence)).
Proof.
intros Tables Own Gap H0 Catalog Count.
exact(YgQz s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns h0 Tables Own Gap H0
(YhsS s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Gap Count)).
Qed.
End Qc3T.

Module QdA8.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Import QIp Qh9 Qa2 Qbv Qdu Qek QY QU Qaf.
Import QaS5 Qbrd QXb ProtectedGlobal.
Import QbCW QbSG Qbzh Qv2 QbGl QbfZ Qh8 Qep QaWO QbE Qbj Qa5 Qca QaQ Qa1 QgZ.
Import panLang.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Qcf Qni Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x QBL.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QbNZ QbCV Qqr Qr9 Qx9 QboX Qbh.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QKa QY.
Import Q7Q QbD Qam.
Import Qcz Qak.
Import Qax.
Import Qdu Qeh Qa1 Qca Qek Qbj Qok Qbi Qaa.
Import QaH QAI QagB Qac QaK Qay QfD Qag.
Import QLA.
Import QbU QpY Qh8 Qkc QaN Qce Qah Qav.
Import QiR QaY QbN Qbd Qep QaC QqQ.
Import Qa1R QbXw Qoc QGF QcO QIh.
Import QbN3 QyC QbfZ.
Import Base.
Import panSem.
Import Qv2 QzN Qbf Qbn Q4N Q8q QdL QaL Qas QaA Qcb QbW Qae.
Import QqH QaOF.
Import Qa8k.
Import QBf.
Import Qk2 Qi4.
Import Qaq QlE Qcd.
Import QY Qad Qe0.
Import Qaqr QaE0 QamW QaLf QaPR QaO9 QaOC QhO QpJ Qar Qa4 Qd0 Qea Qdp Qac QU QG QQ QN QT Qaf QJ Qaa.
Import QaPS QbGm Qajq QaG Qavk Qlw.
Import QbYr QAH Qcg Qafv QaI.
Import QaWb Qvu QaLm Qu7 Qim QeE Qr3 Qx2 QapK QaR.
Import panProps.
Import QaO.
Import Qaq.
Import Qaad Qazi Qbw1 QaLm QapK QaR Qac0 QaT Qe0.
Import list.
Import pan_commonProps.
Import QOr QdL.
Import lemmas.
Import alignment.
Import Qaq9 Qaq Qad Qar QaL QbJ Qcg QG Qaa Qab Qae QaxS Qaum QavL QYj QatW QavK Qc4 Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Import QaAP QaR QAh QaT Qa9 QaO Qbm Qem Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QWn QaLg.
Import QaBV QDZ QaMU.
Import QsV Qasx QTr QPS.
Import Qa4.
Import Qew Qcq QbtZ Q9o Q6F Qah QxM QaPT.
Import Qblr.
Import Qbf QbC Qb5 Qas QbwZ QjS Qbuf Qfy.
Import Qbij Qac0 QbCX.
Import Qk2 QAH Qbw1.
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qf2 Qa5.
Import Qbj Qdu QbmG.
Import Qdi Qb6 QG9.
Import Qoc QbIL Qa2 Qaf ProtectedGlobal Qs4 QJ.
Import Qb9x QrX QtB Qvu QaLm Qi4 QqQ Qa8k.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qat Qa0 Qik Qdl QbD QjK Qd9 Qro QdP Qcw Qkp.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QbA Qap QkV Qax Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ.
Import QaA QbC Qb5 Qbn.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QLc QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ.

Import QeE Qjc.
Import QEb.
Import QJB QDl Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN Qr3.
Import QdR Qco Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ Qi8 QxC QL3 Qj8.
Import QaWO QOZ QNE QMV QGG Qim QEF QapY QFW QrK Qbo.
Import Qv2 Qaoq.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qea.
Import QaiB Qara Qe0 Qc9.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3.
Import QcjN QuV Qaoq Qa8k.

Import QbSH QmF QqH QdL QrX Qar.

 
Theorem Ylws {F}(live t:state 64 F)bs pl rows count bo arr tx log builder msg fence first hp old fresh warm sources
(hq:word 64)(old2 fresh2 warm2:list table_instance)(owns2:word 64->N->Prop):
Yf5 live bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->
memory t=memory live ->memaddrs t=memaddrs live ->be t=be live ->
(forall row,List.In row sources ->Yas row=32 ->
Yat(YFn(YR bs pl rows count bo arr tx log builder fence first)((old++fresh)++warm))row) ->
List.Forall2(YaP t bs)(block_rows++[YaC])old2 ->List.Forall2(YaP t tx)tx_rows fresh2 ->
List.Forall2(YaP t msg)message_access_rows warm2 ->YcS t hq owns2((old2++fresh2)++warm2) ->
forall r,List.In r((old2++fresh2)++warm2) ->Yat(Ydu sources)r.
Proof.
intros Lay Mem Dom Byte Sep Bl2 Tr2 Wa2 G2 r I.
destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & Wa & G & _).
pose proof(Yc2t live t Mem Dom _ _ _ Bl)as BlT.
pose proof(Yc2t live t Mem Dom _ _ _ Tr)as TrT.
pose proof(Yc2t live t Mem Dom _ _ _ Wa)as WaT.
pose proof(YeST live t Mem Dom Byte _ _ _ G)as GT.
assert(Eo:old2=old).
{ apply(Yg8 t hq hp bs _ _ _ Bl2 BlT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(Yg8 t hq hp tx _ _ _ Tr2 TrT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(Yg8 t hq hp msg _ _ _ Wa2 WaT);intros q Iq;
[exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.
intros b k c m(q & Iq & W & Sq)Sr.
pose proof(Sep q Iq W c m b k(or_intror(ex_intro _ r(conj I Sr)))Sq)as Ap.
unfold YS in *;lia.
Qed.
End QdA8.

Module QauJ.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Import QIp Qh9 Qa2 Qbv Qdu Qek QY QU Qaf.
Import QaS5 Qbrd QXb ProtectedGlobal.
Import QbCW QbSG Qbzh Qv2 QbGl QbfZ Qh8 Qep QaWO QbE Qbj Qa5 Qca QaQ Qa1 QgZ.
Import panLang.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Qcf Qni Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x QBL.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QbNZ QbCV Qqr Qr9 Qx9 QboX Qbh.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QKa QY.
Import Q7Q QbD Qam.
Import Qcz Qak.
Import Qax.
Import Qdu Qeh Qa1 Qca Qek Qbj Qok Qbi Qaa.
Import QaH QAI QagB Qac QaK Qay QfD Qag.
Import QLA.
Import QbU QpY Qh8 Qkc QaN Qce Qah Qav.
Import QiR QaY QbN Qbd Qep QaC QqQ.
Import Qa1R QbXw Qoc QGF QcO QIh.
Import QbN3 QyC QbfZ.
Import Base.
Import panSem.
Import Qv2 QzN Qbf Qbn Q4N Q8q QdL QaL Qas QaA Qcb QbW Qae.
Import QqH QaOF.
Import Qa8k.
Import QBf.
Import Qk2 Qi4.
Import Qaq QlE Qcd.
Import QY Qad Qe0.
Import Qaqr QaE0 QamW QaLf QaPR QaO9 QaOC QhO QpJ Qar Qa4 Qd0 Qea Qdp Qac QU QG QQ QN QT Qaf QJ Qaa.
Import QaPS QbGm Qajq QaG Qavk Qlw.
Import QbYr QAH Qcg Qafv QaI.
Import QaWb Qvu QaLm Qu7 Qim QeE Qr3 Qx2 QapK QaR.
Import panProps.
Import QaO.
Import Qaq.
Import Qaad Qazi Qbw1 QaLm QapK QaR Qac0 QaT Qe0.
Import list.
Import pan_commonProps.
Import QOr QdL.
Import lemmas.
Import alignment.
Import Qaq9 Qaq Qad Qar QaL QbJ Qcg QG Qaa Qab Qae QaxS Qaum QavL QYj QatW QavK Qc4 Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Import QaAP QaR QAh QaT Qa9 QaO Qbm Qem Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QWn QaLg.
Import QaBV QDZ QaMU.
Import QsV Qasx QTr QPS.
Import Qa4.
Import Qew Qcq QbtZ Q9o Q6F Qah QxM QaPT.
Import Qblr.
Import Qbf QbC Qb5 Qas QbwZ QjS Qbuf Qfy.
Import Qbij Qac0 QbCX.
Import Qk2 QAH Qbw1.
Import Qbc QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr Qak QaF QaJ Qbd.
Import Qay QaH QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QaK Qyf QcE.
Import Qac QbN.
Import Qca QAI QaY.
Import Qa1 Qf2 Qa5.
Import Qbj Qdu QbmG.
Import Qdi Qb6 QG9.
Import Qoc QbIL Qa2 Qaf ProtectedGlobal Qs4 QJ.
Import Qb9x QrX QtB Qvu QaLm Qi4 QqQ Qa8k.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QyX Qat Qa0 Qik Qdl QbD QjK Qd9 Qro QdP Qcw Qkp.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QbA Qap QkV Qax Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ.
Import QaA QbC Qb5 Qbn.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QLc QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ.

Import QeE Qjc.
Import QEb.
Import QJB QDl Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN Qr3.
Import QdR Qco Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ Qi8 QxC QL3 Qj8.
Import QaWO QOZ QNE QMV QGG Qim QEF QapY QFW QrK Qbo.
Import Qv2 Qaoq.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qea.
Import QaiB Qara Qe0 Qc9.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3.
Import QcjN QuV Qaoq Qa8k.

Import QbSH QmF QqH QdL Qar.

Import QdA8 QTL QaR QrX Qad.

 
Lemma YdZX {F}(s:state 64 F)hp0 sources(Y:word 64->N->Prop):
YhU s hp0 sources Y ->Yo s hp0 ->
forall b len,Ydu sources b len ->88<=w2n b /\24<=len /\forall hp,Yo s hp ->w2n b+len<=w2n hp.
Proof.
intros Rows H b len(r & I & W & S);destruct(Rows r I W)as((Base & Wd & Wide & Live) & _).
destruct(Ycu s hp0 _ _ _ _ Live Base Wide b len S)as(L & Sz & E).
split;[exact L|split;[exact Sz|intros hp Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-;exact E]].
Qed.

 
Theorem Ydcu {F}(live t:state 64 F)bs pl rows count bo arr tx log builder msg fence first hp old fresh warm sources hp0
(Y:word 64->N->Prop)(owns:word 64->N->Prop):
YZ t bs tx msg fence first owns ->
Yf5 live bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->
memory t=memory live ->memaddrs t=memaddrs live ->be t=be live ->
(forall row,List.In row sources ->Yas row=32 ->
Yat(YFn(YR bs pl rows count bo arr tx log builder fence first)((old++fresh)++warm))row) ->
YhU t hp0 sources Y ->Yo t hp0 ->
YZ t bs tx msg fence first(fun b n=>owns b n \/Ydu sources b n).
Proof.
intros Tables Lay Mem Dom Byte Sep Rows H0.
apply(Ya82 t bs tx msg fence first owns _ Tables);[|exact(YdZX t hp0 sources Y Rows H0)].
intros hq o f w Hq Bl Tr Wa G r I.
exact(Ylws live t bs pl rows count bo arr tx log builder msg fence first hp old fresh warm sources hq o f w owns Lay Mem Dom Byte Sep Bl Tr Wa G r I).
Qed.
End QauJ.

Module Qc3U.
Import Base.
Import words.
Import panSem.
Import QrX Qx2 QcuE QF9 Qa4 Qbf QaG QaL Qe0 Qad Qaq Qar.
Open Scope N_scope.

Definition Ygdz sources(packet:word 64):=
forall b len,Ydu sources b len ->YS b len packet 96.










Lemma YjjT {F}(s:state 64 F)hp sources X packet:
YhU s hp sources X ->
(forall r,List.In r sources ->Yas r=32 ->w2n packet+96<=w2n(Yv r)) ->
Ygdz sources packet.
Proof.
intros Rows Above b len(r & Member & Width & Seg);right.
pose proof(YqX s hp r b len(proj1(Rows r Member Width))Seg).
specialize(Above r Member Width);lia.
Qed.
End Qc3U.

Module QdA9.
Import Base.
Import words.
Import panSem.
Import QrX Qx2 QcuE QF9 Qa4 Qbf QaG QaL Qe0 Qad Qaq Qar.
Open Scope N_scope.
Import Base Classical.
Import QF9.
Import QakE Q8q QacD Qes Qix QyA Qc4 QaG Qbf QaO QaR QbI QaT Qa9 Qbm QbW Qad QaL Qaq Qe0 Qa4 Qar QaI Qd0 QY QU Qae Qx1 QmA QAQ.
Import finite_map.
Import Qbb Qbn QbM Qcb.
Import QaG QaI Qad Qe0 Qk2 Qar Qaq Qi4 QY Qim Qu7 Qac QN QT QJ.
Import Qc3U Q8q Q4N QrX.

 
Lemma Yj9v {F}(s:state 64 F)hp sources(Y:word 64->N->Prop)(dir buf packet:word 64):
YhU s hp sources Y ->Yo s hp ->Ygdz sources packet ->
(forall r,List.In r sources ->Yas r=32 ->w2n buf<=w2n(Yv r)) ->
YhU s hp sources(YXz s dir buf packet).
Proof.
intros Rows H Apart Low row I W;destruct(Rows row I W)as(Ready & _);split;[exact Ready|].
intros b len Seg;left.
exact(YiMp s hp dir buf packet row b len H Ready(Low row I W)Seg(Apart b len(ex_intro _ row(conj I(conj W Seg))))).
Qed.

 
Lemma Ylf7 sources(tx buf:word 64):
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->w2n buf+64<=w2n tx ->
forall r,List.In r sources ->Yas r=32 ->w2n buf<=w2n(Yv r).
Proof. intros Floor Order r I _;specialize(Floor r I);lia. Qed.
End QdA9.

Module Qc3V.
Import Base.
Import words.
Import panSem.
Import QrX Qx2 QcuE QF9 Qa4 Qbf QaG QaL Qe0 Qad Qaq Qar.
Open Scope N_scope.
Import Base Classical.
Import QF9.
Import QakE Q8q QacD Qes Qix QyA Qc4 QaG Qbf QaO QaR QbI QaT Qa9 Qbm QbW Qad QaL Qaq Qe0 Qa4 Qar QaI Qd0 QY QU Qae Qx1 QmA QAQ.
Import finite_map.
Import Qbb Qbn QbM Qcb.
Import QaG QaI Qad Qe0 Qk2 Qar Qaq Qi4 QY Qim Qu7 Qac QN QT QJ.
Import Qc3U Q8q Q4N QrX.

Import finite_map.
Import QdA9 QEJ Qaq Qi4 QZ.

 
Theorem Ykki {F}(tailfin before:state 64 F)hp0 sources(Y:word 64->N->Prop)(dir buf packet tx:word 64):
YhU tailfin hp0 sources Y ->Yo tailfin hp0 ->
(forall r,List.In r sources ->Yas r=32 ->w2n packet+96<=w2n(Yv r)) ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->w2n buf+64<=w2n tx ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k YqA ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->
YhU before hp0 sources(YXz before dir buf packet).
Proof.
intros Rows Hp Above Floor Order Dom Byte Keep Keys.
pose proof(YjjT tailfin hp0 sources Y packet Rows Above)as Apart.
assert(Seg:YhU tailfin hp0 sources(Ydu sources)).
{ intros row I W;destruct(Rows row I W)as(R & _);split;[exact R|intros b len S;exists row;auto]. }
assert(Kept:Yb0(Ydu sources)tailfin before).
{ intros b len a(row & I & W & S)(Lo & Hi);apply Keep;intros i Li E.
pose proof(Apart b len(ex_intro _ row(conj I(conj W S))))as Ap.
pose proof(YqX tailfin hp0 row b len(proj1(Rows row I W))S)as St.
pose proof(Above row I W)as Ab;pose proof(w2n_lt(Yv row))as Wt.
subst a;rewrite Yq in Lo,Hi by lia;unfold YS in Ap;lia. }
assert(HpB:Yo before hp0)by(unfold Yo in *;rewrite Keys by(cbn;tauto);exact Hp).
exact(Yj9v before hp0 sources _ dir buf packet
(YayM tailfin before hp0 sources _ _ Seg Dom Byte(fun b len X=>X)Kept)HpB Apart
(Ylf7 sources tx buf Floor Order)).
Qed.
End Qc3V.

Module QdBa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QbC QbA Qac Qyn QaRd Qc3T QauJ Qa5D Qc3V QcjM QbYM QtB QrX Qvu Q4N Qv9 QaR QaG QqH QdL QF9 Qad QY Qar QEJ QZ Qae QaA Qas Qb3Q QJ Qix QmF Qbf.
Open Scope N_scope.

 
Theorem YgH2 {F}(live tailfin before b:state 64 F)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 outer sources:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
YZ tailfin bs tx msg fence first owns ->
Yf5 live bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->
memory tailfin=memory live ->memaddrs tailfin=memaddrs live ->be tailfin=be live ->
Yia tailfin tx hp0 outer sources ->
YhU tailfin hp0 sources(Ydu sources) ->
Yo tailfin hp0 ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
(forall r,List.In r sources ->Yas r=32 ->
w2n packet+96<=w2n(Yv r) /\
Yat(YFn(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))r) ->
96<=bytes ->w2n msg+176<=w2n packet ->w2n buf+64<=w2n tx ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k YqA ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->
YEc before bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
Yj before dir 24=Word(n2w 0) ->
w2n msg+176<=w2n(Y8(memory before)msg 152) ->
w2n(Y8(memory before)msg 152)+88<=w2n(Y8(memory before)msg 160) ->
Yl b=Yl before ->
Yia b tx hp0 outer sources /\
YhU b hp0 sources(YXz before dir buf packet) /\
(forall p k,Ydu sources p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\
Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Ydu sources).
Proof.
intros owns bytes Tables Layout Mem Dom Byte Directory Rows H0 Floor Sep Len Msg Buf Db Bb Keep Keys Cat Zero AA AK Frame.
pose proof Tables as(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & _).
assert(Own:owns packet bytes)by(right;auto).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(Hb:Yo before hp0)by(unfold Yo in *;rewrite Keys by(cbn;tauto);exact H0).
set(ext:=fun p k=>owns p k \/ Ydu sources p k).
pose proof(Ydcu live tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm sources hp0 _ owns
Tables Layout Mem Dom Byte(fun r I W=>proj2(Sep r I W))Rows H0)as Et.
pose proof(YaxA tailfin before bs tx msg fence first ext packet bytes Et(or_introl Own)Len ltac:(lia)ltac:(lia)Msg Fit
(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)as Eb.
pose proof(Ykki tailfin before hp0 sources _ dir buf packet tx Rows H0
(fun r I W=>proj1(Sep r I W))Floor Buf Db Bb Keep Keys)as Rb.
pose proof(YgHX tailfin before bs tx msg fence first owns packet bytes Tables Own Len ltac:(lia)ltac:(lia)Msg Fit Keep)as O.
assert(Tb:FLOOKUP(globals before)(strlit "ts")=Some(ValWord tx))by(rewrite Keys by(cbn;tauto);exact Ts).
pose proof(YKW tailfin before tx hp0 outer sources Directory(conj Db(conj Bb O))Tb)as DirB.
assert(Above:forall p k,Ydu sources p k ->w2n fence<=w2n p).
{ intros p k(r & I & W & S);pose proof(YqX tailfin hp0 r p k(proj1(Rows r I W))S);pose proof(proj1(Sep r I W));lia. }
assert(Tbuild:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl b))(strlit "ts")=Some(ValWord tx));now rewrite Frame).
split;[exact(YKW before b tx hp0 outer sources DirB(YCo before before b tx Frame(YSI before tx))Tbuild)|].
split;[exact(YRe before b hp0 sources _ Frame Rb)|].
split.
- intros p k S;split;[exact(Above p k S)|].
pose proof(proj2(proj2(YdZX tailfin hp0 sources _ Rows H0 p k S))hp0 H0);lia.
- pose proof(YiAm before bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp0
(Yc7x before bs tx msg fence first owns _ Eb)Own ltac:(lia)Hb Cat Zero AA AK)as Slab.
assert(C:Yj1 before before bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Ydu sources)).
{ exact(conj Slab(conj Eb(conj(fun _ _ _ _ _=>eq_refl)(YgeL before bs pl rows n bo arr tx log buf cell dir floor _ sources Cat Above)))). }
destruct(Yalt before b before bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence _(Ydu sources)Frame C)as(S & E & _ & K).
exact(conj S(conj E(conj(fun _ _ _ _ _=>eq_refl)K))).
Qed.
End QdBa.

Module Qc3W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QbC QbA Qac Qyn QaRd Qc3T QauJ Qa5D Qc3V QcjM QbYM QtB QrX Qvu Q4N Qv9 QaR QaG QqH QdL QF9 Qad QY Qar QEJ QZ Qae QaA Qas Qb3Q QJ Qix QmF Qbf.
Open Scope N_scope.

Import Qa64 QdBa Qc1K QuV QQ Qoc QlT Qaq.

 
Theorem Yg3w {F}(tailfin before b:state 64 F)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address(Good:table_instance->Prop):
let P:=fun t=>YatG bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first Good t(w2n packet+96)in
((exists h0 o,Yo tailfin h0 /\Yia tailfin tx h0 o nil) \/
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(YoH,ep)=(None,fin) /\Yl tailfin=Yl fin) ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
YZ tailfin bs tx msg fence first owns ->
96<=bytes ->w2n msg+176<=w2n packet ->w2n buf+64<=w2n tx ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k YqA ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->
YEc before bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
Yj before dir 24=Word(n2w 0) ->
Ybx tailfin msg ->
Yl b=Yl before ->
exists hp0 outer sources,Yo b hp0 /\Ybx b msg /\w2n msg+176<=w2n fence+(w2n hp0-w2n fence) /\
((exists h0 o,Yo tailfin h0 /\Yia tailfin tx h0 o nil) ->sources=nil) /\
(forall r,List.In r sources ->Yas r=32 ->Good r /\w2n packet+96<=w2n(Yv r)) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) /\
Yia b tx hp0 outer sources /\
YhU b hp0 sources(YXz before dir buf packet) /\
(forall p k,Ydu sources p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\
Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Ydu sources).
Proof.
intros P Ret owns bytes Tables Len Msg Buf Db Bb Keep Keys Cat Zero Order Frame.
pose proof Tables as(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & _).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:Ybx before msg).
{ refine(YqU tailfin before msg ltac:(lia)_ Order).
intros a Within;apply Keep;intros i I E;subst a.
unfold YA in Within;rewrite Yq in Within by lia;lia. }
assert(Wb:Ybx b msg)by(change(Ybx(Yl b)msg);rewrite Frame;exact W).
assert(HeapB:forall q,Yo tailfin q ->Yo b q).
{ intros q Ptr;change(Yo(Yl b)q);rewrite Frame;change(Yo before q).
unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr. }
assert(Space:forall top,Yo tailfin top ->w2n msg+176<=w2n fence+(w2n top-w2n fence)).
{ intros top Pt;unfold Yo in Pt,H;rewrite H in Pt;injection Pt as <-;lia. }
destruct(classic(exists h0 o,Yo tailfin h0 /\Yia tailfin tx h0 o nil))as[(h0 & o & EmptyHp & EmptyDir)|Nonempty].
{ destruct(Ypw tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)
as(hp & old & fresh & warm & Layout).
exists h0,o,nil;split;[exact(HeapB h0 EmptyHp)|]. split;[exact Wb|split;[exact(Space h0 EmptyHp)|]]. split;[reflexivity|]. split;[intros r[]|]. split;[intros r[]|split;[intros r q[]|]].
exact(YgH2 tailfin tailfin before b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm h0 o nil
Tables Layout eq_refl eq_refl eq_refl EmptyDir ltac:(intros r[])EmptyHp ltac:(intros r[])ltac:(intros r[])
Len Msg Buf Db Bb Keep Keys Cat Zero(proj1 W)(proj2 W)Frame). }
destruct Ret as[FalseCase|Ret];[contradiction|].
destruct(Yg3y bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first Good tailfin _ Ret)
as(live & Live & Mem & Dom & Byte & Heap).
destruct(YcAS bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first Good tailfin live _ Live Mem Dom Byte Ts)
as(hp0 & outer & sources & hp & old & fresh & warm & Hlive & Directory & Rows & GoodRows & Floor & Pair & Layout & Sep).
assert(H0:Yo tailfin hp0)by(unfold Yo in *;now rewrite Heap).
exists hp0,outer,sources;split;[exact(HeapB hp0 H0)|]. split;[exact Wb|split;[exact(Space hp0 H0)|]]. split;[contradiction|]. split;[intros r I B;exact(conj(GoodRows r I B)(proj1(Sep r I B)))|]. split;[exact Floor|split;[exact Pair|]].
exact(YgH2 live tailfin before b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 outer sources
Tables Layout Mem Dom Byte Directory Rows H0 Floor
(fun r I B=>conj(proj1(Sep r I B))(proj1(proj2(Sep r I B))))
Len Msg Buf Db Bb Keep Keys Cat Zero(proj1 W)(proj2 W)Frame).
Qed.

Theorem Yiyn {F}(tailfin before b:state 64 F)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address:
let P:=fun t=>YjE t bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in
((exists h0 o,Yo tailfin h0 /\Yia tailfin tx h0 o nil) \/
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(YoH,ep)=(None,fin) /\Yl tailfin=Yl fin) ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
YZ tailfin bs tx msg fence first owns ->
96<=bytes ->w2n msg+176<=w2n packet ->w2n buf+64<=w2n tx ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
(forall k,List.In k YqA ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->
YEc before bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
Yj before dir 24=Word(n2w 0) ->
Ybx tailfin msg ->
Yl b=Yl before ->
exists hp0 outer sources,Yo b hp0 /\Ybx b msg /\w2n msg+176<=w2n fence+(w2n hp0-w2n fence) /\
((exists h0 o,Yo tailfin h0 /\Yia tailfin tx h0 o nil) ->sources=nil) /\
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) /\
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) /\
Yia b tx hp0 outer sources /\
YhU b hp0 sources(YXz before dir buf packet) /\
(forall p k,Ydu sources p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\
Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Ydu sources).
Proof.
intros P Ret owns bytes Tables Len Msg Buf Db Bb Keep Keys Cat Zero Order Frame.
pose(Good:=fun _:table_instance=>True).
assert(Lift:forall x,P x ->YatG bs pl rows n bo arr tx livefloor log kbuf address
(BuilderKeyBuffer buf)msg fence first Good x(w2n packet+96)).
{ intros x(prior & (rn & L & R) & Fl);exists L;split;[exists prior;split;[exists rn;exact R|exact Fl]|intros;exact I]. }
destruct(Yg3w tailfin before b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address Good
ltac:(destruct Ret as[Empty|[At|(ep & fin & M & V & Run & E)]];[now left|right;left;exact(Lift _ At)|right;right;exists ep,fin;exact(conj M(conj(Lift _ V)(conj Run E)))])
Tables Len Msg Buf Db Bb Keep Keys Cat Zero Order Frame)
as(h & outer & src & A & B & C & D & _ & Rest).
exists h,outer,src;exact(conj A(conj B(conj C(conj D Rest)))).
Qed.
End Qc3W.

Module QVV.
Import QbpN QfR.
Import Qbuh Qn8 Quz QZ Qi4.
Import QbnA Q6F.
Import QapK Qew QU.
Import QE4 QRO QlT.
Import QsV.
Import QWn.
Import Qawp Q4N Q8q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaAA QaPk Qaz4 QaG QaA QY Qas QbC QU QbJ QhO Qiw Qcg QfG QC4 Qaf Qa3 Qei QeP Qak QZ Q78 QaAk Qbf QUI QJ.
Import alignment.
Import QaNx Qvv Qfn Q9f QaPi QTc QaLJ QaKd Qvd Qew Qcs Qan Qai QaW QeY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QaNy QaP3.
Import panLang.
Import QaYY QT3 QcE Qf2 Qah QQA Qvv QUI Qbx QaO Qn4 QdV Qbm QbI QaT Qa9 QaP.
Local Abbreviation scan_loop:=(While outer_guard Ydw).
Import QAO QKU.
Import QyA QNs QbT QaG Qar Qaq Qad Qf8.

Import Qa1d Qa1Y Qbco QwS QAk QsV Q9f QaR Qix.

 

Import Q9o.
Import QaQz.
Import QapK.
Import Qyv QalG.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY QaQB.
Import list.
Import pan_commonProps.
Import Qaz Qb7 Qck QeC Qan.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import QT QU Qck QaD Qge QdL QQ Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.
Import Qbf Qa9 Qcq QcV QaT Qa4.
Import Qba Qafv QeY Qth Qah.
Import Qi4 Qvd Q3n.
Import QbC QaA ProtectedGlobal Qab QZ QIq QaA5 QiI.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qalt Qac1 QiW Qei Q9f Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import Qbus QavT QaW Q6F.
Import Qu7 Qba1.
Import QaQD.
Import QbDx QwS Qare Qa1X QaR Qix.

Import QGa QbYL Qcvt QbKC QaVs QqW Qaz.
Import QbHb QwY Qvv.
Import Qvu QtB QrX.


Import Qyn Qcvu Q9o Qyv QK0 Qbb Qbm QbW Qar QY.
 
Lemma source_peers {F}(s:state 64 F)bs tx msg fence first bo buf dir(owns X:word 64->N->Prop):
YZ s bs tx msg fence first(fun b n=>owns b n \/ X b n) ->
YLt s dir buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
(forall p k,X p k ->w2n fence<=w2n p) ->
Ylr s bs bo buf X.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Span Before Hi Above hp r ix Ptr(_ & (_ & Slot) & _ & _ & _ & Ready & _)Name Width Live.
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ybg s bs _ os YaC Block ltac:(apply List.in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _).
assert(I:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q I)as(Rq & Apart).
change(Yj s bs 72=Word(Yv q))in Field.
assert(r=q)by(apply(Ya6 s hp hp r q Ready Rq);congruence);subst r.
split;[|split;[|split]].
- intros b m S;specialize(Above b m S);pose proof(Bounds b m(or_intror S));lia.
- intros b m S;specialize(Above b m S);unfold YS;lia.
- intros b m c k S P;exact(Apart b m c k(or_intror S)P).
- intros b m c k S P;specialize(Above b m S);pose proof(Span hp ix Ptr Name Live c k P);unfold YS;lia.
Qed.

 
Import QazM Qcvv QaBI.
Import Qr3 Qatu.
Theorem YhRs input ctxt s0 k out(sys:state 64 HostMemory.HostMemory)en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)hp0 outer sources(len0:N):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK b u tx /\forall a,wanted a ->memory u a=memory b a in
let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/YgB pl bo a) ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->
YjJ b bs tx buf arr ->YeL b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk en ->
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->w2n bo+72<=floor ->
Ywa b bs ->Yia b tx hp0 outer sources ->YhU b hp0 sources seed ->
(forall p k,Ydu sources p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0) ->
Ybx b msg ->w2n msg+176<=w2n fence+len0 ->
Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0(Ydu sources) ->
Ydf9 b fence ->(forall hp,Yo b hp ->w2n hp<=w2n fence+len0) ->
((exists v,YfM sources v) ->
wanted(pl+n2w 48)%w /\
Yawe b bs pl tx msg fence first seed /\
forall mid,reached YbG b YbX mid ->
let Loop:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\YjJ u bs tx buf arr) /\YbA u msg) /\Ymn b u tx wanted /\Ykj mid u tx in
(forall s X,reached YbX mid(Yh guestFn_idx_start_storage)s ->Done s ->Yl6 s msg ->Loop X s ->Ydc s bs tx buf arr msg owns X ->Yabw mid s bs pl msg X ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->YmU s tx addr) ->
YTO start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuO s sources) /\
forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Yabw mid t bs pl msg(Ygy s t X))) ->
evaluate(YbG,b)=(None,final) ->
(exists Z,Ykf final bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
YhU final hp0 sources Z /\Yia final tx hp0 outer sources /\
Ydc final bs tx buf arr msg owns Z /\YTX final bs tx sources /\
Ylr final bs bo buf(Ydu sources)) /\
YnL b bs bo arr tx buf lo final /\(forall a,YA tx 72 a ->memory final a=memory b a) /\Ymn b final tx wanted.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Emp Dir0 Rows0 Inside Warm Fit Seed Ceiling Limit0 Sites0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
set(Need:=fun a=>wanted a \/ (lo<=w2n a /\YbPn pl bs a)).
assert(Sp:104<=lo)by(unfold lo;change(w2n YF)with 2701132496;lia).
assert(RangeN:forall a,Need a ->104<=w2n a /\w2n a+8<=floor).
{ intros a[W|(L0 & _ & E)];[exact(Range a W)|lia]. }
assert(SelN:forall a,Need a ->(88<=w2n a /\w2n a+8<=w2n bs) \/YgB pl bo a).
{ intros a[W|(L0 & _ & E)];[exact(Selected a W)|left;lia]. }
assert(WordsN:forall a,Need a ->Yfx owns lo bs arr buf a).
{ intros a[W|(L0 & E)];[exact(Words a W)|].
exact(Yg1J bs pl rows n bo arr tx log buf fence first packet stop lo a ltac:(lia)L0 ltac:(lia)E). }
destruct(YfAd b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 seed(Ydu sources)
(exists v,YfM sources v)Seed Ceiling Limit0(fun U0=>proj1(proj2(Sites0 U0))))as(Extra & Joined & InsideEx & Bind).
set(AllParts:=fun p k=>Ydu sources p k \/ Extra p k).
assert(AllInside:forall p k,AllParts p k ->w2n fence<=w2n p /\ w2n p+k<=w2n fence+len0).
{ intros p k0[J|J];[exact(Inside p k0 J)|exact(InsideEx p k0 J)]. }
destruct(Yf5E input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib Need seed len0 AllParts
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend RangeN SelN Msg Init KB Nib L F I Before Hi Align Stable WordsN U P Cut Cb Rb BoArr88 ArrBuf ArrFloor AllInside Warm Fit Joined Run)
as(mid & TailS & (((Facts & Sep) & Dsc & KeepN) & _ & WarmMid & Src & SnapMid & Em & CarryMid & TxMid) & Empty & LastS).
pose proof(fun a(W:wanted a)=>KeepN a(or_introl W))as Keep.
destruct LastS as(endTail & returnTail & Eval & Exit & Clock).
destruct Facts as(Y & Ext & (RegisteredMid & NamedSpan & SepMid & ReadMid & CoverMid) & WorkMid).
assert(HeadFloor:Y2n mid bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(NamedSpan hp ix Pt Named Rd(Yv ix)88(or_introl(conj eq_refl eq_refl))));lia. }
destruct Src as(Slab & RtAll & KeepAll & Kai).
pose proof(Yd8 mid bs tx msg fence first(fun p k=>owns p k \/Ydu sources p k)_ RtAll
ltac:(intros p k0[J|J];[now left|right;now left]))as Rt.
assert(Kept:Yb0(Ydu sources)b mid)by(intros p k0 a J;exact(KeepAll p k0 a(or_introl J))).
pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsMid & _).
pose proof(YKW b mid tx hp0 outer sources Dir0 SnapMid TsMid)as Directory.
pose proof(YayM b mid hp0 sources seed Y Rows0(proj1 SnapMid) (proj1(proj2 SnapMid))Ext Kept)as InitialRows.
pose proof(source_peers mid bs tx msg fence first bo buf dir owns(Ydu sources)Rt NamedSpan Before Hi
(fun p l S=>proj1(Inside p l S)))as GeometryMid.
assert(K88:88<=w2n(YE bs))by(unfold lo in L;change(w2n YF)with 2701132496 in L;lia).
pose proof(Yn _ _ _ _ _ _ SiteS(Yn _ _ _ _ _ _ Build TailS))as ToMid.
pose proof(Yg92 mid bs tx msg fence first owns sources Rt(Em Emp))as St.
assert(End:exists u Z,Yl final=Yl u /\
Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
Ydc u bs tx buf arr msg owns Z /\YhU u hp0 sources Z /\
Ylr u bs bo buf(Ydu sources) /\YTX u bs tx sources /\
YnL b bs bo arr tx buf lo u /\(forall a,YA tx 72 a ->memory u a=memory b a) /\
Ymn b u tx wanted /\Ykj mid u tx).
{ destruct(classic(exists v,YfM sources v))as[Used|NoneUsed].
2:{ destruct Directory as(Ts & Slot & Ready & Term).
destruct(YdAh mid hp0 outer sources(proj1 Ready)
(YaBL mid hp0 outer sources Ready Term))as(count & order & nodes & Count & _ & _ & Items).
assert(Zero:count=n2w 0).
{ destruct(N.eq_dec(w2n count)0)as[Z|NZ];[rewrite <-(n2w_w2n count),Z;reflexivity|].
destruct(Items(n2w 0)ltac:(change(w2n(n2w 0:word 64))with 0;lia))as(i & v & _ & _ & V).
exfalso;apply NoneUsed;exists v;exact V. }
subst count.
assert(Short:Yo5 mid).
{ exists tx,(Yv outer);exact(conj Ts(conj Slot(proj2 Count))). }
exists mid,Y;exact(conj(Empty Short)(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor)))
(conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj CarryMid(conj TxMid(conj(conj Dsc Keep)(YSI mid tx)))))))))). }
pose proof(Sites0 Used)as(WantedPl & (Lpl & _) & SiteMid).
pose proof(SiteMid mid TailS)as Sites.
destruct(Bind Used)as(ws0 & item & W0 & Data & EqExtra).
assert(CacheMid:Yabw mid mid bs pl msg seed).
{ refine(Yk0D b mid bs pl tx msg seed ws0 item(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))
TailS Lpl W0 Data(proj1 SnapMid)(proj1(proj2 SnapMid))(conj Dsc _)_).
2:{ intros p k0 a J;apply(KeepAll p k0 a);right;now rewrite EqExtra. }
pose proof(proj1(Words _ WantedPl))as Limit.
rewrite Yq in Limit by(pose proof(w2n_lt bs);lia).
intros a W;apply KeepN;right;split;[destruct W;lia|exact W]. }
assert(HdrMid:Ybx mid msg ->Yl6 mid msg).
{ destruct Rt as(hM & oM & fM & wM & _ & _ & _ & _ & TX & FM & _).
exact(YaDZ mid msg dir buf NamedSpan ltac:(lia)). }
assert(AtEnd:=Yjd4 input ctxt s0 k sys mid endTail b b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo returnTail lower hp0 outer sources lo D SysR ToMid U P BufKey
(conj(conj(ex_intro _ Y(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor)))(conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj HdrMid(conj(Yk1V mid mid bs pl msg seed Y CacheMid Ext)(conj CarryMid TxMid)))))))))Sep)(conj(conj Dsc Keep)(YSI mid tx)))
ltac:(lia)ArrFloor ltac:(unfold sourceBase;change(w2n YF)with 2701132496 in *;unfold lo in L;lia)ltac:(unfold lo in L;lia)ltac:(lia)BoFloor BOend Before Hi Align Words Directory K88 BO BoArr88 ArrBuf BsKey
(fun s0' X0 Here Live Ts Work Payload=>Sites s0' X0 Here ltac:(destruct Live as(((X1 & T1 & W1 & R1 & G1 & _ & _ & _ & ((P1 & _) & _)) & S1) & O1 & N1);exact(conj(conj(ex_intro _ X1(conj T1(conj W1(conj R1(conj G1 P1)))))S1)(conj O1 N1)))ltac:(destruct Live as(((x1 & _ & _ & _ & _ & _ & HM & _) & _) & _);exact(HM WarmMid))Ts Work Payload)
Eval ltac:(lia)).
destruct AtEnd as(((Z & Post & Work & RowsDone & GeoDone & StableDone & _ & _ & (CarryDone & TxDone)) & StableZ) & Obs & Snap).
exists endTail,Z;exact(conj Exit(conj Post(conj Work(conj RowsDone(conj GeoDone(conj StableDone(conj CarryDone(conj TxDone(conj Obs Snap))))))))). }
clear Exit Eval Clock endTail.
destruct End as(endTail & Z & Exit & Post & Work & RowsDone & GeoDone & StableDone & CarryDone & TxDone & Obs & Snap).
pose proof(Y3y endTail final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z Exit Post)as LF.
pose proof(proj1(Yd7 final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 LF)))as(hN & osN & fsN & wsN & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsN & _).
pose proof(YCo mid endTail final tx Exit Snap)as SnapN.
split;[exists Z;split;[exact LF|split;[exact(YRe endTail final hp0 sources Z Exit RowsDone)|split;[exact(YKW mid final tx hp0 outer sources Directory SnapN TsN)|exact(conj(YyA endTail final bs tx buf arr msg owns Z Exit Work)(conj(Ya0q endTail final bs tx sources Exit StableDone)(YUe endTail final bs bo buf _ Exit GeoDone)))]]]|split].
- destruct CarryDone as(P1 & R1 & W1 & B1);split;[exact(YKV endTail final bs tx buf arr Exit P1)|split;[exact(Ypa endTail final bs _ Exit R1)|split]].
+ intros y G Ly Ky;rewrite<-(W1 y G Ly Ky);exact(f_equal(fun z=>memory z y)Exit).
+ intros off FitOff;rewrite<-(B1 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)Exit).
- split;[|exact(YuP b endTail final tx wanted Obs(YF3 endTail final tx wanted Exit))].
intros a Ca;rewrite<-(TxDone a Ca);exact(f_equal(fun z=>memory z a)Exit).
Qed.
End QVV.

Module QaTi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import list.
Import Qar QaG QrX Qr3 QajG QMO Qaq.
Open Scope N_scope.

 
Lemma Ylf0 sources:
exists xs:list table_instance,List.NoDup(map Yv xs) /\
(forall r,List.In r xs ->List.In r sources /\Yas r=32) /\
forall v,YfM sources v ->YZy xs v.
Proof.
induction sources as[|r rs(xs & ND & Sub & Cover)].
- exists nil;split;[constructor|split;[intros r I;contradiction|intros v(q & I & _);contradiction]].
- destruct(classic(Yas r=32 /\~List.In(Yv r)(map Yv xs)))as[(W & NotIn)|Skip].
+ exists(r::xs);split;[constructor;assumption|split].
* intros q[<-|I];[split;[now left|exact W]|destruct(Sub q I);split;auto;now right].
* intros v(q & [<-|I] & E & B).
-- exists r;split;[now left|auto].
-- destruct(Cover v(ex_intro _ q(conj I(conj E B))))as(p & P & G).
exists p;split;[now right|exact G].
+ exists xs;split;[exact ND|split].
* intros q I;destruct(Sub q I);split;auto;now right.
* intros v(q & [<-|I] & E & B).
-- assert(InX:List.In(Yv r)(map Yv xs))by(apply NNPP;auto).
apply in_map_iff in InX as(p & Ep & Ip).
exists p;split;[exact Ip|split;[now rewrite Ep|exact(proj2(Sub p Ip))]].
-- apply Cover;exists q;auto.
Qed.

Lemma YgoM {F}(s:state 64 F)hp owns rows sources:
YcS s hp(fun b n=>owns b n \/Ydu sources b n)rows ->
List.NoDup(map Yv rows) ->
(forall r,List.In r sources ->Yas r=32 ->Ybb s hp r /\Yat owns r) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
exists xs,YcS s hp owns(rows++xs) /\List.NoDup(map Yv(rows++xs)) /\
(forall r,List.In r xs ->List.In r sources /\Yas r=32) /\
forall v,YfM sources v ->YZy xs v.
Proof.
intros(Ready & Peer)ND Good Pair.
destruct(Ylf0 sources)as(xs & NX & Sub & Cover).
assert(Cross:forall r q,List.In r rows ->List.In q xs ->Yat(YV q)r).
{ intros r q I J b n c k S T;refine(proj2(Ready r I)b n c k _ T).
right;exists q;exact(conj(proj1(Sub q J))(conj(proj2(Sub q J))S)). }
exists xs;split;[split|split;[|exact(conj Sub Cover)]].
- intros r I;apply in_app_or in I as[A|B].
+ split;[exact(proj1(Ready r A))|intros b n c k S;apply(proj2(Ready r A)b n c k(or_introl S))].
+ exact(Good r(proj1(Sub r B))(proj2(Sub r B))).
- intros r q I J E;apply in_app_or in I as[A|B];apply in_app_or in J as[C|D].
+ exact(Peer r q A C E).
+ exact(Cross r q A D).
+ exact(apart_sym _ _(Cross q r C B)).
+ exact(Pair q r(proj1(Sub q D))(proj1(Sub r B))(fun H=>E(eq_sym H))).
- rewrite map_app;apply NoDup_app;repeat split;try assumption.
intros addr I J;apply in_map_iff in I as(r & Er & Ir);apply in_map_iff in J as(q & Eq & Iq).
pose proof(Cross r q Ir Iq(Yv q)88(Yv r)88
(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as Dis.
unfold YS in Dis;rewrite Er,Eq in Dis;lia.
Qed.
End QaTi.

Module Qb4c.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

Import QtA Qeu QNj QPz QgA Qaz.

 
Lemma YiSu {F}(t:state 64 F)bs tx arr hp fresh:
YbT t tx ->List.Forall2(YaP t tx)tx_rows fresh ->
(forall r,List.In r fresh ->Ybb t hp r) ->
w2n(YE bs)<=w2n arr+128 ->w2n arr+128<=w2n tx ->
forall q,List.In q fresh ->Yat(YBh bs arr)q.
Proof.
intros Floor Tr Rd KeyArr ArrTx q Iq b n c k(-> & ->)Seg.
destruct(YajF _ _ _ q Tr Iq)as(spec & Ispec & ((_ & Slot) & _)).
pose proof(Floor spec(Yv q)Ispec Slot)as Above.
pose proof(Ytj t hp q c k(Rd q Iq)Seg)as Up.
left;unfold Yc5;lia.
Qed.
End Qb4c.

Module QMQ.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

Import QtA Qeu QNj QPz QgA Qaz.

Import QaTi QajG Qr3 QrX Qb4c QqW.

Lemma Yz6 {A B}(R:A->B->Prop)xs ys:
List.Forall2 R xs ys ->forall a,List.In a xs ->exists b,List.In b ys /\R a b.
Proof.
intros P;induction P;intros a I;[contradiction|].
destruct I as[<-|I];[exists y;split;[now left|assumption]|].
destruct(IHP a I)as(b & J & K);exists b;split;[now right|exact K].
Qed.

 
Theorem YdGt {F}(s:state 64 F)hp(owns:word 64->N->Prop)bs tx arr old fresh sources:
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
(forall r,List.In r old ->Yay s hp r) ->
YcS s hp(fun b n=>owns b n \/Ydu sources b n)(old++fresh) ->
List.NoDup(map Yv(old++fresh)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
owns bs 80 ->owns tx 72 ->YeL s bs arr ->YbT s tx ->
(forall r,List.In r sources ->Yas r=32 ->Ybb s hp r /\w2n tx+72<=w2n(Yv r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
(forall r,List.In r sources ->Yas r=32 ->Yat owns r) ->
exists others,Yhn s hp owns bs tx arr old others /\
forall v,YfM sources v ->YZy others v.
Proof.
intros H A Max Bs Ts Old Fresh R Group ND Bounds K L T OB OT Rows Fields Src Pair Away.
assert(Good:forall r,List.In r sources ->Yas r=32 ->Ybb s hp r /\Yat owns r).
{ intros r I W;exact(conj(proj1(Src r I W))(Away r I W)). }
destruct(YgoM s hp owns(old++fresh)sources Group ND Good Pair)
as(xs & All & Unique & Sub & Cover).
exists(fresh++xs);split.
2:{ intros v V;destruct(Cover v V)as(q & J & Rest);exists q;split;[apply in_or_app;now right|exact Rest]. }
unfold Yhn;rewrite !app_assoc.
split;[exact H|split;[exact A|split;[exact Max|split;[exact Bs|split;[exact Ts|split;[exact Old|split]]]]]].
- intros spec I;destruct(Yz6 _ _ _ Fresh spec I)as(q & J & Rq).
exists q;split;[apply in_or_app;now left|exact Rq].
- split;[exact R|split;[exact All|split;[exact Unique|split]]].
+ intros q I;apply in_app_or in I as[J|X].
* apply in_app_or in J as[O|N].
-- intros b n c k(-> & ->)S;exact(Rows hp old Old R q O c k S).
-- exact(YiSu s bs tx arr hp fresh Fields Fresh
(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))ltac:(lia)T q N).
* destruct(Sub q X)as(I & W);destruct(Src q I W)as(Ready & Floor).
intros b n c k(-> & ->)S;pose proof(Ytj s hp q c k Ready S).
left;unfold Yc5;lia.
+ destruct(Bounds tx 72 OT)as(_ & _ & End). split;[exact Bounds|split;[exact K|split;[exact L|split;[lia|exact(conj OB OT)]]]].
Qed.

Theorem YjFN {F}(s:state 64 F)hp(owns:word 64->N->Prop)bs tx arr old fresh sources:
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
(forall r,List.In r old ->Yay s hp r) ->
YcS s hp(fun b n=>owns b n \/Ydu sources b n)(old++fresh) ->
List.NoDup(map Yv(old++fresh)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
owns bs 80 ->owns tx 72 ->YeL s bs arr ->YbT s tx ->
(forall r,List.In r sources ->Yas r=32 ->Ybb s hp r /\w2n tx+72<=w2n(Yv r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
(forall b n,owns b n ->w2n b+n<=w2n tx+72) ->
exists others,Yhn s hp owns bs tx arr old others /\
forall v,YfM sources v ->YZy others v.
Proof.
intros H A Max Bs Ts Old Fresh R Group ND Bounds K L T OB OT Rows Fields Src Pair Low.
refine(YdGt s hp owns bs tx arr old fresh sources H A Max Bs Ts Old Fresh R Group ND Bounds K L T OB OT Rows Fields Src Pair _).
intros r I W b n c k Owned Seg;specialize(Low b n Owned).
destruct(Src r I W)as(Ready & Floor).
pose proof(Ytj s hp r c k Ready Seg);left;lia.
Qed.
End QMQ.

Module QbKD.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtA Qbng Qbdl Qa4b QajG Qay3.
Import QapD Qapc Q0O QUh QtH Qs5 Qfo QbD Qasw QaoN QFe.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Import Qac4 Qa4c QlE QnD QbH.

Import QbjF.
Import Qatu QaiB Qr3 Qd0 Qea QajU.

 
Lemma YclR {F}(s:state 64 F)hp r bits(P:word 64->Prop):
Yay s hp r ->Yd5 s(Yv r) ->
YgQ s(Yv r)bits P /\YCd s r.
Proof.
intros(_ & _ & _ & Cont)Empty;split;[|left;exact Empty].
destruct Cont as(_ & _ & _ & _ & _ & [(Lay & Hd & _)|(pos & next & RR & Nx & _)]).
- destruct Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Ns & _ & _).
destruct(Hd 64(n2w 1)(or_intror(or_introl eq_refl)))as(D & G).
exists(array_nodes(table_arrays_at r)),(n2w 1);split;[exact Ns|split;[exact(conj D G)|]].
intros i v L;change(w2n(n2w 1:word 64))with 1 in L;lia.
- exfalso;destruct RR as(_ & root & live & tag & Index & Live).
destruct Index as((_ & _ & _ & _ & _ & _ & (_ & Root) & Tree & _) & _).
pose proof(Live root(proj1(proj2 Tree)))as(Pos & _).
unfold Yd5 in Empty;rewrite Root in Empty;injection Empty as E;subst root.
change(w2n(n2w 0:word 64))with 0 in Pos;lia.
Qed.

Theorem YjFE {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret:
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
reached(Yh guestFn_merge_tx_into_block)x Yv7 y ->
Yhn y h owns bs ts arr old others ->YSx y h old others Src bs ts bw ow ->
evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->
exists h' old' others' Src' bw' ow',Yhn z h' owns bs ts arr old' others' /\Yj z bs 32=panSem.Word bw' /\
YgQ z bw'(n2w 20*n2w 8)%w(fun v=>YJw z h' others' v /\~Src' v /\v<>ow') /\
(forall r,List.In r old' ->Yv r=bw' ->YCd z r).
Proof.
intros M At Ry Ty(Cb & Co & SrcP & Own & Iv & Lnk)Run.
pose proof(YN _ _(proj1 M)_ _ At)as Cx.
destruct storage_declarations as(_ & Eo & Eb).
destruct(Yfa3 _ x y z(YRl owns bs ts arr)ret Cx Ry)
as(o & b & w & Fw & h' & o' & ot & Src' & bw' & ow' & Tw & _ & Cbw & _ & _ & _ & Ownw & _ & Lnkw);[|exact Run|].
- intros o b Ro Rb.
destruct(load_word y _ o ltac:(rewrite <-Eo;exact Ro))as(ow2 & ->).
destruct(load_word y _ b ltac:(rewrite <-Eb;exact Rb))as(bw2 & ->).
pose proof Ty as(_ & _ & _ & Gb & Gt & _).
pose proof(YbQL y _ bs bw2 Gb ltac:(rewrite <-Eb;exact Rb))as Cb2.
pose proof(YbQL y _ ts ow2 Gt ltac:(rewrite <-Eo;exact Ro))as Co2.
rewrite Cb in Cb2;injection Cb2 as <-;rewrite Co in Co2;injection Co2 as <-.
split.
+ exists y;split;[reflexivity|].
exists h,old,others,Src,bw,ow;exact(conj Ty(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk)))))))).
+ intros s t r Rs Lo Lb E N Inv.
refine(YlEF _ x owns bs ts arr _ _ Cx _ s t r Rs Lo Lb E N Inv).
intros u v r' flag key src Ru.
exact(Yjyu initial owns bs ts arr _ _ M(miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(Yn _ _ _ _ _ _ At Ru)).
- destruct(YamY w z Fw)as(Dz & Mz).
assert(Bz:be z=be w)by exact(eq_sym(f_equal(@be 64 F)Fw)).
pose proof Tw as(_ & _ & _ & _ & _ & _ & _ & ReadyW & _).
exists h',o',ot,Src',bw',ow';split;[exact(Yapx w z h' owns bs ts arr o' ot Fw Tw)|split].
{ unfold Yj;rewrite Mz;exact Cbw. }
split.
{ apply(YUR z _ _(fun v=>YJw w h' ot v /\~Src' v /\v<>ow'));[|exact(YgxT w z _ _ _ Dz Mz Ownw)].
intros v((q & Iq & Aq & Bq & Rq) & NS & NO);split;[|split;[exact NS|exact NO]].
exists q;exact(conj Iq(conj Aq(conj Bq(ready_frame w z h' q(eq_sym Fw)Rq)))). }
intros r Ir Ar;apply(YXY w z h' r(ReadyW r Ir)(Lnkw r Ir Ar)Dz Bz).
intros c n a _ _;exact(Mz a).
Qed.

Theorem YjFD {F}(initial x y:state 64 F)hp owns bs ts arr old others Src bw ow:
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
follows_route YaNZ(Yh guestFn_merge_tx_into_block)x Yv7 y ->
Yhn x hp owns bs ts arr old others ->YSx x hp old others Src bs ts bw ow ->
forall z ret,evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->
exists h' old' others' Src' bw' ow',Yhn z h' owns bs ts arr old' others' /\Yj z bs 32=panSem.Word bw' /\
YgQ z bw'(n2w 20*n2w 8)%w(fun v=>YJw z h' others' v /\~Src' v /\v<>ow') /\
(forall r,List.In r old' ->Yv r=bw' ->YCd z r).
Proof.
intros M At Route T0 F0 z ret Run.
pose proof At as At0;pose proof(Yd3 _ _ _ _ _ Route)as Ry.
rewrite installed_union_order in At,Route;cbn[fold_right Y3c]in At,Route.
destruct Route as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & q3 & u3 & D3 & E3 & q4 & u4 & D4 & E4 & q5 & u5 & D5 & E5 & Q & <-).
cbn[descend]in D1;injection D1 as <-.
destruct(YKj initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1 & R1).
destruct(Yael initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)Src bw ow
M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 R1)as(h1 & o1 & L1 & T1 & F1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as <-.
destruct(YKj initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2 & R2).
destruct(Yael initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)Src bw ow
M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 R2)as(h2 & o2 & L2 & T2 & F2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as <-.
destruct(YKj initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3 & R3).
destruct(Yael initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)Src bw ow
M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 R3)as(h3 & o3 & L3 & T3 & F3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as <-.
destruct(YKj initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4 & R4).
destruct(Yael initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)Src bw ow
M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 R4)as(h4 & o4 & L4 & T4 & F4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as <-.
destruct(YKj initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5 & R5).
destruct(Yael initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)Src bw ow
M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 R5)as(h5 & o5 & L5 & T5 & F5).
exact(YjFE initial x u5 z h5 owns bs ts arr o5 others Src bw ow ret M At0 Ry T5 F5 Run).
Qed.

 
End QbKD.

Module Qb4d.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

Import QtA Qeu QNj QPz QgA Qaz.

Import QaTi QajG Qr3 QrX Qb4c QqW.

Import QMQ Qatu QbKD QtB Qayq QcD.

 
Theorem YeI8 {F}(s:state 64 F)hp owns bs tx arr old others hp0 outer sources:
Yhn s hp owns bs tx arr old others ->
Yia s tx hp0 outer sources ->
(forall v,YfM sources v ->YZy others v) ->
(forall bw,Yj s bs 32=panSem.Word bw ->Yd5 s bw) ->
exists bw,YSx s hp old others(YfM sources)bs tx bw(Yv outer).
Proof.
intros(_ & _ & _ & _ & _ & Old & Fresh & Ready & _ & ND & _)
(_ & (_ & Slot) & R & Terminals)Members Empty.
destruct(Yz6 _ _ _ Old(Build_record_table 32 20 24 32)
ltac:(cbn;tauto))as(br & InB & (_ & B) & _).
change(Yj s bs 32=panSem.Word(Yv br))in B.
destruct(Fresh(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(tr & InT & (_ & T) & Width & _).
change(Yj s tx 32=panSem.Word(Yv tr))in T.
change(Yas tr=20)in Width.
rewrite Slot in T;injection T as E.
exists(Yv br);split;[exact B|split;[exact Slot|split]].
- intros v V;pose proof(Members v V)as M;split;[exact M|].
destruct M as(q & I & Addr & W);intro Eq.
assert(Same:q=tr)by(exact(Yctl _ q tr ND(in_or_app _ _ _(or_intror I))
(in_or_app _ _ _(or_intror InT))(eq_trans Addr(eq_trans Eq E)))).
subst q;lia.
- split.
+ exact(proj1(YclR s hp br _ _(Ready br InB)(Empty _ B))).
+ split.
* exact(YdAh s hp0 outer sources(proj1 R)
(YaBL s hp0 outer sources R Terminals)).
* intros r I Eq;left;rewrite Eq;exact(Empty _ B).
Qed.
End Qb4d.

Module QbDy.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qaf QJ Qbw QbU QaL QaU Qo2 Qcg QbJ Qaa.

Import Qac QdF.
Import QtA QoG QaZ Qap Qav.

Lemma YbKb {F}(x z:state 64 F)ret:
evaluate(Yh guestFn_merge_tx_into_block,x)=(Some(panSem.Return ret),z) ->
exists y,follows_route YaNZ(Yh guestFn_merge_tx_into_block)x Yv7 y /\
evaluate(Yv7,y)=(Some(panSem.Return ret),z).
Proof.
rewrite installed_union_order;cbn[fold_right Y3c];intro Run.
destruct(Ydl _ _ _ _ _(YlT(YAH 24)eq_refl)Run)as(u1 & U1 & R1).
destruct(Ydl _ _ _ _ _(YlT(YAH 8)eq_refl)R1)as(u2 & U2 & R2).
destruct(Ydl _ _ _ _ _(YlT(YAH 40)eq_refl)R2)as(u3 & U3 & R3).
destruct(Ydl _ _ _ _ _(YlT(YAH 16)eq_refl)R3)as(u4 & U4 & R4).
destruct(Ydl _ _ _ _ _(YlT(YAH 48)eq_refl)R4)as(u5 & U5 & R5).
exists u5;split;[|exact R5].
cbn[YaNZ follows_route].
eexists;exists u1;split;[reflexivity|split;[apply seq_right_run;exact U1|]].
eexists;exists u2;split;[reflexivity|split;[apply seq_right_run;exact U2|]].
eexists;exists u3;split;[reflexivity|split;[apply seq_right_run;exact U3|]].
eexists;exists u4;split;[reflexivity|split;[apply seq_right_run;exact U4|]].
eexists;exists u5;split;[reflexivity|split;[apply seq_right_run;exact U5|split;reflexivity]].
Qed.
End QbDy.

Module QbYN.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

Import QtA Qi4.

 
Lemma Yfev {F}(s:state 64 F)hp owns bs tx arr old others:
Yhn s hp owns bs tx arr old others ->
Yhn s hp(fun b k=>owns b k \/YBh bs arr b k)bs tx arr old others.
Proof.
intros(H & A & Max & B & T & O & R & Strong & (G & Peer) & ND & Apart & Bounds & L & K & U & Bs & Tx).
split;[exact H|split;[exact A|split;[exact Max|split;[exact B|split;[exact T|split;[exact O|split;[exact R|split;[exact Strong|split]]]]]]]].
- split;[|exact Peer];intros r I;split;[exact(proj1(G r I))|].
intros b n c k[Owned|Gap];[exact(proj2(G r I)b n c k Owned)|exact(Apart r I b n c k Gap)].
- split;[exact ND|split;[exact Apart|split]].
+ intros b n[Owned|(-> & ->)];[exact(Bounds b n Owned)|unfold Yc5;lia].
+ exact(conj L(conj K(conj U(conj(or_introl Bs)(or_introl Tx))))).
Qed.

Import Qatu.
Theorem YdcQ {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec:
mapped initial ->reached QG.entry_call initial(YAH off)s ->
List.In bspec(block_rows++[YaC]) ->record_offset bspec=off ->
List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->
Yhn s hp owns bs ts arr old others ->evaluate(YAH off,s)=(None,t) ->
Yb0 owns s t.
Proof.
intros M At Ib Ob It Ot Wd Top Run.
destruct(YcDS initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd Top Run)
as(h & pre & dst & post & a & _ & _ & _ & _ & Keep & _).
intros b n x O C;exact(Keep b n x(or_introl O)C).
Qed.

Theorem Yhim {F}(initial x y:state 64 F)hp owns bs ts arr old others:
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
follows_route YaNZ(Yh guestFn_merge_tx_into_block)x Yv7 y ->
Yhn x hp owns bs ts arr old others ->
Yb0 owns x y.
Proof.
intros M At Route T0.
rewrite installed_union_order in At,Route;cbn[fold_right Y3c]in At,Route.
destruct Route as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & q3 & u3 & D3 & E3 & q4 & u4 & D4 & E4 & q5 & u5 & D5 & E5 & Q & <-).
cbn[descend]in D1;injection D1 as <-.
destruct(YKj initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1 & R1).
pose proof(YdcQ initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)
M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T0 R1)as K1.
destruct(Ybav initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)
M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T0 R1)as(h1 & o1 & L1 & T1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as <-.
destruct(YKj initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2 & R2).
pose proof(YdcQ initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)
M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T1 R2)as K2.
destruct(Ybav initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)
M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T1 R2)as(h2 & o2 & L2 & T2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as <-.
destruct(YKj initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3 & R3).
pose proof(YdcQ initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)
M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T2 R3)as K3.
destruct(Ybav initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)
M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T2 R3)as(h3 & o3 & L3 & T3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as <-.
destruct(YKj initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4 & R4).
pose proof(YdcQ initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)
M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T3 R4)as K4.
destruct(Ybav initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)
M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T3 R4)as(h4 & o4 & L4 & T4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as <-.
destruct(YKj initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5 & R5).
pose proof(YdcQ initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)
M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T4 R5)as K5.
destruct(Ybav initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)
M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T4 R5)as(h5 & o5 & L5 & T5).
intros b n a O Cw;rewrite(K5 b n a O Cw),(K4 b n a O Cw),(K3 b n a O Cw),(K2 b n a O Cw);exact(K1 b n a O Cw).
Qed.
End QbYN.

Module QbPj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9 QY.
Import lemmas.
Import Qay3 Qbdl Qa4b.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QlE Qmx QfJ QBA Qds.
Import QnD QaBw QcD.
Import Qazi QAH QapD Qapc Qfo Qei Qcv Qac Qs5 QtA.
Import QajG Qi4.
Theorem Yfgl {F}(root:prog 64)(start:state 64 F)owns bs ts arr o b:
code start=Yi ->
(forall u v r flag key src,reached root start YKE u ->
FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->
FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->
evaluate(YKE,u)=(r,v) ->YWf r ->
YaEP owns bs ts arr o b key src(Yl u) ->YRl owns bs ts arr o b(Yl v) /\Yb0 owns(Yl u)(Yl v)) ->
forall s t r,reached root start storage_body s ->
FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->
evaluate(storage_body,s)=(r,t) ->YWf r ->
YRl owns bs ts arr o b(Yl s) ->YRl owns bs ts arr o b(Yl t) /\Yb0 owns(Yl s)(Yl t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv.
rewrite storage_body_iteration in R,E.
pose proof(YN _ _ C0 _ _ R)as C.
unfold YX2 in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as <- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as <- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(Ycsx s pc ls sh C Entry)as(-> & aw & idx & Ho & Lt & Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as <- <-;exact(False_ind _ N)].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(YaPr,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as <- <-.
set(en:=set_locals ls(dec_clock s))in *.
assert(Same:Yl u0=Yl en)
by exact(YBX(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))
_ Qa4b.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in *.
assert(Fu:Yl u=Yl s)by(change(Yl u0=Yl s);rewrite Same;reflexivity).
assert(Ru:reached root start YaPr u)
by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',Yl z'=Yl u ->YRl owns bs ts arr o b(Yl z')).
{ intros z' Fz;apply(Yfgk _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
destruct(Yfdz u z r' Tail N)as[Fz|(w & r1 & z1 & G & Nz & Arm1 & N1 & Fz)];
[split;[exact(Back z Fz)|change(Yb0 owns(Yl s)(Yl z));rewrite Fz,Fu;unfold Yb0;intros;reflexivity]|].
destruct Inv as(x0 & Fx & h & old & others & Src & bw & ow & Tx & Eb & Cb & Eo & Co & SrcP & Ov & Iv & Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(YamY x0 en(eq_trans Fx eq_refl))as(Dm & Mm).
destruct(YbAv x0 h owns bs ts arr old others ow Tx Co)as(q & _ & Aq & Rq).
destruct(Yb73 x0 h q Rq)as(keys & stride & K & S);rewrite Aq in K,S.
assert(Ien:Y72 en ow Src)by exact(Ycp6 x0 en ow Src Dm Mm Iv).
destruct(YcUU en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)
as[->|(key & src & -> & Psrc & Krow)].
- exfalso;apply Nz;cbn[YaW9 eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as <-;reflexivity.
- assert(Rg:reached root start YKE u).
{ assert(Hb:bool_decide(w=n2w 0)=false)
by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _))
(branch_run _ YKE panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)
by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(YRl owns bs ts arr o b(Yl z) /\Yb0 owns(Yl s)(Yl z));rewrite Fz,<-Fu.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |
exact Qa4b.one_nonzero|exact Arm1|exact N1|].
+ cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ destruct(YamY en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx & Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yc7i en x0 _ _ Dx Mx Krow)].
Qed.
End QbPj.

Module Qbxh.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QtA Qbng Qbdl Qa4b QajG Qay3.
Import QapD Qapc Q0O QUh QtH Qs5 Qfo QbD Qasw QaoN QFe.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Import Qac4 Qa4c QlE QnD QbH.

Import QbjF.

Import Qatu QbYN QbPj Qi4.
Definition YdGk {F}(z:state 64 F)owns bs ts arr :=
exists w h old others,Yl w=Yl z /\Yhn w h owns bs ts arr old others.

Theorem YjFU {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret:
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
reached(Yh guestFn_merge_tx_into_block)x Yv7 y ->
Yhn y h owns bs ts arr old others ->YSx y h old others Src bs ts bw ow ->
evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->YeL z bs arr /\Yb0 owns y z /\YdGk z owns bs ts arr.
Proof.
intros M At Ry Ty(Cb & Co & SrcP & Own & Iv & Lnk)Run.
pose proof(YN _ _(proj1 M)_ _ At)as Cx.
destruct storage_declarations as(_ & Eo & Eb).
destruct(Yfa3 _ x y z(fun o b st=>YRl owns bs ts arr o b st /\Yb0 owns y st)ret Cx Ry)
as(o & b & (w & Fw & h' & o' & ot & Src' & bw' & ow' & Tw & _) & Kept);[|exact Run|].
- intros o b Ro Rb.
destruct(load_word y _ o ltac:(rewrite <-Eo;exact Ro))as(ow2 & ->).
destruct(load_word y _ b ltac:(rewrite <-Eb;exact Rb))as(bw2 & ->).
pose proof Ty as(_ & _ & _ & Gb & Gt & _).
pose proof(YbQL y _ bs bw2 Gb ltac:(rewrite <-Eb;exact Rb))as Cb2.
pose proof(YbQL y _ ts ow2 Gt ltac:(rewrite <-Eo;exact Ro))as Co2.
rewrite Cb in Cb2;injection Cb2 as <-;rewrite Co in Co2;injection Co2 as <-.
split.
+ split;[|unfold Yb0;intros;reflexivity]. exists y;split;[reflexivity|].
exists h,old,others,Src,bw,ow;exact(conj Ty(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk)))))))).
+ intros s t r Rs Lo Lb E N(Inv & Prior).
destruct(Yfgl _ x owns bs ts arr(ValWord ow) (ValWord bw)Cx
(fun u v r' flag key src Ru=>YcW1 initial owns bs ts arr _ _ M(miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(Yn _ _ _ _ _ _ At Ru))
s t r Rs Lo Lb E N Inv)as(Next & Step).
split;[exact Next|intros p k a O C;exact(eq_trans(Step p k a O C)(Prior p k a O C))].
- split;[|split;[exact Kept|exists w,h',o',ot;exact(conj Fw Tw)]]. apply(Ypa w z bs _(eq_sym Fw)).
exact(Yhil w h' owns bs ts arr o' ot Tw).
Qed.

Import QKU.
Theorem YdGu {F}(initial x y:state 64 F)hp owns bs ts arr old others Src bw ow:
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
follows_route YaNZ(Yh guestFn_merge_tx_into_block)x Yv7 y ->
Yhn x hp owns bs ts arr old others ->YSx x hp old others Src bs ts bw ow ->
forall z ret,evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->YeL z bs arr /\Yb0 owns x z /\
YdGk z owns bs ts arr /\((forall v,~Src v) ->Yo5 y).
Proof.
intros M At Route T0 F0 z ret Run.
pose proof(Yhim initial x y hp owns bs ts arr old others M At Route T0)as Early.
pose proof At as At0;pose proof(Yd3 _ _ _ _ _ Route)as Ry.
rewrite installed_union_order in At,Route;cbn[fold_right Y3c]in At,Route.
destruct Route as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & q3 & u3 & D3 & E3 & q4 & u4 & D4 & E4 & q5 & u5 & D5 & E5 & Q & <-).
cbn[descend]in D1;injection D1 as <-.
destruct(YKj initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1 & R1).
destruct(Yael initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)Src bw ow
M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 R1)as(h1 & o1 & L1 & T1 & F1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as <-.
destruct(YKj initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2 & R2).
destruct(Yael initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)Src bw ow
M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 R2)as(h2 & o2 & L2 & T2 & F2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as <-.
destruct(YKj initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3 & R3).
destruct(Yael initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)Src bw ow
M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 R3)as(h3 & o3 & L3 & T3 & F3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as <-.
destruct(YKj initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4 & R4).
destruct(Yael initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)Src bw ow
M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 R4)as(h4 & o4 & L4 & T4 & F4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as <-.
destruct(YKj initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5 & R5).
destruct(Yael initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)Src bw ow
M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 R5)as(h5 & o5 & L5 & T5 & F5).
destruct(YjFU initial x u5 z h5 owns bs ts arr o5 others Src bw ow ret M At0 Ry T5 F5 Run)as(Rows & Late & Last).
split;[exact Rows|split;[intros p k a O C;exact(eq_trans(Late p k a O C)(Early p k a O C))|]].
split;[exact Last|].
intros NoneUsed.
destruct T5 as(_ & _ & _ & _ & Ts & _ & Fresh & _).
destruct(Fresh(Build_record_table 32 20 24 8)ltac:(cbn[tx_rows List.In];tauto))as(q & _ & (Dom & Ptr) & _).
destruct F5 as(_ & Slot & _ & _ & (count & order & nodes & Count & _ & _ & Items) & _).
assert(Zero:count=n2w 0).
{ destruct(N.eq_dec(w2n count)0)as[Z|NZ];[rewrite <-(n2w_w2n count),Z;reflexivity|].
destruct(Items(n2w 0)ltac:(change(w2n(n2w 0:word 64))with 0;lia))as(i & v & _ & _ & V).
exfalso;exact(NoneUsed v V). }
subst count;exists ts,ow;exact(conj Ts(conj(conj Dom Slot)(proj2 Count))).
Qed.

Theorem YjFT {F}(initial x y:state 64 F)hp owns bs ts arr old others Src bw ow:
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
follows_route YaNZ(Yh guestFn_merge_tx_into_block)x Yv7 y ->
Yhn x hp owns bs ts arr old others ->YSx x hp old others Src bs ts bw ow ->
forall z ret,evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->YeL z bs arr /\Yb0 owns x z /\
((forall v,~Src v) ->Yo5 y).
Proof.
intros M At Route T0 F0 z ret Run.
destruct(YdGu initial x y hp owns bs ts arr old others Src bw ow M At Route T0 F0 z ret Run)as(Rows & Kept & _ & Empty).
exact(conj Rows(conj Kept Empty)).
Qed.
End Qbxh.

Module Qc3X.
Import QKU.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

Import QtA Qeu QNj QPz QgA Qaz.

Import QaTi QajG Qr3 QrX Qb4c QqW.

Import QMQ Qatu QbKD QtB Qayq QcD.

Import Qb4d QbDy QaR QEb QwS Qix Qk2 Qad.

Definition merge_records(bs tx b:word 64)(n:N):=(b=bs /\n=80) \/ (b=tx /\n=72).

Import QazM Qyv QsV Qzi Qagz QbW Qa4.
Import QbYN Qbxh Qi4.
Theorem YjFC {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp0 outer sources X:
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X s dir packet) ->
Ydc s bs tx buf arr msg owns X ->
YTX s bs tx sources ->
Ylr s bs bo buf(Ydu sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YeL s bs arr ->YbT s tx ->
Yia s tx hp0 outer sources ->YhU s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
(forall bw,Yj s bs 32=panSem.Word bw ->Yd5 s bw) ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
YeL z bs arr /\Yb0(YBh bs arr)s z /\
exists y,follows_route YaNZ(Yh guestFn_merge_tx_into_block)s Yv7 y /\
evaluate(Yv7,y)=(Some(panSem.Return ret),z) /\(sources=nil ->Yo5 y).
Proof.
intros M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run.
destruct(YTm s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)
as(origin & registry & reg & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & Name & Size & (Live & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End & _ & ReadApart & _).
destruct Reg as((hp & old & fresh & warm & H & A & Max & BL & _ & _ & _ & _ & Bs & Ts & Old & Fresh & _ & Group & ND & Bounds)
& top & parts & records & zones & os & fs & ix & Pt & _ & Os & _ & Gr & Strong & _).
assert(Eh:hpt=hp)by(unfold Yo in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold Yo in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(Yr0 s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->Yay s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
assert(Inc:forall b k,merge_records bs tx b k ->owns b k).
{ intros b k[(-> & ->)|(-> & ->)];assumption. }
assert(Avoid:forall r,List.In r(old++fresh) ->Yat(Ydu sources)r).
{ destruct(List.Forall2_app_inv_l _ _ Old)as(o1 & o2 & B1 & B2 & ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst;inversion Bnil;subst.
assert(Er:r'=row).
{ apply(Ya6 s hp hp r' row(proj1(proj1 Group r' ltac:(apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity)))(YaO s hp row ReadyRow)).
destruct Br as((_ & S1) & _);destruct SlotRow as(_ & S2);change(Yj s bs 72=panSem.Word(Yv r'))in S1;rewrite S1 in S2;now injection S2. }
subst r'.
assert(R1:forall r,List.In r(o1++fresh) ->Ybb s hp r).
{ intros r I;refine(proj1(proj1 Group r _));apply in_or_app;left;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right]. }
pose proof(Ye9X s bs tx sources hp o1 fresh St B1 Fresh R1)as Gap.
intros r I;apply in_app_or in I as[J|J];[apply in_app_or in J as[J|[<-|[]]]|].
- exact(Gap r(in_or_app _ _ _(or_introl J))).
- exact ReadApart.
- exact(Gap r(in_or_app _ _ _(or_intror J))). }
assert(Sub:YcS s hp(fun b k=>merge_records bs tx b k \/Ydu sources b k)(old++fresh)).
{ split.
- intros r I;destruct(proj1 Group r(in_or_app _ _ _(or_introl I)))as(G & Apart).
split;[exact G|intros b k c l[O|S];[exact(Apart b k c l(Inc b k O))|exact(Avoid r I b k c l S)]].
- intros r q I J;exact(proj2 Group r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
assert(U:List.NoDup(map Yv(old++fresh))).
{ rewrite map_app in ND;exact(proj1(YNg _ _ ND)). }
assert(Src:forall r,List.In r sources ->Yas r=32 ->Ybb s hp r /\w2n tx+72<=w2n(Yv r)).
{ intros r I W;split;[|exact(Floor r I)].
destruct(proj1(R r I W))as(B & Key & Str & Cont).
split;[exact B|split;[exact Key|split;[exact Str|]]].
destruct Cont as(Min & Ak & An & Ao & _ & Shape).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[|exact Shape]]]]].
exact(proj1(proj2(proj2(End _ _(ex_intro _ r(conj I(conj W(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))))))). }
assert(Low:forall b k,merge_records bs tx b k ->w2n b+k<=w2n tx+72).
{ intros b k[(-> & ->)|(-> & ->)];lia. }
destruct(YjFN s hp(merge_records bs tx)bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U
(fun b k O=>Bounds b k(Inc b k O))K L T(or_introl(conj eq_refl eq_refl))(or_intror(conj eq_refl eq_refl))
Rows Fields Src Pair Low)as(others & Top & Cover).
destruct(YeI8 s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw & Seed).
destruct(YbKb s z ret Run)as(y & Route & Tail).
destruct(YjFT initial s y hp _ bs tx arr old others _ bw _ M At Route
(Yfev s hp _ bs tx arr old others Top)Seed z ret Tail)as(EndRows & Words & Zero).
split;[exact EndRows|split;[intros b k a G C;exact(Words b k a(or_intror G)C)|]].
exists y;split;[exact Route|split;[exact Tail|]].
intros Nil;apply Zero;rewrite Nil;intros v(r & I & _);contradiction.
Qed.
End Qc3X.

Module Qc3Y.
Import QKU.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QpZ Qmb QamY Qn7 QNF Qb7 Qn0 Qaq Qar QY Qad QJ Qaf QQ Qab Qaa Qai Qam QL1 Qb0 Qac Qae QWl QiK.
Import QJO Qdm Qe3 Qb2 Qly Qaz Qfd QgA Qa8 Q67 QN QT.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 QaZ Qlz Qc0 Qwk QG Qbu QaN Qav Qbs Qey.
Import finite_map.
Import string.
Import mlstring.
Import QJe QaW Qbg Qau Qaj.
Import QSO Qly Qa4 Qh6.
Import QzP QbJ Qn7 Qcg.
Import Qag Qcv QPD.
Import QqW Qcb QbW QbT Qaq Qa9 Qbb Qaz QaI Qae QZ QaO Qar QamY QgA QU QJ Qav Qei Qfo QdF.
Import alignment.
Import QaBk Q8e QUb QaG.
Import Qbe QPD QqW.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ.
Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT.
Import QlW QlX.
Import QY QaI.

Import Qbs Qh3 QaY.
Import Qnd Qaq QbT Qs5.
Import QtH.
Import QXM QXj QaYz Qls Qi5 Qgt Qjd Qak Qdu.
Import QWV.
Import QaZ1 QoG Qbm QzJ QJl QaT Qah Qba Qc8 QaBk Qbx Qa4 Qar Qbb QaO QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).

Import QtA Qeu QNj QPz QgA Qaz.

Import QaTi QajG Qr3 QrX Qb4c QqW.

Import QMQ Qatu QbKD QtB Qayq QcD.

Import Qb4d QbDy QaR QEb QwS Qix Qk2 Qad.

Import QazM Qyv QsV Qzi Qagz QbW Qa4 Qc3X QalG QwY Qvu QbC Qac QaA QZ Qas QGa.

 
Import Qi4.
Theorem YhRe(initial b next en z t:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)en ->
Yl en=Yl next ->evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->
Yl t=Yl z ->
(exists Z,Ykf next bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z /\
YhU next hp0 sources Z /\Yia next tx hp0 outer sources /\
Ydc next bs tx buf arr msg owns Z /\YTX next bs tx sources /\
Ylr next bs bo buf(Ydu sources)) ->
YnL b bs bo arr tx buf lo next ->
(forall a,YA tx 72 a ->memory next a=memory b a) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YbT b tx ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
(forall bw,Yj next bs 32=panSem.Word bw ->Yd5 next bw) ->
YeL t bs arr /\Yb0(YBh bs arr)next t /\
exists y,follows_route YaNZ(Yh guestFn_merge_tx_into_block)en Yv7 y /\
evaluate(Yv7,y)=(Some(panSem.Return ret),z) /\(sources=nil ->Yo5 y).
Proof.
intros owns M At E Run Exit(X & Loop & R & D & W & St & Peer) (_ & Rows & _)Tx Order Front Low Before Fit K L T Fields Floor Pair Empty.
pose proof(Y3y next en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp & os & fs & ws & _ & _ & _ & _ & TF & _ & _ & _ & _ & Ts & _).
assert(FieldsE:YbT en tx).
{ apply(Yhg b en tx Fields).
intros spec I;pose proof(YBv spec I).
transitivity(Yj next tx(record_offset spec));[exact(f_equal(fun x=>Yj x tx(record_offset spec))E)|].
unfold Yj;apply Tx;unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,Yj en bs 32=panSem.Word bw ->Yd5 en bw).
{ change(forall bw,Yj(Yl en)bs 32=panSem.Word bw ->Yd5(Yl en)bw);now rewrite E. }
destruct(YjFC initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns hp0 outer sources X
M At(proj1 En) (YyA next en bs tx buf arr msg owns X E W)
(Ya0q next en bs tx sources E St)(YUe next en bs bo buf _ E Peer)
Order Front Low Before Fit OB OT K L T(Ypa next en bs _ E Rows)FieldsE
(YKW next en tx hp0 outer sources D(YCo next next en tx E(YSI next tx))Ts)
(YRe next en hp0 sources X E R)Floor Pair EmptyEn Run)as(Final & Words & Route).
split;[exact(Ypa z t bs _ Exit Final)|split;[|exact Route]].
intros base len a G C.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Words base len a G C)(f_equal(fun x=>memory x a)E))).
Qed.
End Qc3Y.

Module QaPm.
Import QbpN QfR.
Import Qbuh Qn8 Quz QZ Qi4.
Import QbnA Q6F.
Import QapK Qew QU.
Import QE4 QRO QlT.
Import Qc3O Qix Qbz4 Qaro QbH.
Import QsV.
Import QWn.
Import Qawp Q4N Q8q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaAA QaPk Qaz4 QaG QaA QY Qas QbC QU QbJ QhO Qiw Qcg QfG QC4 Qaf Qa3 Qei QeP Qak QZ Q78 QaAk Qbf QUI QJ.
Import alignment.
Import QaNx Qvv Qfn Q9f QaPi QTc QaLJ QaKd Qvd Qew Qcs Qan Qai QaW QeY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QaNy QaP3.
Import panLang.
Import QaYY QT3 QcE Qf2 Qah QQA Qvv QUI Qbx QaO Qn4 QdV Qbm QbI QaT Qa9 QaP.
Local Abbreviation scan_loop:=(While outer_guard Ydw).
Import QAO QKU.
Import QyA QNs QbT QaG Qar Qaq Qad Qf8.

Import Qa1d Qa1Y Qbco QwS QAk QsV Q9f QaR Qix.

 

Import Q9o.
Import QaQz.
Import QapK.
Import Qyv QalG.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY QaQB.
Import list.
Import pan_commonProps.
Import Qaz Qb7 Qck QeC Qan.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import QT QU Qck QaD Qge QdL QQ Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.
Import Qbf Qa9 Qcq QcV QaT Qa4.
Import Qba Qafv QeY Qth Qah.
Import Qi4 Qvd Q3n.
Import QbC QaA ProtectedGlobal Qab QZ QIq QaA5 QiI.
Import QaL Q2m Qjb QaBD.
Import QAH QaCj QaEA QaNk QXE QnP QanY Qagu QnS QpL Qakc QNM QUC Qdp QbT QhX QG Qd2.
Import QyA Qa3f Qalt Qac1 QiW Qei Q9f Qfn Qarr QSr QhO Qas QgC Qes QDZ QUI Qajq Qara.
Import QbrQ QsV QaQC.
Import Qbus QavT QaW Q6F.
Import Qu7 Qba1.
Import QaQD.
Import QbDx QwS Qare Qa1X QaR Qix.

Import QGa QbYL Qcvt QbKC QaVs QqW Qaz.
Import QbHb QwY Qvv.
Import Qvu QtB QrX.


Import Qyn Qcvu Q9o Qyv QK0 Qbb Qbm QbW Qar QY.
 
Lemma source_peers {F}(s:state 64 F)bs tx msg fence first bo buf dir(owns X:word 64->N->Prop):
YZ s bs tx msg fence first(fun b n=>owns b n \/ X b n) ->
YLt s dir buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
(forall p k,X p k ->w2n fence<=w2n p) ->
Ylr s bs bo buf X.
Proof.
intros(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Span Before Hi Above hp r ix Ptr(_ & (_ & Slot) & _ & _ & _ & Ready & _)Name Width Live.
assert(h=hp)by(unfold Yo in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ybg s bs _ os YaC Block ltac:(apply List.in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _).
assert(I:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q I)as(Rq & Apart).
change(Yj s bs 72=Word(Yv q))in Field.
assert(r=q)by(apply(Ya6 s hp hp r q Ready Rq);congruence);subst r.
split;[|split;[|split]].
- intros b m S;specialize(Above b m S);pose proof(Bounds b m(or_intror S));lia.
- intros b m S;specialize(Above b m S);unfold YS;lia.
- intros b m c k S P;exact(Apart b m c k(or_intror S)P).
- intros b m c k S P;specialize(Above b m S);pose proof(Span hp ix Ptr Name Live c k P);unfold YS;lia.
Qed.

 
Import QazM Qcvv.
Import Qc3R QaBI Qc3W QVV Qc3Y QzP QuV Qoc QlT QEJ Q4N Qv9 Qeu QcD.
Import Qr3 Qatu.
Import QtA QgA Qi4 QZ.
Definition YbIc(en t:state 64 HostMemory.HostMemory)bs bo:=
(forall off,16<=off /\off+8<=72 ->memory t(bo+n2w off)%w=memory en(bo+n2w off)%w) /\
forall a,w2n(YE bs)+52<=w2n a ->w2n a+8<=w2n bo ->memory t a=memory en a.

Lemma YdzX(en b final t:state 64 HostMemory.HostMemory)bs bo arr tx buf lo:
Yl b=Yl en ->YnL b bs bo arr tx buf lo final ->
Yb0(YBh bs arr)final t ->
lo<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->
w2n bo+88<=w2n arr ->YbIc en t bs bo.
Proof.
intros Frame(_ & _ & Gap & Out)Merge Low Key BO Above.
assert(Keep:forall a,w2n(YE bs)<=w2n a ->w2n a+8<=w2n arr+128 ->memory t a=memory final a).
{ intros a L U;apply(Merge _ _ a(conj eq_refl eq_refl));unfold YA,Yc5;lia. }
split.
- intros off FitOff;assert(Fit:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite Keep by lia;rewrite(Out off FitOff);exact(f_equal(fun x=>memory x(bo+n2w off)%w)Frame).
- intros a L U;rewrite Keep by lia;rewrite(Gap a ltac:(unfold YA;lia)ltac:(lia)L).
exact(f_equal(fun x=>memory x a)Frame).
Qed.

Theorem Yiyf input ctxt s0 k out(sys en t tailfin:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address(wanted:word 64->Prop):
let seed:=YXz en dir buf packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->(88<=w2n a /\w2n a+8<=w2n bs) \/YgB pl bo a) ->
sourceBase<=w2n msg ->Tables en ->
FLOOKUP(globals en)Ybz=Some(ValWord buf) ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA en msg ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->
YjJ en bs tx buf arr ->YeL en bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk en ->
FLOOKUP(globals sys)Ybz=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->w2n bo+72<=floor ->
let P:=fun t=>YjE t bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in
((exists h0 o,Yo tailfin h0 /\Yia tailfin tx h0 o nil) \/
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(YoH,ep)=(None,fin) /\Yl tailfin=Yl fin) ->
let bytes:=w2n stop-w2n packet in
YZ tailfin bs tx msg fence first owns ->
96<=bytes ->w2n msg+176<=w2n packet ->
memaddrs en=memaddrs tailfin ->be en=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory en a=memory tailfin a) ->
(forall k,List.In k YqA ->FLOOKUP(globals en)k=FLOOKUP(globals tailfin)k) ->
YEc en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
Yj en dir 24=Word(n2w 0) ->
Ybx tailfin msg ->
YbT tailfin tx ->Ywa tailfin bs ->
evaluate(Ybk,en)=(None,t) ->
exists b final hp0 outer sources,
reached Ybk en YbG b /\
evaluate(YbG,b)=(None,final) /\Yl b=Yl en /\
Yia b tx hp0 outer sources /\
((exists h0 o,Yo tailfin h0 /\Yia tailfin tx h0 o nil) ->sources=nil) /\
(
((exists v,YfM sources v) ->
wanted(pl+n2w 48)%w /\
Yawe b bs pl tx msg fence first seed /\
forall mid,reached YbG b YbX mid ->
let Loop:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\YjJ u bs tx buf arr) /\YbA u msg) /\Ymn b u tx wanted /\Ykj mid u tx in
(forall s X,reached YbX mid(Yh guestFn_idx_start_storage)s ->Done s ->Yl6 s msg ->Loop X s ->Ydc s bs tx buf arr msg owns X ->Yabw mid s bs pl msg X ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->YmU s tx addr) ->
YTO start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuO s sources) /\
forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Yabw mid t bs pl msg(Ygy s t X))) ->
YeL t bs arr /\YbIc en t bs bo /\YnL b bs bo arr tx buf lo final /\Ymn b final tx wanted /\
((forall a,YgB pl bo a ->wanted a) ->
(forall y,sources<>nil ->reached Ybk en YQN y ->
YcUo y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop) ->
YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)t /\
(forall a,YgB pl bo a ->memory t a=memory en a))).
Proof.
intros seed owns Reg Tables D start Base Root Sys KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg
(X & Ext & RegE & Work)KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
SysR SiteS BufKey BsKey BoFloor Live Ret bytes Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Run.
destruct(YgHT tailfin en bs tx msg fence first owns packet bytes Rt(or_intror(conj eq_refl eq_refl))Len Packet Keep Fields0 Em0)as(Fields & Em).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Sys)as At.
destruct(Y14 en t(YN _ _(proj1 M)_ _ At)Run)as(b & final & x & z & rv & Build & BRun & Frame & Merge & Ex & Eval & Exit & Time).
destruct(Yiyn tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address
Ret Rt Len Packet Hi Dom Byte Keep Keys Cat Zero Warm Frame)as(hp0 & outer & sources & HeapB & WarmB & FitB & Nil & Floor & Pair & Dir & Rows & Inside & Seed).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Frame|split;[exact Dir|split;[exact Nil|]]]]].
intros Sites.
pose proof(YaN _ _ _ _ Build)as Ct;rewrite Run,BRun in Ct;cbn[snd]in Ct.
assert(Init:Tables b).
{ exists X;split;[exact Ext|split;[exact(Yav5 en b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Frame RegE)|exact(YyA en b bs tx buf arr msg owns X Frame Work)]]. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
destruct(YhRs input ctxt s0 k out sys en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed hp0 outer sources(w2n hp0-w2n fence)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init ltac:(now rewrite G)ltac:(now rewrite G)
L F I Before Hi Align(Ynm en b msg Frame Stable)Words U P(N.le_trans _ _ _ Cut Ct)
(YKV en b bs tx buf arr Frame Cb)(Ypa en b bs _ Frame Rb)BoArr88 ArrBuf ArrFloor
SysR SiteS BufKey BsKey BoFloor(YaTw en b bs Frame Em)Dir Rows Inside WarmB FitB Seed(YflM en b bs pl rows n bo arr tx log buf cell dir floor fence Frame Cat)
ltac:(intros q Q;unfold Yo in Q,HeapB;rewrite HeapB in Q;injection Q as <-;lia)Sites BRun)as(Post & Carry & Tx & Obs).
assert(Empty:Ywa final bs).
{ destruct Post as(Z & _ & _ & _ & _ & St & _);exact(Ye9W final bs tx sources St). }

assert(FB:YbT b tx).
{ change(YbT(Yl b)tx);now rewrite Frame. }
unfold lo in L;change(w2n YF)with 2701132496 in L.
destruct(YhRe start b final x z t rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo
M(Yn _ _ _ _ _ _ At Merge)Ex Eval Exit Post Carry Tx ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)BOend ltac:(lia)ltac:(lia)ltac:(lia)FB Floor Pair Empty)as(Result & Gap & y & Route & Tail & ZeroTail).
split;[exact Result|split;[exact(YdzX en b final t bs bo arr tx buf lo Frame Carry Gap L BsKey BO BoArr88)|split;[exact Carry|split;[exact Obs|]]]].
intros All Pairs.
destruct Post as(Z & Loop & _).
pose proof(YYu final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(Yd7 final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Loop)))as CatalogEnd.
assert(Side:Yo5 y \/YcUo y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop).
{ destruct(classic(sources=nil))as[NilS|Used];[left;exact(ZeroTail NilS)|right].
exact(Pairs y Used(Yn _ _ _ _ _ _ Merge(Yd3 _ _ _ _ _ Route))). }
destruct(YkVA start x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv
M(Yn _ _ _ _ _ _ At Merge)Route Tail Packet
(Y3s final x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ex CatalogEnd)Side)as(End & Rest).
split;[exact(Y3s z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit End)|].
intros a W;change(memory(Yl t)a=memory(Yl en)a);rewrite Exit,<-Frame.
exact(eq_trans(Rest a W)(eq_trans(f_equal(fun st=>memory st a)Ex)(proj2 Obs a(All a W)))).
Qed.
End QaPm.

Module QdBb.
Import Qan.
Import QdL.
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
Import Qaq Qad QZ Qar QG QQ QJ QU.
Open Scope N_scope.
Import QaR QAh Qa9 Qbm Qbb.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qan.
Import Qar Qa9 Qaq Qad.
Import Qa4 QU QQ QJ.
Import Qbf QaR Qbb Qbm Qcq.
Import Base.
Import words alignment.
Import QU QZ QQ QJ Qaq Qad.
Import Qbf Qa9 Qbb Qbm Qcq Qa4 QaR.

Import QAh.
Import QdL.
Import QbpM QqW.
Import QmF.
Import QaPj Qabe Qdw Qai.
 
Theorem Yj1o {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns:word 64->N->Prop):
YZ s bs tx msg fence first owns ->
YxM s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
w2n msg+176<=w2n packet ->owns packet bytes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h,Yo s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
YeL s bs arr ->YeL t bs arr.
Proof.
intros Runtime(hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & _)After Own Dom Byte WriteAll R0.
pose proof Runtime as(h & os & fs & ws & Ptr & Al & Max & BsTx & TxF & FM & MF & FH & _ & _ & Bl & Tr & Warm & Gr & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,YhQ bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a[BB|[TT|[Msg| (r & b & size & I & Seg & Cell)]]];apply Write;unfold YA in *;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Live).
destruct(Ycu s hp _ _ _ _ Live Base Wide b size Seg)as(_ & _ & End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold YS in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(Yg8 s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->Yay t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
exact(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0).
Qed.

Import Parameters.
Import QG.
Theorem YjCC {F}(start s t:state 64 F)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):
w2n YF<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start Yon s ->
Ya s(strlit "out")packet ->
evaluate(Yon,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YZ s bs tx msg fence first owns ->
YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
YeL s bs arr ->YeL t bs arr.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own R.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:YsP hp).
{ unfold YsP;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YaLr start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
refine(Yj1o s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Tables Catalog Msg Own Dom Byte _ R).
intros h Ptr a Small Away.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
apply Write;[exact Small|intros ->;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QdBb.

Module QOo.
Import Qan.
Import Qaz.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaA Qas QbC Qb2 QaQ QU QbJ Qac QaW Qai Qaj Qaa QG QQ QN QT Qaf QJ.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


Import Qb7 Qau.
Import finite_map.
Import Qabe QfG Qa0.
Import Qc3z QbCM.
Import Qc3C QcrZ QadT.
Import QaE QY Qc3D.
Import QaPm QqW QdBb Qaro Q5X.
 
Definition YOh {F}(sys fin:state 64 F)rv bs pl rows n bo arr cell:Prop:=
exists before mark last packet tx log buf directory floor msg fence tab(stop:word 64),
reached body sys YeX before /\Ya before(strlit "out")packet /\
evaluate(Ybk,before)=(None,mark) /\
evaluate(Yon,mark)=(Some(panSem.Return rv),last) /\Yl fin=Yl last /\
system_builder_geometry sys bs tx arr buf floor /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
w2n arr+128<=w2n packet /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
YeL mark bs arr /\
((forall off,16<=off /\off+8<=72 ->memory mark(bo+n2w off)%w=memory before(bo+n2w off)%w) /\
forall a,w2n(YE bs)+52<=w2n a ->w2n a+8<=w2n bo ->memory mark a=memory before a) /\
(forall a,YgB pl bo a ->memory mark a=memory before a) /\
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab)packet stop in
YLo bs pl rows n bo arr tx log buf cell directory msg fence tab floor owns packet(w2n stop-w2n packet)mark.
Theorem YaWp input ctxt s0 k b sys fin rv lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n cell+8<=w2n bs ->
(forall s t child,reached body sys prepared s ->YD s child ->
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->
forall a,YgB pl bo a ->memory t a=memory s a) ->
YOh sys fin rv bs pl rows n bo arr cell ->
YbO sys bo arr pl rows n bs cell ->
YbO fin bo arr pl rows n bs cell /\Yj fin bo 64=Yj sys bo 64 /\
YeL fin bs arr /\
forall u v,reached body sys YeX u ->evaluate(Ybk,u)=(None,v) ->
YbIc u v bs bo.
Proof.
intros D start Beacon Local Root Run Cut U P Cell Words Merge C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YabL start sys body(proj1 M)eq_refl eq_refl Root)as(out & Out & Site).
destruct Merge as(before & mark & last & packet & tx & log & buf & directory & floor & msg & fence & tab & stop &
At & Packet & Inc & Mark & RetFrame & Geo & J & Early & Room & Ext & Rows & Output & Keep & Gr & Safe).
assert(Visit:reached body sys Yon mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(Yhv _ _ _ _ Inc);exact Packet).
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
assert(Sponge:w2n YF<=w2n bs).
{ pose proof C as((BG & _) & (old0 & h0 & key0 & j0 & owner0 & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & B0 & _ & Sp & _) & _).
rewrite BG in B0;injection B0 as <-;exact Sp. }
pose proof(YjCC start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M(Yad _ _ _ D)U P(Yn _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl))Rows)as LastRows.
assert(Block:w2n bs<=w2n packet).
{ destruct Gr as(h & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & _);lia. }
pose proof(Yh0X input ctxt s0 k b out sys lower bs pl rows n bo arr cell D Beacon Local Out Site ltac:(rewrite Run;exact Cut)C Cell U P Words)as ProcessCells.
pose proof(YlsL input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv before
D Beacon Local Out Site U P Cut Run C Cell At(Yfc8 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(YgB pl bo)D Out Site U P Cut Run C Cell ProcessCells))as Earlier.
pose proof C as(Payload & (old & Journal) & _);pose proof(proj1 Payload)as Bs.
destruct(YkAm sys mark bs pl rows n bo arr tx buf floor old msg fence tab _(YN _ _(proj1 M)_ _ Root)Visit Geo Gr Payload Journal(fun a F=>eq_trans(Keep a F)(Earlier a F)))as(Inputs & Fields).
pose proof(Ylys input ctxt s0 k sys fin mark last rv packet bs pl rows n bo arr tx log buf cell directory floor old old msg fence tab stop lower
D U P Cut Root Run Visit Mark RetFrame Geo Journal Bs J OutM Early ltac:(lia)Inputs Fields Room Ext Gr Safe)as Fin.
destruct Fin as(Cf & Count);split;[exact Cf|split].
- destruct Journal as(h & key & j & hdr & t0 & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Read) & _).
destruct(Read 64 old(or_intror(or_introl eq_refl)))as(_ & _ & V);rewrite Count;exact(eq_sym V).
- split;[exact(Ypa last fin bs _ RetFrame LastRows)|].
intros u v Ru RunU.
assert(u=before)by exact(YGy sys u before(YN _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in RunU;injection RunU as <-;exact Output.
Qed.
End QOo.

Module Qckv.
Import Qap QZ Qel.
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
Open Scope N_scope.
Import QY QU.
Import QJ QQ.
Import QbF.
Import QbK.
Local Opaque evaluate.
Import QaQ Qaf QG.
Import SourceSemantics.
Import Qaj.
Import Qab.
Import asm.
Import panLang.
Import Parameters.
Import Qau.
Import SourceSemantics Parameters.
Import QaE.
Import Qai.
Import QDD QA5 QQ8 Qaz0.
Import Qft.
Import QoL QcK QiX Qj4.
Import QOF Qf7 Q9s QqM Q07 QaS.
Import QLw.
Definition YbrQ(ev rec a:word 64):=
(exists i,List.In i[8;16;88;136;232] /\a=(ev+n2w i)%w) \/
(w2n rec+104<=w2n a /\w2n a<w2n ev).

Definition YbZv {F}(s:state 64 F)ev rec:=
Ycp s ev rec /\(exists l,Yj s ev 88=panSem.Word l /\YBC s ev rec l /\Yj s l 16=panSem.Word(n2w 4)) /\
(forall a,YdW s ev a ->YbrQ ev rec a) /\
forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->w2n rec+104<=w2n data.

Lemma YcRn {F}(s t:state 64 F)ev rec:
YbZv s ev rec ->memaddrs t=memaddrs s ->
(forall low,YaG low(globals s) ->YaG low(globals t)) ->
(forall a,YbrQ ev rec a ->memory t a=memory s a) ->
YbZv t ev rec.
Proof.
intros(Pk & (l & Slot & Pl & Cap) & Loc & Data)Dom Heap Keep.
assert(W:forall a,YdW s ev a ->memory t a=memory s a)by(intros a A;exact(Keep a(Loc a A))).
assert(E:forall i,List.In i[8;16;88;136;232] ->Yj t ev i=Yj s ev i)
by(intros i I;apply Keep;left;exists i;auto).
split;[exact(YmX s t ev rec Pk Dom Heap W)|split].
- exists l;rewrite E by(cbn;auto);split;[exact Slot|split].
2:{ unfold Yj;rewrite W;[exact Cap|right;exists l;split;[exact Slot|exists 16;cbn;auto]]. }
intros b c B C;rewrite E in B,C by(cbn;auto 7);exact(Pl b c B C).
- split;[intros a A;exact(Loc a(Y30 s t ev rec a Pk W A))|].
intros header data Name Start;rewrite E in Name by(cbn;auto).
apply(Data header data Name).
unfold Yj in Start;rewrite W in Start;[exact Start|].
right;exists header;split;[exact Name|exists 0;cbn;auto].
Qed.

Theorem YftX input ctxt s0 k lower s ev rec0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation s ->lower<=clock s ->
YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec0) ->
YbZv s ev rec0.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
destruct(Yasz start s(proj1 M)Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(Ybiz start s lower M B U P Site Time)as(m & W & Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(YX9 op z ret Run)as Tick;pose proof(Y3X start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeD input ctxt s0 k QG.entry_call YfI op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeD input ctxt s0 k QG.entry_call YfI op(strlit "ev")D Open ltac:(cbn;auto))as(parent & Ev).
pose proof Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & Top & _ & Af & As_).
assert(A:YaHh op)by(exists fp,sp;auto 7).
destruct(YaPM op z ret(YN _ _(proj1 M)_ _ Open)A Run)as(c & Ret & Fr).
pose proof(path_mapped _ _ _ _ M Open)as Mo.
pose proof(YeD input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
pose proof(YeD input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto))as Es.
assert(Room:w2n msg+176<=dimword 64)by(change scratchStart with 2952790016 in Ext;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by lia.
pose proof(YFz op z parent msg fp sp _ ret Mo Ev Arg Fp Sp Order Sep Room(Ybo op msg 120)Run)as Len.
pose proof(YFR op z _ Mo Arena Run Logic.I)as Az.
destruct(YSh op z parent(n2w 0)msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room(Ybo op msg 120)Len Run Az)
as(ch & rec & Ret' & Ac & C & Low & Gap & Stack & _);rewrite Ret in Ret';injection Ret' as <-.
intros E R.
unfold YD in E,Ac;rewrite(f_equal(@globals _ _)End:globals s=globals z),Ac in E;injection E as <-.
rewrite(f_equal(@globals _ _)End:globals s=globals z),C in R;injection R as <-.
assert(Ez:Ybd z)by(unfold Ybd in *;rewrite <-(f_equal(@globals _ _)End:globals s=globals z);exact Es).
destruct(YbIB input ctxt s0 k op z(n2w 0)msg ret D Open K Arg Run Az Ez)
as(child & r & Ret0 & Cr & _ & Full).
rewrite Ret in Ret0;injection Ret0 as <-;rewrite C in Cr;injection Cr as <-.
destruct(YbG9 input ctxt s0 k op z(n2w 0)msg ret D Open K Arg Run Az Ez)
as(child & r & Ret0 & Cr & Where).
rewrite Ret in Ret0;injection Ret0 as <-;rewrite C in Cr;injection Cr as <-.
destruct(Ydwp op z parent(n2w 0)msg ret Mo Em Ev Cur K Arg Run)
as(child & r & l & Ret0 & Cr & L88 & Pl).
rewrite Ret in Ret0;injection Ret0 as <-;rewrite C in Cr;injection Cr as <-.
destruct(YbeZ op z parent(n2w 0)msg ret Mo Ev Cur K Arg Run)
as(c1 & r1 & Rc1 & _ & _ & _ & _ & (l1 & d1 & _ & _ & _ & Slot1 & _ & _ & Cap1) & _).
rewrite Ret in Rc1;injection Rc1 as <-;rewrite L88 in Slot1;injection Slot1 as <-.
apply(YcRn z s c rec).
- split;[apply Full;destruct Fr as(_ & Roof & _);lia|split;[exists l;auto|]].
split.
2:{ destruct(YbeZ op z parent(n2w 0)msg ret Mo Ev Cur K Arg Run)
as(c0 & r0 & Rc & _ & Rr & _ & _ & _ & Data).
rewrite Ret in Rc;injection Rc as <-;rewrite C in Rr;injection Rr as <-;exact Data. }
intros a A';destruct(Where a A')as[->|[->|W]];[left;exists 88;cbn;auto|left;exists 136;cbn;auto 7|now right].
- exact(f_equal(@memaddrs 64 _)End).
- rewrite(f_equal(@globals _ _)End:globals s=globals z);auto.
- intros;rewrite(f_equal(@memory _ _)End:memory s=memory z);reflexivity.
Qed.

Import QqG Qcu QbO QfC Qf1 Qax QdH QaH Qay.
Local Example prepare_heap_checks:YjK[]YaX=true /\YhO YaX=true /\
excludes_site YlV Yl9 YaX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Lemma Yecj {F}(s t:state 64 F):
mapped s ->evaluate(preparation,s)=(None,t) ->
forall low,YaG low(globals s) ->YaG low(globals t).
Proof.
intros M Run low L.
destruct(QaH.YaQ YI preparation s)as(cost & Work).
destruct(YCh s t cost(proj1 M)Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & Dom & Visit)].
- now rewrite(f_equal snd Same:globals t=globals s).
- rewrite(f_equal snd Out:globals t=globals z).
destruct prepare_heap_checks as(Marks & Pure & No).
rewrite <-(f_equal snd In:globals en=globals s)in L.
exact(YWE YaX en z low _ Ce Marks Pure No L Call I).
Qed.

Lemma Yf1h ev rec a:
YG ev ->w2n rec+104<=w2n ev ->YbrQ ev rec a ->
Yen ev rec a /\a<>(rec+n2w 24)%w /\scratchStart<=w2n ev.
Proof.
intros(Low & Roof & _)Gap W;change scratchEnd with 2965299200 in Roof.
assert(O:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(G:w2n rec+104<=w2n a).
{ destruct W as[(i & I & ->)|A];[rewrite O by(cbn in I;intuition lia)|];lia. }
split;[split|split;[|exact Low]].
- intros i I E;apply(f_equal w2n)in E;rewrite O in E by(cbn in I;intuition lia).
destruct W as[(j & J & Eq)|A];[rewrite Eq,O in E by(cbn in J;intuition lia);cbn in I,J;intuition lia|lia].
- intro E;rewrite E in G;rewrite Yq in G by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro E;rewrite E in G;rewrite Yq in G by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qckv.

Module QcbG.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import QmN QLi Qaf0 Q9m Qwf QbJ Qo8 QyS Qbt QeM.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Q57 QFs Qjn QdH QMt QfU QdE Qbq.
Import QW8.
Import QagG Qkj Qyu Qwd Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 Qab QaE.
Import Qadv.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg /\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import QaeK.
Import Qahn Qah8 QdX QVl Qdd Qah ProtectedGlobal.
Import QU5 Qa5n.
Theorem YjO1 input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->Yj s child 112=Word msg ->Yg4 s msg te ->
YfK s msg bs ->YcR s bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yc8 s child msg ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
Yge s child ->
reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->YD post child /\Yge post child.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run Stack AtPost.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(Yahc sys s post(YN _ _(proj1 M0)_ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
assert(Placed:forall finish,YAL false s finish t(ValWord child) ->YD finish child ->Yge finish child ->YD post child /\Yge post child).
{ intros finish(z & Site & Eq & Tail)Ac S. assert(z=post)by(exact(Yaif sys z post(YN _ _(proj1 M0)_ _ Sys)(Yn _ _ _ _ _ _ Child Site)AtPost));subst z.
split;[unfold YD;rewrite(f_equal snd Eq:globals post=globals finish);exact Ac|exact(YaJm finish post child Eq S)]. }
destruct(YaWq s t(ValWord child)(proj1 M)Run)as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Cause)].
{ exact(Placed s Skip(proj1(proj2 Layout))Stack). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:Yg4 depth msg te)by(unfold Yg4,Yj in *;now rewrite Mem).
assert(Args:YfK depth msg bs)by(unfold YfK,Yj in *;now rewrite Mem).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(Yn _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite <-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YBJ s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Yca depth child 112 Md Rec);[lia|reflexivity]).
destruct(YO5 raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yaj dispatch child 112 msg)by(change(Yaj(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YfK dispatch msg bs)by(change(YfK(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:YcR dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Yc8 dispatch child msg).
{ change(Yc8(Yl dispatch)child msg);rewrite Frame;change(Yc8 depth child msg);unfold Yc8,Yj in *;now rewrite Mem,Gl. }
assert(Cells:YdJ child)by(apply YkS;rewrite <-(proj2 Me);apply(Yca dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaN _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:Yf0 dispatch(child+n2w 168)%w)by(apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Placed finish Exit).
{ unfold YD;rewrite(YbD _ _(@Yms _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ev. }
assert(Words:forall j,List.In j[8;16;232] ->Yj finish child j=Yj s child j).
{ intros j Member;assert(O:Yf0 dispatch(child+n2w j)%w).
{ apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(YfcI input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Member O Eval)as Held.
change(Yj(Yl finish)child j=Yj s child j);rewrite End;change(Yj ended child j=Yj s child j);rewrite Held.
change(Yj(Yl dispatch)child j=Yj s child j);rewrite Frame;change(Yj depth child j=Yj s child j);unfold Yj;now rewrite Mem. }
destruct Stack as(base & h & cap & fp & sp & Ptr & Ht & Cap & Size & Limit & Low & Fits & Sp & Fp & Floor0 & Ordered & Upper).
assert(O:YdS(w2n child)(globals depth))by(exists fp,sp;rewrite Gl;auto).
destruct(YdH8 depth finish rv _(proj1 Md)O PrepRun)as(f & p & Fz & Sz & Both).
pose proof(YbD _ _(@Yms _ _)_ depth_keeps_frame_floor depth finish _(proj1 Md)PrepRun)as Keep.
rewrite Gl,Fp in Keep;rewrite Keep in Fz;injection Fz as <-.
exists base,h,cap,fp,p;rewrite !Words by(cbn;auto);repeat first[assumption|split|lia].
Qed.
End QcbG.

Module QcbH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbaR Qa0X Qbpc QaO6 Qb7 Qem QbX Qas QCy Qfc Qft QfU Qjn QFx QagH Qadv QaeK QY Qbq Qb1 QbJ Qbt QaQ Qa6 QbR Qai QaB Qac QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QbfU QbfV Qblm Qbln QaE Qau Qbl QNI QaA QcP QbC QDw Q4B Qa8g Qsw QaI Qkj Qyu QiN QkV QZ.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import Qbm8.
Import QcbG QM3 QagQ QdX.
Theorem Yfnr input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared post ->YD post frame ->Yge post frame.
Proof.
intros D start Out Site U P Cut Run S CellFit Post Ev.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(YczA input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycl process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YaQt input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(Yn _ _ _ _ _ _ Out Site)as System.
pose proof(Yn _ _ _ _ _ _ Body TailAt)as ChildSite.
assert(Prep:reached QG.entry_call start preparation after)by(exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out After)(YpP after))).
assert(TimeA:lower<=clock after)by(pose proof(YaN _ _ _ _ TailAt)as Bt;rewrite Process,Tail in Bt;cbn[snd]in Bt;pose proof(evaluate_clock _ _ _ _ Tail);lia).
destruct(YbsX input ctxt s0 k lower after D Un Pn Prep TimeA)as(c & rec & _ & _ & _ & A & _ & _ & Stack).
pose proof(proj1(proj2 Layout))as Actual;unfold YD in A,Actual;rewrite Actual in A;injection A as <-.
assert(Active:YcR after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(YzY after bs tx msg fence first _ _ Cover Wa)).
destruct(YjO1 input ctxt s0 k sys after tailfin post lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D System ChildSite U P ltac:(rewrite Run;exact Cut)Layout Link Env Recipient Active Order Front Handle Tail Stack Post)as(V & Placed).
unfold YD in Ev,V;rewrite Ev in V;injection V as <-;exact Placed.
Qed.
End QcbH.

Module Qckw.
Import QEH QaA.
Import QaW.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.

Import Parameters.
Import QG QQ Qag.
Import Qaa Qad Qae.
Import SourceSemantics.
Import Qab Qaj QaI.
Local Opaque guestAst Yi.
Import lemmas.
Import Qau QY Qan.
Import Qaw.
Import Qac.
Import Qaq.
Import alignment.
Import QLe Qa6.
Import QbC.
Import QfU Qbq Qkj Qayj QawZ QaoK Qb1 Qap QYN QKy.
Import QaJ9.
Import QiN QaZN QaU8 QPB.
Import QaYF.
Theorem Yio6 input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
reached YaF en Ye3 gate ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdJ child ->YG child ->Yj en child 112=Word msg ->
YcR gate bs pl rows n bo arr tx log builder msg fence first ->Yah bs tx ->w2n YF<=w2n bs ->
List.In j[8;16;88;136;232] ->Yf0 en(child+n2w j)%w ->Yc8 gate child msg ->evaluate(Ye3,gate)=(Some(panSem.Return rv),ended) ->
(Yj ended msg 136=Yj gate msg 136 /\Yj ended child j=Yj gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:YVk j /\ j<>64 /\ j<>184)by(destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold YVk;cbn;intuition lia).
destruct Safe as(Safe & D64 & D184);pose proof(proj1 Safe)as Max.
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YRT start en u ended lower child msg rv a M(Yad _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp & old & fresh & warm & Hptr & Alb & Hi & _ & _ & F0 & F1 & F2 & _).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ykd en msg x /\Ykd en msg y).
{ split;[left;unfold YA;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w /\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaF en Yfn u ->evaluate(Yfn,u)=(Some(panSem.Return rv),ended) ->
memory ended x=memory u x /\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YaNR en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YG6 gate ended false rv bs tx msg fence first base Mg G Run)
as[(_ & Visit & End)|(end_arm & key & stop & copied & last & Where & Rest & Frame & K & (Al & Gap & Obs) & Gc & Exit)].
- exact(Fin gate(Yn _ _ _ _ _ _ At Visit)End).
- change(reached Ye3 gate Yfn end_arm /\evaluate(Yfn,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next & End).
destruct(Fin end_arm(Yn _ _ _ _ _ _ At Next)End)as(Fx & Fy).
set(owns:=Yag base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKy gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab & Ec & Wc & Field).
assert(Slot:Yaj copied child 168 tab)by(split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(YamS copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrT key stop base Al Gap)Rest)
as(warmed & fin & Warm & Tail & Eq & Kw & Gw & Wwarm).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(YbFp input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)
as(post & z & Stores & Done & Back & Gz & Wcode).
pose proof(Yn _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YaNs en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr & _ & Wcopy);unfold Yo in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh & _o & _f & _w & _ & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_ & _ & EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ykd en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YGr owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YQu en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x /\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.

Import QA5 QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QQ8 Qj4 QaOZ QVl QabH Qfc QdH.
Theorem YgyS {F}(start x en entry:state 64 F)lower child rec a:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->
reached preparation x YaX en ->Yx en=Yx x ->
reached YaX en YaF entry ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=w2n a ->Yf0 entry a.
Proof.
intros M B U P Rx T(Fr & Ev & r & Cur & Gap)Re Eq Visit Rc Above;pose proof(proj1 M)as C;rewrite Rc in Cur;injection Cur as <-.
destruct(Yasz start x C Rx)as(op & z & msg & ret & Open & _ & _ & _ & Run & End & Clock).
pose proof(YX9 op z ret Run)as Tick.
pose proof(Y3X start op(lower+1)M B U P Open ltac:(lia))as Arena.
destruct(YFR op z _(path_mapped _ _ _ _ M Open)Arena Run Logic.I)as(hp & fp & sp & Ptr & Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:Y7 en).
{ exists hp,fp,sp;split;[unfold YaL;rewrite G,(f_equal(@globals _ _)End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(Yn _ _ _ _ _ _ Rx Re)as Depth;pose proof(YN _ _ C _ _ Depth)as Ce.
destruct(YFU start en C Depth)as(_ & other & R & Init);rewrite G,Rc in R;injection R as <-.
intros q u Seen Observer;pose proof(Yn _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(YbFB start en u q M B Depth A Path Observer)].
destruct(YaGC en u(w2n rec)q Ce Init Path Observer)as(lo & hi & Lo & Hi & Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End Qckw.

Module QcJ1.
Import QaA.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU.
Open Scope N_scope.

Import Parameters.
Import QG QQ.
Import Qaa.
Import SourceSemantics.
Import Qab Qaj QaI.
Local Opaque guestAst Yi.
Import lemmas.
Import QY Qan.
Import Qac.
Import QbT Qaq.
Import alignment.
Import Qbm.
Import Qcp.
Import alignment.
Import Qa6.
Import QfU Qkj Qb1 Qap Qjn QKy.
Import QVo QPB Q57 QMt QCy Qce Qy7 Qm7 QiN.
Import Qckw.
Theorem Yls7 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdJ child ->YG child ->Yaj en child 112 msg ->Yc8 en child msg ->
YfK en msg bs ->YcR en bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yf0 en(child+n2w 168)%w ->
List.In j[8;16;88;136;232] ->Yf0 en(child+n2w j)%w ->evaluate(YaF,en)=(Ydq false rv,ended) ->
Yj ended child j=Yj en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab & Ev & ChildSlot & MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Entry))as Me.
destruct(YDY false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YEl en msg bs Inputs)Run)
as(site & last & target & Visit & Eq & Key & Target & Name & Final & Eval).
pose proof Inputs as(ptr & Low & High & Field & _);rewrite Field in Target;injection Target as <-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YFX),site)=(Ydq false rv,last))in Eval.
destruct(YEp false YaF en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yhw(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)
as(ex & ef & val & post & end_post & AtEx & Arg & Frame & Call & Post & Tail & FramePost & Exit & Slot & Names).
assert(Gx:YcR ex bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp & old & fresh & warm & _ & _ & _ & Bf & Tf & Mf & Top & Hfirst & _).
set(base:=YR bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,Yct ptr 20 a ->exists b len,base b len /\YA b len a).
{ intros a Owned;destruct(Yxd bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b & len & Cover & Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(YafK input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge & Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaF en Ye3 gate /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaF en Ye3 gate /\Ya gate(strlit "msg")msg /\Yl gate=Yl post /\evaluate(Ye3,gate)=(Ydq false rv,z) /\Yl end_post=Yl z).
{ exact(YJx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate & z & A & _ & B & R & Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate & z & Site & Gp & R & Z).
assert(Gg:YcR gate bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ykd en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Yc8 gate child msg).
{ exists tab;split;[rewrite(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yio6 input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_ & Held).
change(Yj(Yl ended)child j=Yj en child j);rewrite Final,Exit,Z;change(Yj z child j=Yj en child j).
rewrite Held;unfold Yj;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End QcJ1.

Module QcJ2.
Import Qapp QapF.
Import Qckv Qckw QcJ1 Qb82 QR8.
Import QCy.
Import Qbo QaA.
Import QaQ.
Import QaW.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.

Import Parameters.
Import QG QQ.
Import Qaa Qad.
Import SourceSemantics.
Import Qab Qaj QaI.
Local Opaque guestAst Yi.
Import lemmas.
Import Qau QY Qan.
Import QbR.
Import Qac.
Import alignment.
Import QmN.
Import Qft Qfc.
Import Qwd Qbq.
Import Qkj Qyu Qb1 QiN Qa6.
Import QFx QhJ Qa2 QaE.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg /\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import QU5 Qa5n.
Import QapE Qet QbQ Qapq.
Import Qahn QM3 Qpf.
Definition Ygul {F}(s:state 64 F)child(rec:word 64):=
exists base cap,Yj s child 8=Word base /\Yj s child 232=Word cap /\
(w2n base+32*w2n cap<=w2n rec \/ w2n rec+104<=w2n base).
Theorem YjOZ input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yax s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->Yj s child 112=Word msg ->Yg4 s msg te ->
YfK s msg bs ->YcR s bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->w2n YF<=w2n bs ->Yc8 s child msg ->
evaluate(Yax,s)=(Some(panSem.Return(ValWord child)),t) ->
Yab s child ->
reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->YD post child /\Yj post child 32=Yj s child 32 /\Yab post child /\
(forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,YbrQ child r a ->memory post a=memory s a).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run Buf AtPost.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(Yahc sys s post(YN _ _(proj1 M0)_ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
assert(Placed:forall finish,YAL false s finish t(ValWord child) ->YD finish child ->Yj finish child 32=Yj s child 32 ->Yab finish child ->
(forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,YbrQ child r a ->memory finish a=memory s a) ->
YD post child /\Yj post child 32=Yj s child 32 /\Yab post child /\
(forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,YbrQ child r a ->memory post a=memory s a)).
{ intros finish(z & Site & Eq & Tail)Ac Len S W. assert(z=post)by(exact(Yaif sys z post(YN _ _(proj1 M0)_ _ Sys)(Yn _ _ _ _ _ _ Child Site)AtPost));subst z.
split;[unfold YD;rewrite(f_equal snd Eq:globals post=globals finish);exact Ac|split;[unfold Yj;rewrite(f_equal fst Eq:memory post=memory finish);exact Len|split;[exact(Yej finish post child Eq S)|]]].
intros r C L a A;rewrite(f_equal fst Eq:memory post=memory finish);exact(W r C L a A). }
destruct(YaWq s t(ValWord child)(proj1 M)Run)as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Cause)].
{ exact(Placed s Skip(proj1(proj2 Layout))eq_refl Buf(fun _ _ _ _ _=>eq_refl)). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:Yg4 depth msg te)by(unfold Yg4,Yj in *;now rewrite Mem).
assert(Args:YfK depth msg bs)by(unfold YfK,Yj in *;now rewrite Mem).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(Yn _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite <-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YBJ s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Yca depth child 112 Md Rec);[lia|reflexivity]).
destruct(YO5 raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yaj dispatch child 112 msg)by(change(Yaj(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YfK dispatch msg bs)by(change(YfK(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:YcR dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(YcR(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Yc8 dispatch child msg).
{ change(Yc8(Yl dispatch)child msg);rewrite Frame;change(Yc8 depth child msg);unfold Yc8,Yj in *;now rewrite Mem,Gl. }
assert(Cells:YdJ child)by(apply YkS;rewrite <-(proj2 Me);apply(Yca dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaN _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:Yf0 dispatch(child+n2w 168)%w)by(apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Placed finish Exit).
{ unfold YD;rewrite(YbD _ _(@Yms _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ev. }

{ assert(O:Yf0 dispatch(child+n2w 32)%w)by(apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
pose proof(Yhfl input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first 32 D Sys(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord(or_intror(or_introl eq_refl))O Eval)as Word.
change(Yj(Yl finish)child 32=Yj s child 32);rewrite End;change(Yj ended child 32=Yj s child 32);rewrite Word;change(Yj(Yl dispatch)child 32=Yj s child 32);rewrite Frame;change(Yj depth child 32=Yj s child 32);unfold Yj;now rewrite Mem. }
2:{ intros r C Low a W.
assert(O:Yf0 dispatch a).
{ apply(YgyS start s depth dispatch lower child r a M0(Yad _ _ _ D)U' P'
(Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At C).
destruct Layout as(_ & _ & r0 & Cr & Gap);rewrite C in Cr;injection Cr as <-.
destruct W as[(j & I & ->)|R];[assert(j<=232)by(cbn in I;intuition lia);rewrite Yq by(pose proof(proj1 Cells);lia)|];lia. }
assert(Held:memory ended a=memory dispatch a).
{ destruct W as[(j & I & ->)|R].
- exact(Yls7 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord I O Eval).
- exact(YfcH input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first a D Sys(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord ltac:(lia)O Eval). }
rewrite(f_equal(@memory _ _)End:memory finish=memory ended),Held,(f_equal(@memory _ _)Frame:memory dispatch=memory depth),Mem;reflexivity. }
assert(O:Yf0 dispatch(child+n2w 8)%w)by(apply(Yue start s depth dispatch lower child _ M0(Yad _ _ _ D)U' P' (Yn _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
assert(B:Yab dispatch child).
{ change(Yab(Yl dispatch)child);rewrite Frame;exact(Yej s depth child Eq Buf). }
change(Yab(Yl finish)child);rewrite End.
exact(YlsZ input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(Yn _ _ _ _ _ _ Child(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord O Eval B).
Qed.

Import QbaR Qa0X Qb7 Qas QbC Q4B.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import QagQ.
Theorem Yhw4 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post frame:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys prepared post ->YD post frame ->Yj post frame 32=Word(n2w 0) /\Yab post frame /\
(forall r,FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord r) ->Ygul post frame r /\YbZv post frame r).
Proof.
intros D start Out Site U P Cut Run S CellFit Post Ev.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(YczA input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)
as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& JournalName & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycl process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YaQt input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)
as(after & tailfin & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(Yn _ _ _ _ _ _ Out Site)as System.
pose proof(Yn _ _ _ _ _ _ Body TailAt)as ChildSite.
assert(Prep:reached QG.entry_call start preparation after)by(exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out After)(YpP after))).
assert(TimeA:lower<=clock after)by(pose proof(YaN _ _ _ _ TailAt)as Bt;rewrite Process,Tail in Bt;cbn[snd]in Bt;pose proof(evaluate_clock _ _ _ _ Tail);lia).
destruct(YeAQ input ctxt s0 k lower after D Un Pn Prep TimeA)as(c & rec & _ & _ & _ & ((A & _) & Stack) & Zero).
pose proof(proj1(proj2 Layout))as Actual;unfold YD in A,Actual;rewrite Actual in A;injection A as <-.
assert(Active:YcR after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(YzY after bs tx msg fence first _ _ Cover Wa)).
destruct(YjOZ input ctxt s0 k sys after tailfin post lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D System ChildSite U P ltac:(rewrite Run;exact Cut)Layout Link Env Recipient Active Order Front Handle Tail Stack Post)as(V & KeepLen & Placed & W).
unfold YD in Ev,V;rewrite Ev in V;injection V as <-;split;[now rewrite KeepLen|split;[exact Placed|]].
destruct(Ycpy input ctxt s0 k lower after D Un Pn Prep TimeA)
as(c & r & _ & Low & _ & (Ac & Cur & _) & base & cap & top & B & L & _ & _ & Side).
unfold YD in Ac;rewrite Actual in Ac;injection Ac as <-.
assert(Success:evaluate(preparation,after)=(None,post)).
{ apply(Yahc sys after post(YN _ _(proj1 M)_ _ System));[eapply reached_child;[eapply reached_child;[exact ChildSite|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact Post]. }
intros r' Cr;rewrite(YOm after post(proj1 Ma)Success),Cur in Cr by auto;injection Cr as <-.
split.
- assert(H:forall i,List.In i[8;16;88;136;232] ->Yj post frame i=Yj after frame i).
{ intros i I;apply(W r Cur Low);left;exists i;auto. }
exists base,cap;rewrite !H by(cbn;auto 7);auto.
- apply(YcRn after post frame r(YftX input ctxt s0 k lower after frame r D Un Pn Prep TimeA Actual Cur)
(Yzc after post Ma(YP _ _ _ _ Success Ma)) (Yecj after post Ma Success) (W r Cur Low)).
Qed.
End QcJ2.

Module Qb4e.
Import Qaqt Qga.
Import Qel.
Import Qckv Q8w QR8 QaS.
Import QY QZ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbR.
Import QeG QaE Qai Qcl QaM Qaa Qac QaQ QaB QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qbm9 Qbna.
Import QbF Qaj Qab QjD QbK QcO QZd.
Import QcbH Qb7.
Import QcJ2 Qaqs QoH QbQ.
Import QhH QlO Qu9 Qci QhL Qk7 Qpf Qcf Qap.
Theorem YeD4 input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell post launch0 launch launched child head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->lower<=clock post ->
caller_path(Ylj "frame_start")Ycq launch0 prepared post ->Yl launch=Yl launch0 ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Ycq launch ->lower<=clock launch ->
YD launch child ->YjC launch child ->
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) ->
reached Ycq launch driver head ->(forall ev,YD head ev ->Yj head ev 112=Yj post child 112) /\Yce head /\(forall ev,YD head ev ->Yab head ev) /\Y15 head /\((forall ev,YD head ev ->Ydp head ev) /\YHx head).
Proof.
intros D start U P Out OutSys System Cut Run Prior CellFit Scope PostTime Path Frame0 LaunchIn LTime Active Quiet Actual Head.
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args q ls sh Pair R Here E TimeAt Aren;exact(U p x f args q ls sh Pair R Here E ltac:(lia)Aren)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp R TimeAt;exact(P tag x sp fp R ltac:(lia))).
pose proof(Yn _ _ _ _ _ _ System Scope)as At.
pose proof(Yn _ _ _ _ _ _ System LaunchIn)as Launch.
destruct(YayC input ctxt s0 k lower post launch0 D Un Pn At PostTime Path)as(Names & _).
assert(G0:globals launch=globals launch0)by(change(globals(Yl launch)=globals(Yl launch0));now rewrite Frame0).
assert(Ev:YD post child)by(unfold YD in *;rewrite <-Names,<-G0;exact Active).
destruct(YUF input ctxt s0 k lower launch child D Un Pn Launch LTime Active)as(rec & Fr & Cur & Low & Gap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Empty:Ybd post)by(exact(YeD input ctxt s0 k _ _ post(strlit "evm_empty")D At ltac:(cbn;auto))).
pose proof(Yfnr input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post child D Out OutSys U P Cut Run Prior CellFit Scope Ev)as Stack.
pose proof(Yhw4 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post child D Out OutSys U P Cut Run Prior CellFit Scope Ev)as(Zero & Buf & Side).
assert(Ss:Yik post child rec).
{ refine(conj(conj Ev(conj _(conj Empty Stack)))Buf);rewrite <-Names,<-G0;exact Cur. }
pose proof(Yg8G post launch0 child rec(proj1 Ms)Fr Gap Ss Path)as Sl0.
assert(Sl:Yik launch child rec)by(change(Yik(Yl launch)child rec);rewrite Frame0;exact Sl0).
destruct(Yb2i input ctxt s0 k lower launch launched child D Un Pn Launch LTime Active Actual)
as(en & mid & v & h & last & ret & En & EnFrame & Body & H & HFrame & _).
assert(h=head).
{ exact(YVj sys h head(YN _ _(proj1 M)_ _ System)(Yn _ _ _ _ _ _ LaunchIn H)(Yn _ _ _ _ _ _ LaunchIn Head)). }
subst h.
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Launch En))).
assert(Se:Yik en child rec)by(change(Yik(Yl en)child rec);now rewrite EnFrame).
assert(Qe:YjC en child)by(change(YjC(Yl en)child);now rewrite EnFrame).
pose proof(YgJ2 en mid child rec v Me Fr Gap Se Qe Body)as Sm.
assert(Sh:Yik head child rec)by(change(Yik(Yl head)child rec);now rewrite HFrame).
split.
{ intros ev E;pose proof(proj1(proj1 Sh))as A;unfold YD in E,A;rewrite A in E;injection E as <-.
pose proof(proj1 Ss)as(_ & Rp & _).
destruct(YfW _ _ _ _ _ Path)as(z & Snap & Same).
destruct(YSD post z rec(proj1 Ms)Rp Snap)as(_ & Keep).
pose proof(proj1 Se)as(Ee & Ce & Em & _).
pose proof(proj2(Yag8 en mid child rec v Me Em Ee Ce Fr Gap Qe Body))as Protect.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(O:forall i,i<=232 ->w2n(child+n2w i)%w=w2n child+i)
by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall i,i<=32 ->(child+n2w 112)%w<>(rec+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite O in Eq by lia.
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Outside:Yen child rec(child+n2w 112)%w).
{ split;[|apply Away;lia]. intros i I Eq;apply(f_equal w2n)in Eq.
rewrite !O in Eq by(cbn in I;intuition lia);cbn in I;intuition lia. }
unfold Yj;rewrite(f_equal(@memory 64 _)HFrame:memory head=memory mid),Protect by exact Outside.
rewrite(f_equal(@memory 64 _)EnFrame:memory en=memory launch),(f_equal(@memory 64 _)Frame0:memory launch=memory launch0).
rewrite <-(f_equal fst Same:memory z=memory launch0);apply Keep,Away;lia. }
split.
- exists child,rec;exact(conj Fr(conj Low(conj Gap(proj1 Sh)))).
- split.
+ intros ev E;pose proof(proj1(proj1 Sh))as A;unfold YD in E,A;rewrite A in E;injection E as <-;exact(proj2 Sh).
+ refine(conj _(conj _ _));swap 1 2.
{ intros ev E;pose proof(proj1(proj1 Sh))as A;unfold YD in E,A;rewrite A in E;injection E as <-.
exists(n2w 0);split;[|reflexivity].
pose proof(proj1 Se)as(Ee & Ce & Em & _).
assert(Snap:Yj launch0 child 32=Yj post child 32)
by(exact(Yg8L post launch0 child rec(proj1 Ms)Fr Gap(proj1(proj2(proj1 Ss)))Path)).
change(Yj(Yl head)child 32=panSem.Word(n2w 0));rewrite HFrame.
change(Yj mid child 32=panSem.Word(n2w 0)).
rewrite(YgJ6 en mid child rec v Me Em Ee Ce Fr Gap Qe Body).
change(Yj(Yl en)child 32=panSem.Word(n2w 0));rewrite EnFrame,Frame0.
exact(eq_trans Snap Zero). }
all:intros ev r E R;
pose proof(proj1 Sh)as(A & C & _ & StackH);
unfold YD in E,A;rewrite A in E;injection E as <-;rewrite C in R;injection R as <-.
2:{ pose proof(proj1 Ss)as(_ & Rp & _).
destruct(Side rec Rp)as(_ & Packet).
destruct(YfW _ _ _ _ _ Path)as(z & Snap & Same).
destruct(YSD post z rec(proj1 Ms)Rp Snap)as(G & Keep).
pose proof(proj1 Se)as(Ee & Ce & Em & _).
destruct(Yag8 en mid child rec v Me Em Ee Ce Fr Gap Qe Body)as(Keys & Protect).
assert(Mh:mapped head)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Launch Head)).
assert(PH:YbZv head child rec).
{ apply(YcRn post head child rec Packet(Yzc post head Ms Mh)).
- intros low(hp & Hp & Bounds);exists hp;split;[|exact Bounds].
rewrite(f_equal(@globals _ _)HFrame:globals head=globals mid),Keys by(unfold YahX;cbn;auto).
rewrite(f_equal(@globals _ _)EnFrame:globals en=globals launch),G0,<-(f_equal snd Same:globals z=globals launch0),G;exact Hp.
- intros a Where;destruct(Yf1h child rec a Fr Gap Where)as(Outside & Avoid & _).
rewrite(f_equal(@memory _ _)HFrame:memory head=memory mid),Protect by exact Outside.
rewrite(f_equal(@memory _ _)EnFrame:memory en=memory launch),(f_equal(@memory 64 _)Frame0:memory launch=memory launch0).
rewrite <-(f_equal fst Same:memory z=memory launch0);exact(Keep a Avoid). }
destruct PH as(F & (l & Name & Pl & Cap4) & Loc & Data).
exists l;refine(conj F(conj Pl(conj Name _))).
split.
2:{ split;[exact Cap4|]. intros data Start;pose proof(Data l data Name Start);lia. }
intros a Own;destruct(Loc a Own)as[(i & I & ->)|Rng];[|lia].
assert(i<=232)by(cbn in I;intuition lia).
destruct Fr as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact StackH|].
destruct(YepR start head(proj1 M)(Yn _ _ _ _ _ _ Launch Head))as(r0 & R0 & fp & top & Fp & Top & Order).
rewrite C in R0;injection R0 as <-.
pose proof(proj1 Ss)as(_ & Rp & _).
destruct(Side rec Rp)as((base & cap & B & L & Apart) & _).
destruct(YfW _ _ _ _ _ Path)as(z & Snap & Same).
destruct(YSD post z rec(proj1 Ms)Rp Snap)as(_ & Keep).
pose proof(proj1 Se)as(Ee & Ce & Em & _).
pose proof(proj2(Yag8 en mid child rec v Me Em Ee Ce Fr Gap Qe Body))as Protect.
assert(W:forall i,List.In i[8;16;232] ->Yj head child i=Yj post child i).
{ intros i I;destruct(Yaoa child rec(child+n2w i)%w Fr Gap(ex_intro _ i(conj I eq_refl)))as(Outside & High).
unfold Yj;rewrite(f_equal(@memory 64 _)HFrame:memory head=memory mid),Protect by exact Outside.
rewrite(f_equal(@memory 64 _)EnFrame:memory en=memory launch),(f_equal(@memory 64 _)Frame0:memory launch=memory launch0).
rewrite <-(f_equal fst Same:memory z=memory launch0).
apply Keep;intro Eq;rewrite Eq in High;rewrite Yq in High by(pose proof(w2n_lt child);lia);lia. }
exists base,cap,top;rewrite !W by(cbn;auto);exact(conj B(conj L(conj Top(conj(proj2 Order)Apart)))).
Qed.
End Qb4e.

Module QdBc.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import QmN QLi Qaf0 Q9m Qwf QbJ Qo8 QyS Qbt QeM.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qa6.
Import Qkj.
Import QapW.
Import Qb80 QcgX QkO Qlg.
Import QLG Qcg5 QgS Qbh QbhK QFx.
Import Qcrk QhG QU5 QbG.
Import QagQ.
Theorem Yjdy input ctxt s0 k sys fin lower bs pl rows n bo arr ret en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YEJ sys bs pl rows n bo arr ->
w2n YF<=w2n bs ->w2n bs+80<=w2n(YE bs) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys preparation en ->exists mid,evaluate(preparation,en)=(None,mid).
Proof.
intros D start Sys U P Time Run Base Bs Init Floor Lo At.
destruct(Ye14 input ctxt s0 k sys fin lower bs pl rows n bo arr ret D Sys U P Time Run Base Bs Init Floor Lo)
as(after & last & frame & msg & rec & gas & Visit & Exec & _ & _ & _ & _ & _ & _ & _ & finish & fee & value & (post & Path & _) & _).
assert(C:code sys=Yi)by(exact(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)).
assert(after=en)by(exact(YLP sys after en C Visit At));subst after.
exact(YaQG en post(YN _ _ C _ _ At)Path).
Qed.
End QdBc.

Module QdBd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb2 QT Qck Qe3 Qb4 QaQ Qai Qbn QJ Qac Qft Qaa QN QG Qlz.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import Qfd Qe9.
Import QdBc QagQ.
Theorem YhIg input ctxt s0 k b first lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->
reached YaW b(Yh guestFn_process_unchecked_system_transaction)first ->
Yl first=Yl b ->lower<=clock first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
forall fin ret after,
evaluate(Yh guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
reached(Yh guestFn_process_unchecked_system_transaction)first Yax after ->
exists mid,evaluate(preparation,after)=(None,mid).
Proof.
intros D start At First Frame Cut U P.
pose proof(Yn _ _ _ _ _ _ At First)as Root.
destruct(YajB input ctxt s0 k first lower D Root Cut U P)
as(b0 & f0 & hdr & bo & arr & pl & rows & n & bs & At0 & _ & Frame0 & _ & J0 & Input & KeyEnd & Head & I0 & B0).
assert(b0=b)by exact(YfZ start b0 b(evaluate_decls_functions _ guestAst s0 D)At0 At);subst b0.
assert(F:Yl first=Yl f0)by congruence.
assert(Journal:YEB first bo arr(n2w 0)).
{ change(YEB(Yl first)bo arr(n2w 0));rewrite F;exact J0. }
assert(Initial:YrC first bs).
{ change(YrC(Yl first)bs);rewrite F;exact I0. }
assert(Builder:YTn first(w2n arr+128)).
{ change(YTn(Yl first)(w2n arr+128));rewrite F;exact B0. }
pose proof(YmH input ctxt s0 k first _ first D(Yn _ _ _ _ _ _ At First)(reached_root _ _))as Key.
pose proof(Ybwg b first hdr bs pl rows n bo arr Frame Input Initial KeyEnd Head Key Journal Builder)as Group.
pose proof(proj1(proj2 Initial))as KeyLo.
intros fin ret after Run Time Visit.
pose proof Input as(_ & Bs & Lo & Fit & Rlo & Rhi & _).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp & key & journal & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & _ & Owner & Slot & Floor & _).
rewrite B in Owner;injection Owner as <-.
exact(Yjdy input ctxt s0 k first fin lower bs pl rows n bo arr ret after
D Root U P Time Run ltac:(lia)B Group Floor KeyLo(Yn _ _ _ _ _ _ Visit(YpP after))).
Qed.
End QdBd.

Module QdBe.
Import QlT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbaR Qa0X Qbpc QaO6 Qb7 Qem QbX Qas QCy Qfc Qft QfU Qjn QFx QagH Qadv QaeK QY Qbq Qb1 QbJ Qbt QaQ Qa6 QbR Qai QaB Qac QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QbfU QbfV Qblm Qbln QaE Qau Qbl QNI QaA QcP QbC QDw Q4B Qa8g Qsw QaI Qkj Qyu QiN QkV QZ.
Import Qrk.
Open Scope N_scope.
Import QbzW.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import Qbm8.
Import QbCN.
Import QbXh QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QbzV QbYs QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66.

 

Import Qaq.

 
Import QcID Qb3S QaaO Q7u.
Theorem YkRq input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y6h sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,
YLk after tx log address /\fresh_keep_h sys after tx /\
Ya after(strlit "msg")msg /\Ybx after msg /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys YeX before /\Ya before(strlit "out")packet /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last /\clock fin=clock last /\
Ya sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
Yj after msg 24=Word target /\memory after target=memory sys target /\
system_builder_geometry sys bs tx arr buf floor /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(YRF bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->
YRF bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\
(forall a,YA tx 72 a ->memory before a=memory tailfin a) /\
(YAL false after after tailfin(ValWord child) /\
YaV after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ynj after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(exists launch,reached Yax after prepared launch /\YFl launch tx log address /\fresh_keep_h sys launch tx /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YD launch child /\
YaR launch bs tx msg fence first owns /\
Ynj launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target))
\/ exists raised dispatch ended val finish post end_ YHB,
(raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\
reached Yax after YaF dispatch /\
Ynj dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj dispatch msg 152 first /\
reached YaF dispatch YvJ post /\
evaluate(YvJ,post)=(Ydq raised val,end_) /\
Yl ended=Yl end_ /\Yl finish=Yl ended /\
YAL raised after finish tailfin(ValWord child) /\
Ya post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some YHB /\
YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ynj post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaj post msg 152 first /\
Yc8 post child msg /\
YaR post bs tx msg fence first owns /\
Ydso post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns /\
(raised=false ->
YaR finish bs tx msg fence first owns /\
Ynj finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached Yax after prepared launch /\YFl launch tx log address /\fresh_keep_h sys launch tx /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YD launch child /\
YaR launch bs tx msg fence first owns /\
Ynj launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\
(raised=true ->
YaR tailfin bs tx msg fence first owns /\
Ynj tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Ybx tailfin msg /\fresh_keep_h sys tailfin tx)).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(YaR mid bs tx msg fence first owns ->
Ynj mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaR returned bs tx msg fence first owns /\
Ynj returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YA tx 72 a ->memory returned a=memory mid a) /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop).
destruct(YgFB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit
(Ye12 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))
as(after & tailfin & child & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & address & AF & TA & MsgA & WarmA & Journal & A & T & B & OutWord & R & Ef & Cl & Target & Lo & Hi & Op & Saved & Geo & (mid & returned & Mid & Frame & Result & Keep & Fit & Span96) & Cases).
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,dir,floor,fence,first,target,stop,address.
split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|].
refine(conj Journal(conj A(conj T(conj B(conj OutWord(conj R(conj Ef(conj Cl(conj Target(conj Lo(conj Hi(conj Op(conj Saved(conj Geo(conj Fit(conj Span96(conj _(conj _ Cases)))))))))))))))))).
2:{ intros a0 A0;change(memory(Yl before)a0=memory(Yl tailfin)a0);rewrite Frame,<-Mid;exact(Keep a0 A0). }
intro Layout.
destruct(YaF3 bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)tailfin mid Mid Layout)as(Tables & Catalog).
exact(YaF3 bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)returned before Frame(Result Tables Catalog)).
Qed.
End QdBe.

Module QdBf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb2 QY QT QU QaQ Qai Qaf QJ Qac Qft Qaa QN Qar QG QU5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import Qaci QcGQ QU5 QagQ.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhIh input ctxt s0 k b sys fin lower rv after msg post:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->
reached YaW b body sys ->Yl sys=Yl b ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
reached body sys Yax after ->Ya after(strlit "msg")msg ->
reached Yax after prepared post ->
Yj post msg 152=Yj after msg 152 /\Yj post msg 160=Yj after msg 160.
Proof.
intros D start At Entry Frame U P Ord SysRun After Msg Path.
pose proof(evaluate_clock _ _ _ _ SysRun)as Clock.
destruct(Yeco input ctxt s0 k b sys lower D At Entry Frame ltac:(lia)U P)
as(bo & arr & pl & rows & n & bs & Input & Journal & Rows).
destruct(Rows fin rv SysRun Ord)as(en & last & child & m & te & before & returned & out & tx & log & builder & operand & InitialGas & Credit & Target & CodeAtOpen & Test & Site & Run & (Ch & Name) & Layout & Packet & Link & Empty & (Order & Floor) & Block & (fence & first & G & Ix & hp & other & Hp & Linked & Links & (a & z & Both & LA & LB) & Sa & Sb) & (Inputs & Handle) & Inc).
pose proof(Yn _ _ _ _ _ _ At Entry)as Sys.
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)as C.
assert(en=after)by(eapply YLP;[exact C|eapply Yn;[exact Site|apply YpP]|eapply Yn;[exact After|apply YpP]]).
subst en;unfold Ya in Name,Msg;rewrite Msg in Name;injection Name as <-.
destruct(YaQG after post(YN _ _ C _ _ After)Path)as(mid & Prep).
assert(Mid:reached Yax after prepared mid).
{ change(reached(Seq Skip(Seq preparation prepared))after prepared mid). eapply reached_child;[|exact(seq_right_run _ _ _ _ Prep)].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(mid=post)by(exact(Yaif sys mid post C(Yn _ _ _ _ _ _ After Mid)(Yn _ _ _ _ _ _ After Path)));subst mid.
destruct Both as(A & B & Bytes & _ & Ta & Tz & _).
destruct Links as(La & Lz);rewrite La in A;rewrite Lz in B.
destruct Linked as(x & y & RowsM & _).
inversion RowsM as[|? ? ? ? Ra Rest];subst;inversion Rest as[|? ? ? ? Rz End];subst.
destruct Ra as((_ & Wa) & _),Rz as((_ & Wz) & _).
change(Yj after msg 152=Word(Yv x))in Wa.
change(Yj after msg 160=Word(Yv y))in Wz.
assert(Wa':Yj after msg 152=Word(Yv a)).
{ rewrite A;change(Yj after msg 152=Word(theWord(Yj after msg 152)));rewrite Wa;reflexivity. }
assert(Wz':Yj after msg 160=Word(Yv z)).
{ rewrite B;change(Yj after msg 160=Word(theWord(Yj after msg 160)));rewrite Wz;reflexivity. }
assert(Time:lower<=clock(snd(evaluate(body,sys))))by(rewrite SysRun;exact Ord).
destruct(YdM0 152(or_introl eq_refl)input ctxt s0 k sys after post lower child msg te bs pl rows n bo arr tx log builder fence first hp a D Sys After U P Time Layout Link Empty Inputs G Order Floor Handle Ta Wa' Hp ltac:(intros;lia)Prep)
as(_ & _ & _ & _ & _ & _ & _ & KeepA & _).
destruct(YdM0 160(or_intror eq_refl)input ctxt s0 k sys after post lower child msg te bs pl rows n bo arr tx log builder fence first hp z D Sys After U P Time Layout Link Empty Inputs G Order Floor Handle Tz Wz' Hp ltac:(discriminate)Prep)
as(_ & _ & _ & _ & _ & _ & _ & KeepZ & _).
exact(conj(eq_trans KeepA(eq_sym Wa'))(eq_trans KeepZ(eq_sym Wz'))).
Qed.
End QdBf.

Module Qckx.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QY QcD QOD QcP Qaq QZ Qa4 Qe0 Qbm Qng QaT Qa9 Qar QaO QdR Qae Qh6.
Import ListNotations.
Open Scope N_scope.

Definition Ycpu {F}(head:state 64 F)tx:Prop:=
YfH head tx(Build_record_table 24 52 56 32) /\
YfH head tx(Build_record_table 56 20 24 8).

Lemma Yjbq {F}(mid head:state 64 F)bs tx msg fence first owns lo hi:
records_in_order mid tx lo hi tx_rows ->
YaR head bs tx msg fence first owns ->
(forall j,List.In j[24;56] ->Yj head tx j=Yj mid tx j) ->
(forall j tab,List.In j[24;56] ->Yj mid tx j=panSem.Word tab ->
w2n tab+88<=scratchStart ->Yj head tab 56=Yj mid tab 56) ->
Ycpu head tx.
Proof.
intros Init(hp & old & fresh & warm & Ptr & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _)Slot Header.
change(w2n Yy)with scratchStart in Limit.
assert(Find:forall r,List.In r tx_rows ->List.In(record_offset r)[24;56] ->
YfH head tx r).
{ intros r Mem Off.
destruct(YkAj mid tx _ _ _ Init r Mem)as(tab & Before & Empty).
destruct(Ybg head tx _ fresh r Tx Mem)as(xs & q & ys & Eq & ((_ & Field) & _)).
assert(Member:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1(proj1 Group q Member))as(Base & Width & Stride & Contents).
assert(Seg:YV q(Yv q)88)by(left;split;reflexivity).
destruct(YgU head hp _ _ _ _ Contents Base Stride _ _ Seg)as(_ & _ & End).
exists hp,q;split;[exact Ptr|split;[exact Field|split]].
- exact(conj Base(conj Width(conj Stride(YJM _ _ _ _ _ _ Contents)))).
- left;rewrite Slot,Before in Field by exact Off;injection Field as EqTab;subst tab.
unfold Yd5;rewrite(Header _ _ Off Before ltac:(lia));exact Empty. }
split;apply Find;cbn[tx_rows List.In record_offset];tauto.
Qed.
End Qckx.

Module Qcky.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QJ Qaf.
Import Qah Qax QZd QaBA QgM Qc1 Qft QaQ Qbk.
Open Scope N_scope.

Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

 
Fixpoint mentions(f:funname)(p:prog 64):bool:=match p with
|Seq a b|If _ a b=>mentions f a || mentions f b
|While _ b|Dec _ _ _ b=>mentions f b
|DecCall _ _ g _ b=>bool_decide(g=f) || mentions f b
|Call k g _=>bool_decide(g=f) || match k with Some(_,Some(_,(_,b)))=>mentions f b |_=>false end
|_=>false end.
Definition YcEn:=outside_names(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";
"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";
"validate_transaction";"verify_stateless_new_payload"]).
Definition Yeu8:=outside_names(map strlit
["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";
"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";
"verify_stateless_new_payload"]).
Example ts_checks:
forallb(Qah.entry_ok(strlit "ts")YcEn)(functions guestAst)=true /\
keeps_key(strlit "ts")YcEn YbRj=true /\keeps_key(strlit "ts")YcEn Yax=true /\
excludes_site driver_mark outside_driver Qc1.fresh_tx_call=true /\
forallb(YaE(mentions(strlit "run_frames"))Yeu8)(functions guestAst)=true /\
excludes_site(mentions(strlit "run_frames"))Yeu8 Qc1.fresh_tx_call=true /\
mentions(strlit "run_frames")Yax=true /\mentions(strlit "run_frames")body=false /\
driver_mark driver=true /\driver_mark body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YhkA {F}(first mid u:state 64 F)q:
code first=Yi ->evaluate(Qc1.fresh_tx_call,first)=(None,mid) ->reached body first q u ->
(driver_mark q=true /\driver_mark body=false \/mentions(strlit "run_frames")q=true /\mentions(strlit "run_frames")body=false) ->
reached YbRj mid q u /\FLOOKUP(globals u)(strlit "ts")=FLOOKUP(globals mid)(strlit "ts").
Proof.
intros C Fresh R Mark.
destruct ts_checks as(Closed & Rest & _ & FreshD & ClosedF & FreshF & _).
assert(Cm:code mid=Yi).
{ refine(YN _ _ C _ _(_:reached(Seq Qc1.fresh_tx_call YbRj)first YbRj mid)).
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
rewrite YEk in R.
destruct(rs_seq _ _ _ _ _ R)as[(Eq & _)|[Inside|(m & Em & Rr)]].
- exfalso;rewrite Eq,<-YEk in Mark;destruct Mark as[(A & B)|(A & B)];congruence.
- exfalso;destruct Mark as[(A & _)|(A & _)].
+ pose proof(YaT driver_mark outside_driver(proj1 driver_unique_tables)_ first q u C FreshD Inside);congruence.
+ pose proof(YaT(mentions(strlit "run_frames"))Yeu8 ClosedF _ first q u C FreshF Inside);congruence.
- rewrite Fresh in Em;injection Em as <-.
split;[exact Rr|exact(proj2(Yam(strlit "ts")YcEn Closed YbRj mid q u Cm Rest Rr))].
Qed.
Corollary YlDy {F}(first mid head:state 64 F):
code first=Yi ->evaluate(Qc1.fresh_tx_call,first)=(None,mid) ->reached body first driver head ->
FLOOKUP(globals head)(strlit "ts")=FLOOKUP(globals mid)(strlit "ts").
Proof.
intros C Fresh R;destruct ts_checks as(_ & _ & _ & _ & _ & _ & _ & _ & Dm & Db).
exact(proj2(YhkA first mid head driver C Fresh R(or_introl(conj Dm Db)))).
Qed.
End Qcky.

Module QdBg.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import QY Qckx.
Import ListNotations.
Open Scope N_scope.

Import string.
Import mlstring.
Import Parameters.
Import Qae.
Import QcP Qeu QZ QtA Qaq.
Import Ast.
Import QaBA QaB Q17 Qc1 Qcky QbzW QQ Qaf QG QJ QN QT.
Import QaQ QlT.
Local Opaque Yi guestAst evaluate.
Theorem Yi1y {F}(start sys fin after prepared_state head:state 64 F)rv bs tx msg fence first owns:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),fin) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->
YaR head bs tx msg fence first owns ->
fresh_keep_h sys prepared_state tx ->
(forall a,w2n a+8<=scratchStart ->memory head a=memory prepared_state a) ->
Ybx after msg ->
Yj prepared_state msg 152=Yj after msg 152 /\Yj prepared_state msg 160=Yj after msg 160 ->
(Ybx head msg /\YbT head tx) /\Ycpu head tx.
Proof.
intros M Base Sys Run Driver Tables K Low Warm(A & B).
pose proof(YN _ _(proj1 M)_ _ Sys)as C.
rewrite YEk in Run,Sys.
destruct(YaB Qc1.fresh_tx_call YbRj sys fin rv eq_refl Run)as(mid & Fresh & _).
assert(Visit:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|apply seq_left_run]. }
destruct(Ybx1 start sys mid M Base Visit Fresh)as(tx0 & Ts & Fields).
pose proof Tables as(hp & _ & _ & _ & _ & _ & High & _ & Tx & Fence & Msg & Bound & _ & T & _).
rewrite(YlDy sys mid head C Fresh Driver),Ts in T;injection T as <-.
change(w2n Yy)with scratchStart in High.
assert(Fit:scratchStart<dimword 64)by(vm_compute;reflexivity).
split.
2:{ destruct(Ycxn start sys mid M Base Visit Fresh)as(base & stop & Slot & _ & _ & _ & Init).
rewrite Ts in Slot;injection Slot as <-.
refine(Yjbq mid head bs tx0 msg fence first owns _ _ Init Tables _ _).
- intros j I;assert(J:j<=56)by(cbn[List.In]in I;lia).
unfold Yj;rewrite Low by(rewrite Yq by lia;lia).
apply(K mid Fresh);left;unfold YA;rewrite Yq by lia;lia.
- intros j tab I Cell End.
unfold Yj;rewrite Low by(rewrite Yq by lia;lia).
apply(K mid Fresh);right;exists j,tab;split;[cbn[List.In]in I|-*;tauto|split;[exact Cell|]].
unfold YA;rewrite Yq by lia;lia. }
split.
- apply(YqU prepared_state head msg ltac:(lia));[intros a[_ End];apply Low;lia|].
change(w2n msg+176<=w2n(theWord(Yj prepared_state msg 152)) /\w2n(theWord(Yj prepared_state msg 152))+88<=w2n(theWord(Yj prepared_state msg 160))).
rewrite A,B;exact Warm.
- apply(Yhg mid head tx0 Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;rewrite Low by(rewrite Yq by lia;lia).
apply(K mid Fresh);left;unfold YA;rewrite Yq by lia;lia.
Qed.
End QdBg.

Module QdBh.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Import QIp Qh9 Qa2 Qbv Qdu Qek QY QU Qaf.
Import QaS5 Qbrd QXb ProtectedGlobal.
Import QbCW QbSG Qbzh Qv2 QbGl QbfZ Qh8 Qep QaWO QbE Qbj Qa5 Qca QaQ Qa1 QgZ.
Import panLang.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Qcf Qni Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x QBL.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QbNZ QbCV Qqr Qr9 Qx9 QboX Qbh.
Import finite_map alist.
Import extra.
Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QKa QY.
Import Q7Q QbD Qam.
Import Qcz Qak.

Import Qdu Qeh Qa1 Qca Qek Qbj Qok Qbi Qaa.
Import QaH QAI QagB Qac QaK Qay QfD Qag.
Import QLA.
Import QpY Qh8 Qkc QaN Qce Qah Qav.
Import QiR QaY QbN Qbd Qep QaC QqQ.
Import Qa1R QbXw Qoc QGF QcO QIh.
Import QbN3 QyC QbfZ.
Import QaS5 QbCW QuV QaKA.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QJ Qao QU QyX Qae Qat Qa0 Qik Qdl QbD QjK Qd9 Qro QdP Qcw Qkp.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QbA Qap QkV Qax Qbt QGT QN Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ.

Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import Qx2 QF7.
Import QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import Qi8 QxC QL3 Qj8.
Import QN2 QMm QNN QOQ QQO Qbre QFG QCH QBQ QBf Qr3 Qep.
Import QaWO QOZ QNE QMV QGG Qim QEF QapY QFW Qaq QrK QZ Qbo.
Import Qv2.
Import QIp Q6D Qaoq.
Import QuV QaKA QcFh Qb9x QyC.

Import FlooredDriverReturn QbN5 QaaO Qa8k QaA.

 
Theorem Yk4M {F}(head last tailfin:state 64 F)rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo lower:
let P:=fun x:state 64 F=>YjE x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo in
mapped head ->YcR head bs pl rows n bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n floor<=w2n first ->w2n bs+80<=w2n log ->
YFl head tx log address ->
(forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) ->
~Yato a ->P a ->P b) ->
(forall a ep fin,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->
reached Ybv a YfB ep ->P ep ->evaluate(YfB,ep)=(None,fin) ->P fin) ->
evaluate(driver,head)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yl tailfin=Yl last ->
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(YoH,ep)=(None,fin) /\Yl tailfin=Yl fin.
Proof.
intros P M Tables Low Fit Before Seed Other Child Run Time Exit.
destruct(YdVR head bs pl rows n bo arr tx floor log kbuf address builder msg fence first Tables Low Fit Seed)
as(hp & os & fs & ws & J & Cap & Dir & Targets & Layout & Owners & Ext & Reg).
assert(Start:P head).
{ exists nil;split;[|apply Yb6u].
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]]. }
destruct Seed as(_ & Addr & After & _).
assert(Log:YR bs pl rows n bo arr tx log builder fence first log YH).
{ left;left;right;right;right;left;right;split;reflexivity. }
unfold sourceBase in Low.
destruct(YiOf bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo
ltac:(lia)Addr ltac:(lia)Log Before After head last rv lower M Start Other Child Run Time)as[H|(ep & fin & Me & Pe & Eval & Fr)].
- left;exact(YXC last tailfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit H).
- right;exists ep,fin;exact(conj Me(conj Pe(conj Eval(eq_trans Exit Fr)))).
Qed.
End QdBh.

Module QdBi.
Import QaA.
Import QaQ.
Import QaW.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.

Import Parameters.
Import Qam QQ.
Import Qaa QG.
Import SourceSemantics.
Import Qab Qaj QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU.
Import Qab Qam.
Import QaB.
Import Qac.
Import alignment.



Import QbF QhH QjD QeG Qbs Qcl QaQ QbK QaE.
Import QbN5 QaaO QdBh QuV Qa1R Qa1 QaK Qh8 Qoc Qbq Qb1.
 
Import QaCi Qa5E Qava QcP Q4B Qas QaA.
Theorem Yknt input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor(owns:word 64->N->Prop)msg fence first address lo tailfin:
let P:=fun x:state 64 HostMemory.HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycq s ->lower<=clock s ->YD s child ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YRF bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)s ->
evaluate(Ycq,s)=(Some(panSem.Return(ValWord child)),t) ->
YjC s child ->YFl s tx log address ->
sourceBase<=w2n bs ->w2n bs+80<=w2n log ->lower<=clock t ->Yl tailfin=Yl t ->
exists head last out,reached Ycq s driver head /\evaluate(driver,head)=(Some(panSem.Return out),last) /\
Yl tailfin=Yl last /\YFl head tx log address /\
YRF bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head /\
(forall a,w2n a+8<=scratchStart ->memory head a=memory s a) /\
((forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) ->
~Yato a ->P a ->P b) ->
(forall a ep fin,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->
reached Ybv a YfB ep ->P ep ->evaluate(YfB,ep)=(None,fin) ->P fin) ->
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(YoH,ep)=(None,fin) /\Yl tailfin=Yl fin).
Proof.
intros P D start U Saved Site Time Ev Cover Catalog Run Quiet Seed Low Before Cut Back.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YUF input ctxt s0 k lower s child D U Saved Site Time Ev)as(rec & Fr & Cur & Floor & Gap).
destruct(YaB start_call YDi s t _ eq_refl Run)as(next & Call & Tail).
destruct(YcW s next None _ _ Call)as(p & ls & sh & rv & mid & Ent & Body & End & _).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Ren:reached Ycq s(Yh guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached Ycq s YDi next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaB drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back & Drive & Ret).
destruct(YcW next back None _ _ Drive)as(q & ds & rt & out & last & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached Ycq s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:Yl t=Yl back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _ <-;reflexivity|discriminate Ret]).
assert(EmptyE:Ybd en)by(exact(YeD input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D(Yn _ _ _ _ _ _ Site Ren)ltac:(cbn;auto))).
assert(In:Yl en=Yl s)by reflexivity.
pose proof(@YaF3 _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
(w2n fence)s en In Catalog)as Beg.
pose proof(Ykol en mid child rec rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
Cover Ms EmptyE Ev Cur Fr Floor Gap Quiet(proj1 Beg)(proj2 Beg)Body)as Started.
assert(AtHead:Yl head=Yl mid)by exact End.
pose proof(@YaF3 _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
(w2n fence)mid head AtHead Started)as Joint.
pose proof(YzY head bs tx msg fence first owns _ Cover(proj1 Joint))as Tables.
assert(Empty:Ybd s)by exact(YeD input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:YdJ child)by(apply YkS;rewrite<-(proj2 Ms);apply(Yca s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(YggO s next head child rec tx log address Ms Ev Cur Floor Gap Cells Empty Quiet Call eq_refl Seed)as HeadSeed.
pose proof(YaN _ _ _ _ Rhead)as Bound;rewrite Run,Dr in Bound;cbn[snd]in Bound.
pose proof(eq_trans Back(eq_trans Last Exit))as Final.
exists head,last,out;split;[exact Rhead|split;[exact Dr|split;[exact Final|split;[exact HeadSeed|]]]].
split;[exact Joint|]. split.
- exact(proj1(Qad4.Yb2l s next child rec Ms Ev Cur Floor Gap Cells Empty(or_introl Quiet)Call)).
-
intros Other Child;exact(Yk4M head last tailfin out bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo lower
(path_mapped _ _ _ _ Ms Rhead)Tables Low(N.le_refl _)Before HeadSeed Other Child Dr ltac:(lia)Final).
Qed.
End QdBi.

Module QcbI.
Import Qga.
Import Q8w.
Import Qk7.
Import Qb4e QbQ.
Import QdBd QdBe.
Import QdBf QdBg Qeu Qaj Qau.
Import QlT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbC QcP QagH Qas QeG Qcl QbNQ QjD Qai QbR QaW QbJ Qft QY QaQ QU QkV QaE Qaa Qac QN QT Qaf QJ QQ QG.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Import Qava QaCi.
 

Import Qaq.
 
Import QbzW QbNQ QaQ Qcl.
Import QaaO Q7u Q4B QaDs Qbl.
Import Qbur QdBi Q7E QjN QuV Qa1 QaK Qoc Qh8 Qa1R Qb2.
 
Import QaM Qa5F QcO.
Import Qckx.
Theorem YfYP input ctxt s0 k out beacon sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW beacon ->
reached YaW beacon body sys ->Yl sys=Yl beacon ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y6h sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,
YLk after tx log address /\fresh_keep_h sys after tx /\
Ya after(strlit "msg")msg /\Ybx after msg /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys YeX before /\Ya before(strlit "out")packet /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last /\clock fin=clock last /\
Ya sys(strlit "target")target /\system_builder_geometry sys bs tx arr buf floor /\
w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop /\
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(YRF bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->
YRF bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\
(forall a,YA tx 72 a ->memory before a=memory tailfin a) /\
(exists launch launched head final ret,
reached Yax after Ycq launch /\
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) /\
YjC launch child /\YD launch child /\YaR launch bs tx msg fence first owns /\
reached Ycq launch driver head /\evaluate(driver,head)=(Some(panSem.Return ret),final) /\
Yl tailfin=Yl final /\YFl head tx log address /\
YRF bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head /\(Yce head /\(forall ev,YD head ev ->Yab head ev) /\Y15 head /\((forall ev,YD head ev ->Ydp head ev) /\YHx head) /\(forall ev,YD head ev ->Yj head ev 112=panSem.Word msg)) /\
(Ybx head msg /\YbT head tx) /\Ycpu head tx /\
let Live:=fun x:state 64 HostMemory.HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in
((forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) ->
~Yato a ->Live a ->Live b) ->
(forall a ep fin,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->
reached Ybv a YfB ep ->Live ep ->evaluate(YfB,ep)=(None,fin) ->Live fin) ->
Live tailfin \/exists ep fin,mapped ep /\Live ep /\evaluate(YoH,ep)=(None,fin) /\Yl tailfin=Yl fin)).
Proof.
intros D start Beacon Enter BSFrame Out Site U P Time Run Catalog Cell.
destruct(YkRq input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Time Run Catalog Cell)as(after & tailfin & child & msg & before & last & packet & tx & log & buf & directory & floor & fence & first & target & stop & address & AF & TA
& MsgA & WarmA & JournalName & After & Tail & Before & Packet & Incorporate & End & Clock & TargetName & TargetLow & TargetNear & TargetAtChild & TargetRead & Builder & Fit & Span96 & PacketPublish & TxKeep & Prep).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof AF as(AFit & LF0 & _).
assert(B80:w2n bs+80<=w2n log).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tsys.
exact(Ydb0 input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log D Out Site ltac:(lia)U P Catalog Builder JournalName). }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop,address;split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|];split;[exact JournalName|].
split;[exact After|split;[exact Tail|split;[exact Before|split;[exact Packet|split;[exact Incorporate|split;[exact End|split;[exact Clock|]]]]]]].
split;[exact TargetName|split;[exact Builder|split;[exact Fit|split;[exact Span96|split;[exact PacketPublish|split;[exact TxKeep|]]]]]].
assert(Cut:lower<=clock tailfin).
{ pose proof(YaN _ _ _ _ After)as H;rewrite Run,Tail in H;cbn[snd]in H;lia. }
assert(Un:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
assert(Ready:
(exists s,reached Yax after prepared s /\YFl s tx log address /\fresh_keep_h sys s tx /\
evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),tailfin) /\
YD s child /\YaR s bs tx msg fence first owns /\
Ynj s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after s child msg /\
(Yj s msg 168=Word(n2w 1) \/memory s target=memory after target)) ->
(exists launch launched head final ret,
reached Yax after Ycq launch /\
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) /\
YjC launch child /\YD launch child /\YaR launch bs tx msg fence first owns /\
reached Ycq launch driver head /\evaluate(driver,head)=(Some(panSem.Return ret),final) /\
Yl tailfin=Yl final /\YFl head tx log address /\
YRF bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head /\(Yce head /\(forall ev,YD head ev ->Yab head ev) /\Y15 head /\((forall ev,YD head ev ->Ydp head ev) /\YHx head) /\(forall ev,YD head ev ->Yj head ev 112=panSem.Word msg)) /\
(Ybx head msg /\YbT head tx) /\Ycpu head tx /\
let Live:=fun x:state 64 HostMemory.HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in
((forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) ->
~Yato a ->Live a ->Live b) ->
(forall a ep fin,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->
reached Ybv a YfB ep ->Live ep ->evaluate(YfB,ep)=(None,fin) ->Live fin) ->
Live tailfin \/exists ep fin,mapped ep /\Live ep /\evaluate(YoH,ep)=(None,fin) /\Yl tailfin=Yl fin))).
{ intros(s & At & Seed & TxS & Actual & Child & Group & Bound & (Link & Flag & Code) & Operand).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ After At)))as Root.
destruct(YgP _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Actual)
as(launch & launched & Path & Visit & _ & Call).
pose proof(evaluate_clock _ _ _ _ Actual)as STime.
pose proof(YaN _ _ _ _ Visit)as LTime;rewrite Actual,Call in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Call)as Earlier.
destruct(Ylfz input ctxt s0 k lower s launch bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns D Un Pn Root ltac:(lia)Path Cover Group Bound)as(Names & LaunchTables & LaunchCatalog).
assert(LaunchTime:lower<=clock launch)by lia.
assert(Active:YD launch child)by(unfold YD;now rewrite Names).
assert(SeedLow:YFl launch tx log address /\(forall a,w2n a+8<=scratchStart ->memory launch a=memory s a)).
{ destruct(YUF input ctxt s0 k lower launch child D Un Pn
(Yn _ _ _ _ _ _ Root Visit)LaunchTime Active)as(recL & FrL & CurL & FloorL & GapL).
assert(BoundRecL:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord recL))by(now rewrite Names in CurL).
assert(RoomL:w2n child+280<=dimword 64).
{ destruct(YsU child FrL)as(HL & _).
change scratchEnd with 2965299200 in HL;change(dimword 64)with 18446744073709551616;lia. }
assert(CL:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ CL _ _ Root)as CsL.
assert(LowMem:forall a,w2n a+8<=scratchStart ->memory launch a=memory s a)
by(intros a La;exact(YkeW s launch recL CsL BoundRecL FloorL ltac:(lia)Path a ltac:(lia))).
split;[|exact LowMem]. exact(Ye5B s launch tx log address Seed(fun k _=>f_equal(fun g=>FLOOKUP g k)Names)(YbN _ _ _ _ Visit)LowMem). }
destruct SeedLow as(SeedL & LowL).
pose proof(Yn _ _ _ _ _ _ Root Visit)as ToLaunch.
pose proof(evaluate_clock _ _ _ _ Run)as SysTime.
pose proof(Ydvz input ctxt s0 k sys lower target beacon D Beacon Enter BSFrame TargetName ltac:(lia)U P
Ycq launch ToLaunch)as Miss.
assert(Quiet:YjC launch child).
{ destruct(YUF input ctxt s0 k lower launch child D Un Pn
(Yn _ _ _ _ _ _ Root Visit)LaunchTime Active)as(rec & Fr & Cur & Floor & Gap).
assert(BoundRec:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Names in Cur).
assert(Room:w2n child+280<=dimword 64).
{ destruct(YsU child Fr)as(H & _).
change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
pose proof Group as(hp & old & fresh & warm & _ & _ & High & BsEnd & TxEnd & Fence & MsgEnd & WarmEnd & _).
change(w2n hp<=scratchStart)in High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C0 _ _ Root)as C.
apply(Ye9m s launch child rec msg target C BoundRec Floor Gap Room
ltac:(lia)ltac:(lia)Path Link Flag).
destruct Code as[Disable|To];[now left|].
destruct Operand as[Disable|Preserved];[now left|].
right;split;[now rewrite To|intro Held;exact(Miss(eq_trans Held(eq_trans Preserved TargetRead)))]. }
destruct(Yjy _ _ _ _ _ Path _ _ Call)as(z & Back & Framed).
rewrite Actual in Back;injection Back as <-.
pose proof(YaN _ _ _ _ Visit)as T;rewrite Actual,Call in T;cbn[snd]in T.
destruct(Yknt input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf cell directory floor owns msg fence first address(w2n packet+96)tailfin
D Un Pn ToLaunch LaunchTime Active Cover(conj LaunchTables LaunchCatalog)
Call Quiet SeedL ltac:(lia)B80 ltac:(lia)Framed)as(head & final & ret & PathH & RunH & Fr & ReadyH & Joint & LowH & Cases).
pose proof(YeD4 input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell s launch launch launched child head
D U P Out Site(Yn _ _ _ _ _ _ Out Site)Time Run
(YaC9 sys bo arr pl rows n bs cell Catalog)Cell
(Yn _ _ _ _ _ _ After At)ltac:(lia)Path eq_refl
(Yn _ _ _ _ _ _ After(Yn _ _ _ _ _ _ At Visit))LaunchTime Active Quiet Call PathH)as(Slot & P1 & P2 & P3 & P4).
assert(SlotHead:forall ev,YD head ev ->Yj head ev 112=panSem.Word msg)
by(intros ev E;rewrite Slot by exact E;exact Link).
pose proof(conj P1(conj P2(conj P3(conj P4 SlotHead))))as Placed.
pose proof(YhIh input ctxt s0 k beacon sys fin lower rv after msg s D Beacon Enter BSFrame U P Time Run After MsgA At)as Access.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(Yi1y start sys fin after s head rv bs tx msg fence first owns M(Yad _ _ _ D)
(Yn _ _ _ _ _ _ Out Site)Run(Yn _ _ _ _ _ _ After(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit PathH)))
(proj1 Joint)TxS(fun a K=>eq_trans(LowH a K)(LowL a K))WarmA Access)as(Orders & Marks).
exists launch,launched,head,final,ret;exact(conj(Yn _ _ _ _ _ _ At Visit)(conj Call(conj Quiet(conj Active(conj LaunchTables(conj PathH(conj RunH(conj Fr(conj ReadyH(conj Joint(conj Placed(conj Orders(conj Marks Cases))))))))))))). }
destruct Prep as[(_ & _ & _ & Normal)|(raised & dispatch & ended & val & finish & post & end_ & YHB &
RaisedReturn & ToDispatch & _ & _ & ToPost & Raised & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Normal & Exn)].
- exact(Ready Normal).
- destruct raised.
+ pose proof(evaluate_clock _ _ _ _ Run)as Ct.
destruct(YhIg input ctxt s0 k beacon sys lower D Beacon Enter BSFrame ltac:(lia)U P
fin rv after Run Time After)as(mid & Ok).
pose proof(eq_trans(eq_sym Ok)(RaisedReturn eq_refl))as Bad;discriminate Bad.
+ exact(Ready(proj2(proj2(Normal eq_refl)))).
Qed.
End QcbI.

Module Qc3Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Import Qe3 Qbn QeB Qe9 Qae Qad.
Import QbJ QFX QFH QFw Qcg QbtY.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QbJB Qcsr QacD QB8 Qc1 QaW QbJ Qaw QaS Qeb.
Import Q1P Qc9 QaI QZ.
Lemma Yldw {F}(s t:state 64 F)lo buf(hp:word 64):
initialized_builder_tables s lo buf Yvp ->w2n buf<=w2n hp ->Y9c lo buf s t ->
Yj t lo 24=Word(n2w 0).
Proof.
intros Built Bound Keep.
destruct(YeAF s lo buf hp Built Bound)
as(last & Name & Ix & Size & End & ks & ns & ord & half & Layout & _).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Pos) & _).
change(Yj s lo 24=Word(n2w 0))in Pos;unfold Yj in *.
rewrite Keep;[exact Pos| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QCo.
End Qc3Z.

Module QcJ3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Import Qe3 Qbn QeB Qe9 Qae Qad.
Import QbJ QFX QFH QFw Qcg QbtY.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QbJB Qcsr QacD QB8 Qc1 QaW Qaw QaS Qeb.
Import QaZ0 QaPa QnP QanY.
Import Qaq QaL.
Import Qes Qix QyA.
Import QaB Qabe.
Import Qbpk QaR Qv9 QbA QaG QbM Qym.
Import Qc3Z Qc4.
Import Qfn.
Import QzJ Qrk Qbza QbR QbJ QaA QbC Qas Qsw QlT.
Import Qft QFx.

Import Qa1Q Qbpd Qf5 QdT QfG Qvv QZ Qan Qcs Qew.
Theorem YetR input ctxt s0 k b sys en lower bs pl rows n bo arr tx log buf cell floor fence head packet stop target:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence head)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->reached YaW b sys_body sys ->
Yl sys=Yl b ->lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->Ya sys(strlit "target")target ->reached sys_body sys Ybk en ->
YbO sys bo arr pl rows n bs cell ->system_builder_geometry sys bs tx arr buf floor ->
exists nib,let lo:=N.max(w2n nib+64)(w2n YF)in
FLOOKUP(globals en)YaD=Some(ValWord nib) /\w2n pl+64<=w2n bs /\w2n(YE bs)+52<=w2n bo /\w2n bo+72<=dimword 64 /\
forall a,YgB pl bo a ->(104<=w2n a /\w2n a+8<=floor) /\Yfx owns lo bs arr buf a.
Proof.
intros owns D start Beacon Local At Frame Cut U P Target Here Prior Geometry.
pose proof(Yn _ _ _ _ _ _ Beacon At)as Root.
destruct(YaEF input ctxt s0 k b sys Ybk en pl target lower D Beacon Local Root Target Cut U P Here)
as(nib & Name & N0 & N1 & TP).
destruct(Ygat input ctxt s0 k sys lower target D Root Cut U P Target)
as(b2 & hdr & bo2 & ar & pl2 & r2 & n2 & bs2 & Earlier & B2 & First & (BO & Hb & _) & _ & _ & (_ & BS & _) & Order & _).
assert(b2=b)by exact(YfZ start b2 b(evaluate_decls_functions _ guestAst s0 D)B2 Beacon);subst b2.
destruct Prior as((Bs & PlLow & PlEnd & _) & (idx & hp & key & journal & bl & tab & _ & _ & _ & _ & _ & _ & _ & Arr & (Bo & _) & _) & _).
assert(G:globals sys=globals b)by exact(f_equal(@globals 64 _)Frame).
rewrite <-G,Bs in BS;injection BS as <-. rewrite <-G,Bo in BO;injection BO as <-.
destruct Geometry as[Key[BL TL]Bound Buf Al End Floor].
assert(PL:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BE:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
assert(Scratch:w2n(YE bs)+52<=w2n bo)by lia.
exists nib;cbn zeta;refine(conj Name(conj PlEnd(conj Scratch(conj BE _)))).
intros a Field;destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PL BE Field)as(p & len & R & W).
assert(Cover:exists p len,owns p len /\YA p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfx;rewrite Yq by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover.
Qed.
End QcJ3.

Module Qb4f.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Qa8k QOD QzN QBf QdL QaG Qck Qbn Qb5 QbC QaA Qar Qj8 QaD QCH QsJ QcD QY Qak.
Import ListNotations.
Open Scope N_scope.

Import string.
Import mlstring.
Import Parameters.
Import QcFe QaMR QaO Qbm QaT Qbb QaI Qa4 QaL Qcd Qa9 QEF Qr3 Qu7 Qx2 Qae.

Import Q7u Qa20 QaNT QtB QcP QmP Qcb Qad Qbpi Qeu QZ QtA Qaq.

 



Import Ast.
Import QaBA QaB Q17 Qc1 Qcky Qft QbzW QQ Qaf QG Qaa QJ QN QT.

 
End Qb4f.

Module QcbJ.
Import QbpN QfR.
Import Qbuh Qn8 Quz QZ Qi4.
Import QbnA Q6F.
Import QapK Qew QU.
Import QE4 QRO QlT.
Import QN.
Import Qaf.
Import QbKr QbKs QaDs Qbza Qft.
Import Qb2 Qb7.
Import Qbz4.
Import QsV.
Import Q4N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ QG Qaa Qac QT QJ QbR Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaA QY Qas QbC QU QbJ QhO Qcg QfG QZ QJ.
Import alignment.
Import Qvv Qfn Qew Qan Qai QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import panLang.
Import Qvv Qbm.
Local Abbreviation scan_loop:=(While outer_guard Ydw).
Import QKU.
Import Qar Qaq Qad.

Import QwS QAk QsV QaR.
 

Import Qyv.
Import Qvu.
Import Qrk Qaj Qew Qau Qai.
Import QwY.
Import list.
Import pan_commonProps.
Import Qb7 Qan.
Import QbW Qar Qaq Qad.
Import Qv9 QaA.
Import QU Qaa QQ QT QJ QY.
Import QaR Qbb Qbm.
Import Qas.
Import Base.
Import words alignment.
Import QT QU QQ Qac QJ Qaq Qad.


Import QbC QaA.
Import QG.
Import Qfn QhO Qas.
Import QsV.
Import QavT.


Import QwS QaR.
Import QqW.
Import QwY Qvv.
Import Qvu QtB QrX.
Import Qyv QK0 Qbb Qbm QbW Qar QY.
Import QaBI QuV Qoc QlT QEJ Q4N Qv9 Qeu.
Import Qr3.
Import QZ.
Import QcJ3 QaPm QOo Qabe QbJ Qrk QaW Qaj.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import Qa5D.
Theorem first_joined_incorporation input ctxt s0 k out beacon(sys en t tailfin last returned after:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower livefloor kbuf address target rv child:
let wanted:=YgB pl bo in
let seed:=YXz en dir buf packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached QG.entry_call start YaW beacon ->Ya beacon(strlit "pl")pl ->
reached YaW beacon sys_body sys ->Yl sys=Yl beacon ->
Ya sys(strlit "target")target ->Y6h sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
system_builder_geometry sys bs tx arr buf floor ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
evaluate(sys_body,sys)=(Some(panSem.Return rv),returned) ->lower<=clock returned ->
reached sys_body sys YeX en ->Ya en(strlit "out")packet ->
evaluate(Ybk,en)=(None,t) ->evaluate(Yon,t)=(Some(panSem.Return rv),last) ->
Yl returned=Yl last ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Tables en ->
YjJ en bs tx buf arr ->YeL en bs arr ->
reached sys_body sys Yax after ->
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
let P:=fun t=>YjE t bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in
((exists h0 o,Yo tailfin h0 /\Yia tailfin tx h0 o nil) \/
P tailfin \/exists ep fin,mapped ep /\P ep /\evaluate(YoH,ep)=(None,fin) /\Yl tailfin=Yl fin) ->
let bytes:=w2n stop-w2n packet in
96<=bytes ->w2n msg+176<=w2n packet ->
YEc en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
Yj en dir 24=Word(n2w 0) ->
Ybx tailfin msg ->
YbT tailfin tx ->Ywa tailfin bs ->
exists b final hp0 outer sources,
reached Ybk en YbG b /\
evaluate(YbG,b)=(None,final) /\Yl b=Yl en /\
Yia b tx hp0 outer sources /\
((exists h0 o,Yo tailfin h0 /\Yia tailfin tx h0 o nil) ->sources=nil) /\
(((exists v,YfM sources v) ->
wanted(pl+n2w 48)%w /\
Yawe b bs pl tx msg fence first seed /\
forall mid,reached YbG b YbX mid ->
let Loop:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Done:=fun u=>((exists X,Loop X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\YjJ u bs tx buf arr) /\YbA u msg) /\Ymn b u tx wanted /\Ykj mid u tx in
(forall s X,reached YbX mid(Yh guestFn_idx_start_storage)s ->Done s ->Yl6 s msg ->Loop X s ->Ydc s bs tx buf arr msg owns X ->Yabw mid s bs pl msg X ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->YmU s tx addr) ->
YTO start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuO s sources) /\
forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Yabw mid t bs pl msg(Ygy s t X))) ->
(forall y,sources<>nil ->reached Ybk en YQN y ->
YcUo y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop) ->
YOh sys returned rv bs pl rows n bo arr cell).
Proof.
intros wanted seed owns Reg Tables D start Out Site Beacon Local First Frame Target Pair Cell Geo Journal
Run Cut Tail Name Inc Mark Last U P Init Cb Rb
After Child Live Ret bytes Len Packet Cat Zero Warm Fields0 Em0.
pose proof(YaC9 sys bo arr pl rows n bs cell Pair)as Prior.
destruct(YfcR input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv en packet
D Out Site U P Cut Run Prior Cell Tail Name)as(Early & _).
destruct(Yb7k input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv D Out Site U P Cut Run Pair Cell)
as(a2 & f2 & c2 & b2 & p2 & A2 & T2 & B2 & O2 & D2 & E2 & K2 & G2).
destruct(Yb7j sys after tailfin en a2 f2 b2 child c2 packet p2
(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(Yn _ _ _ _ _ _ Out Site))
After Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom & Byte & Keep & Keys).
 
assert(Rt:YZ tailfin bs tx msg fence first owns).
{ destruct Init as(X & _ & ((TablesE & _) & _) & _).
pose proof TablesE as(_ & _ & _ & _ & _ & _ & _ & BL0 & TL0 & MF0 & _).
refine(YaxA en tailfin bs tx msg fence first owns packet bytes TablesE
(or_intror(conj eq_refl eq_refl))Len ltac:(lia)ltac:(lia)Packet
ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)_ _ _(eq_sym Dom) (eq_sym Byte)
(fun a Outside=>eq_sym(Keep a Outside))).
all: symmetry;apply Keys;cbn;tauto. }
assert(Stable:YbA en msg /\w2n dir<=w2n buf).
{ destruct Init as(X & _ & ((TablesE & Catalog) & Span & _) & _).
split.
- assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:Ybx en msg).
{ refine(YqU tailfin en msg ltac:(lia)_ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold YA in Within;rewrite Yq in Within by lia;lia. }
exact(Yep5 en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns Cat TablesE(proj1 W)(proj2 W)).
- destruct Catalog as(h & parts & records & zones & old & fresh & index & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & ix & Nix & _ & Ready & _) & _).
pose proof(Span h ix H Nix Ready(Yv ix)88(or_introl(conj eq_refl eq_refl)));lia. }
destruct Stable as(Stable & DirBuf).
assert(Here:reached sys_body sys Ybk en).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Run)as FirstTime.
pose proof(YaN _ _ _ _ Here)as Time;rewrite Run,Inc in Time;cbn[snd]in Time.
destruct(YetR input ctxt s0 k beacon sys en lower bs pl rows n bo arr tx log buf cell floor fence first packet stop target
D Beacon Local First Frame ltac:(lia)U P Target Here Prior Geo)as(nib & Ni & PL & BO & BOend & Fields).
assert(KB:FLOOKUP(globals en)Ybz=Some(ValWord buf)).
{ rewrite(YTZ sys en _(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(Yn _ _ _ _ _ _ Out Site))Here).
exact(system_builder_key _ _ _ _ _ _ Geo). }
destruct Geo as[BufKey Ord Bound Buf Align Bend Floor].
pose proof(proj1 Ord)as O.
pose proof Prior as((BsG & _) & (idx & hp & key & j & bl & tab & _ & _ & _ & _ & _ & _ & _ & Arr & _ & BG & _ & Sp & _) & _).
rewrite BsG in BG;injection BG as <-.
assert(DirLow:floor<=w2n dir).
{ destruct Cat as(hc & pts & rs & zs & os0 & fs0 & ix & Hc & Dir & Blocks & Trans & GroupC & StrongC & Apart & N0 & Width0 & Low0 & Ready0 & Area & Scratch0 & Spec & Floors & _);exact(proj1 Floors). }
assert(Ms:sourceBase<=w2n msg).
{ pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & BL & TL & MF & _).
assert(sourceBase<=w2n YF)by(vm_compute;discriminate);lia. }
pose proof(proj1(proj2(Fields(pl+n2w 48)%w(or_introl eq_refl))))as Low.
rewrite Yq in Low by(pose proof(w2n_lt bs);lia).
destruct(Yiyf input ctxt s0 k out sys en t tailfin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address wanted
D(Yad _ _ _ D)Out(Yn _ _ _ _ _ _ Site Here)ltac:(lia)DirBuf Ord ltac:(lia)PL BO BOend
(fun a W=>proj1(Fields a W)) (fun a W=>or_intror W)Ms Init KB Ni ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(lia)Bend Align Stable(fun a W=>proj2(Fields a W))U P ltac:(lia)Cb Rb Arr Buf Floor
(Yn _ _ _ _ _ _ Out Site)Here BufKey O ltac:(lia)Ret Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Inc)
as(b & final & hp0 & outer & sources & Build & BRun & Fr & Dir & Nil & End).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Fr|split;[exact Dir|split;[exact Nil|]]]]].
intros Sites Inner;destruct(End Sites)as(Rows & Output & _ & _ & Post).
destruct(Post(fun _ W=>W)Inner)as(Catalog & Words).
exists en,t,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
refine(conj Tail(conj Name(conj Inc(conj Mark(conj Last(conj _(conj Journal(conj Early(conj Packet(conj _(conj Rows(conj Output(conj Words Catalog))))))))))))).
- constructor;assumption.
- unfold bytes in Len;lia.
Qed.

Import Qb4f Q7u Qft QbzW QcP.
Import Qava Qbf8 QayP QaE2 QaFg Qa4.
 
End QcbJ.

Module QafC.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbW0 Qb2 Qc1 Qir QuF Qa0 QaN Qsw QaA Qas QbC QcP QDw QaW QeG Qcl QbR Qai QU QbJ Qft QaQ Qac Qaa QG QQ QN QT Qaf QJ QaB Qdh Qdm.
Import Qrk QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YxX:=(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]YkT).

Lemma Y4l {F}(s t:state 64 F)rv:
code s=Yi ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists target,Ya s(strlit "target")target.
Proof.
intros C Run.
change(evaluate(Seq Qc1.fresh_tx_call YxX,s)=(Some(panSem.Return rv),t))in Run.
destruct(YaB Qc1.fresh_tx_call YxX s t rv eq_refl Run)as(mid & Fresh & Rest).
assert(Cm:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Fresh);exact C).
destruct(returning_ext_target mid t rv Cm Rest)as(target & Target).
exists target;unfold Ya in *;now rewrite(Yhv _ _ _ _ Fresh)in Target.
Qed.
End QafC.

Module QUv.
Import Base.
Import words.
Import panSem.
Import QK0 Qa9w QbA QaR QY Qar Qbm QbW Qcb Qbn QaO QaT Qaz Qa9 Qaq Qad QaI Qbb Qeu QAk Qzi Qbf6 Q4N QCo Qix.
Open Scope N_scope.




Lemma Yb4X {F}(s:state 64 F)bs tx msg fence first owns(buf:word 64):
YZ s bs tx msg fence first owns ->YbT s tx ->
w2n buf<=w2n tx ->w2n buf<=w2n(Y8(memory s)tx 40).
Proof.
intros(top & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tr & _)Floor Before.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg s tx _ _ spec Tr Member)as(xs & q & ys & E & (_ & Field) & _).
pose proof(Floor spec _ Member Field);change(Yj s tx 40=Word(Yv q))in Field.
change(w2n buf<=w2n(theWord(Yj s tx 40)));rewrite Field;cbn;lia.
Qed.

Theorem YiMg {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:
let X:=YXz s dir buf packet in
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X s dir packet) ->
YdAy s dir buf packet ->YAj s ->
YawV s(Y8(memory s)bs 72) ->w2n buf<=w2n(Y8(memory s)tx 40) ->
YOd s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros X R Phys Pair Block Bound;exact(conj R(conj(YiMo s dir buf packet Phys)(conj(conj Pair Block)(conj Bound(YiMn s dir buf packet Phys))))).
Qed.
End QUv.

Module Qbz5.
Import QmF.
Import Base Classical.
Import words.
Import panSem.
Import QakE Q8q QacD Qes Qix QyA Qc4 QaG Qbf QaO QaR QbI QaT Qa9 Qbm QbW Qad QaL Qaq Qe0 Qa4 Qar QaI Qd0 QY QU Qae Qx1 QmA QAQ.
Open Scope N_scope.

Import Q4N QqU Qem QjO Qd2 Qcb Qbn QDZ QdL.
Theorem YiMe {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
owns packet bytes ->96<=bytes ->88<=w2n bs ->w2n msg+176<=w2n packet ->
Yje s bs tx msg owns(YXz s dir buf packet).
Proof.
intros(Runtime & h & parts & records & zones & os & fs & ix & H & Directory & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Packet & Heat) & IX)P Wide BL Order hp old fresh warm Hp BB TT WW Group a Where.
unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Cover:forall b len,Ycr parts records zones b len ->88<=w2n b ->24<=len ->w2n b+len<=w2n h ->YS b len packet 96 ->YXz s dir buf packet b len).
{ intros b len(C & _)L W E A;right;refine(conj L(conj W(conj A _)));intros top At.
unfold Yo in At;rewrite H in At;injection At as <-;split;[exact E|].
destruct Directory as(_ & _ & _ & _ & Ac & _);exists parts,(YacP s parts(fun _ ad=>records ad));auto. }
destruct Runtime as(heap & old0 & fresh0 & warm0 & Ptr & A & Max & BT & TF & FM & MF & Fst & _).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct Where as[Cell|[Cell|[Cell|(r & b & len & I & S & Cell)]]].
- exists bs,80;split;[apply Cover;try exact(proj1 Regions);unfold YS;lia|exact Cell].
- exists tx,72;split;[apply Cover;try exact(proj1(proj2 Regions));unfold YS;lia|exact Cell].
- exists msg,176;split;[apply Cover;try exact(proj1 Heat);unfold YS;lia|exact Cell].
- assert(R:forall r,List.In r((old++fresh)++warm) ->Ybb s h r)by(intros item J;exact(proj1(proj1 Group item J))).
assert(Old:os=old)by(eapply(Yg8 s h h bs _ _ _ B BB);[intros item J;apply(proj1(proj1 G item(in_or_app _ _ _(or_introl J))))|intros item J;apply R;apply in_or_app;left;apply in_or_app;auto]).
assert(Fresh:fs=fresh)by(eapply(Yg8 s h h tx _ _ _ T TT);[intros item J;apply(proj1(proj1 G item(in_or_app _ _ _(or_intror J))))|intros item J;apply R;apply in_or_app;left;apply in_or_app;auto]).
subst os fs;assert(C:Ytz parts records zones r).
{ apply in_app_or in I as[Early|Warm];[exact(Sep r Early)|].
refine(YaiY s h parts records zones msg Heat warm WW _ r Warm).
intros item J;apply R;apply in_or_app;auto. }
destruct(R r I)as(Base & Wr & Stride & Live).
destruct(Ycu s h _ _ _ _ Live Base Stride b len S)as(L & Size & End).
pose proof(proj2(proj1 Group r I)packet bytes b len P S)as Safe.
exists b,len;split;[apply Cover;[exact(C b len S)|exact L|exact Size|exact End|unfold YS in *;lia]|exact Cell].
Qed.
End Qbz5.

Module QbnH.
Import Base.
Import words.
Import panSem.
Import QK0 Qa9w QbA QaR QY Qar Qbm QbW Qcb Qbn QaO QaT Qaz Qa9 Qaq Qad QaI Qbb Qeu QAk Qzi Qbf6 Q4N QCo Qix.
Open Scope N_scope.

Import list.
Import Qrk Qv9 QlT Qes QWn Qawp Qas QaG QaL QbA QZ.
Import QacD QUv Qeu QsV Qzi Qbf6 Qbpk Q8q Q4N Qbz5 Qbf8 QCo QaCi Qava QwS.
Import QaJM.
 
Theorem Yc1g {F}(sys en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head(owns:word 64->N->Prop):
let X:=YXz en dir buf packet in
YB7 bs pl rows n bo arr tx log buf cell dir msg fence head floor owns en ->QCo.YAj en ->
system_builder_geometry sys bs tx arr buf floor ->88<=w2n bs ->
owns packet bytes ->96<=bytes ->w2n msg+176<=w2n packet ->
YbT en tx ->Ybx en msg ->
Yj en dir 24=Word(n2w 0) ->YatM(fun _ _=>False)buf dir buf en ->
YOd en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns X /\
Ydc en bs tx buf arr msg owns X.
Proof.
intros X(Group & Cat & (ProtEn & _))Pairs Geometry Bs Packet Len Room Fields(Warm0 & Warm1)Zero Slab.
pose proof Group as(h & os & fs & ws & H & A & Max & BL & TL & MF & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof Cat as(hc & parts & records & zones & old & fresh & index & _ & Dir & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Floors & _).
destruct Geometry as[Key0[KeyLo KeyHi]ArrEnd BufLo Al BufHi Floor].
pose proof(proj1 Floors)as DirLow.
assert(StopBound:forall p,Yo en p ->w2n packet+96<=w2n p).
{ intros p P0;unfold Yo in H,P0;rewrite H in P0;injection P0 as <-;pose proof(Bounds packet _ Packet);lia. }
pose proof(Yldy en(fun _ _=>False)dir buf packet Slab(proj1(proj2 Dir))ltac:(lia))as Phys.
pose proof(YiAn en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns Group Packet ltac:(lia)Cat Zero Warm0 Warm1)as Tables0.
pose proof(Yk4H en(fun _ _=>False)buf dir packet bs pl rows n bo arr tx log cell floor msg fence head owns bytes Len Tables0 Slab ltac:(lia)ltac:(lia)StopBound)as Reg.
pose proof(YkEr en(fun _ _=>False)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns X Reg Slab Zero)as Registered.
destruct(YiMl en dir buf packet(w2n arr+128)(YE bs)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros hp Ptr;specialize(StopBound hp Ptr);lia))as(Prefix & Scratch & Buffer).
assert(Mk:YaDb en bs tx X).
{ split;[now left|intros hp r Ptr Ready Slot;exact(YiMq en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns hp r(Build_record_table 40 52 56 8)Tables0 Packet Len ltac:(cbn;tauto)Ptr Ready Slot)]. }
assert(Cov:YAy en bs X).
{ intros hp row Ptr Ready[Slot|Named].
- exact(YfYO en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns hp row YaC true Tables0 Packet ltac:(lia)ltac:(apply in_or_app;right;left;reflexivity)Ptr(YaO en hp row Ready)Slot).
- exact(YiMb en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns hp row Tables0 ltac:(lia)Ptr(YaO en hp row Ready)Named). }
pose proof(Yb4X en bs tx msg fence head owns buf Group Fields ltac:(lia))as ReadBound.
assert(BlockApart:YawV en(Y8(memory en)bs 72)).
{ intros hp ix r Hp Nix Ri Rr Er.
pose proof(proj1 Registered)as(hq & osq & fsq & wsq & Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blq & Tlq & _ & Grq & _).
assert(hq=hp)by(unfold Yo in Hq,Hp;rewrite Hp in Hq;now injection Hq);subst hq.
assert(Rdq:forall q,List.In q(osq++fsq) ->Ybb en hp q)by(intros q Iq;exact(proj1(proj1 Grq q(List.in_or_app _ _ _(or_introl Iq))))).
destruct(ProtEn hp osq fsq ix Hp Blq Tlq Rdq Nix Ri)as(_ & S2 & _).
destruct(Ybg en bs _ osq YaC Blq ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & ((_ & Gq) & _ & _)).
assert(Iq:List.In q(osq++fsq))by(apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(r=q).
{ apply(Ya6 en hp hp r q(YaO en hp r Rr)(Rdq q Iq)).
rewrite Er;change(theWord(Yj en bs 72)=Yv q);change(Yj en bs 72=Word(Yv q))in Gq;rewrite Gq;reflexivity. }
subst r;intros b1 len c w Sr Si;exact(S2 b1 len c w(or_intror(or_intror(ex_intro _ q(conj Iq Sr))))Si). }
pose proof(YiMg en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns Registered Phys Pairs BlockApart ReadBound)as EnState.
split;[exact EnState|].
exact(conj Mk(conj(or_introl Buffer)(conj(or_introl Prefix)(conj Cov
(YiMe en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns Tables0 Packet Len Bs Room))))).
Qed.
End QbnH.

Module QcbK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qdm Qb2 QQ Qaj QJ QN QT Qab Qaa Qau Qai QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz.
Import Qad.
Import QbJ.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QbJB Qcsr QacD QB8 Qc1 QaW QbJ QaS.
Import Qc3Z QUZ Qckt Q5X Q7v Qbl.
 
Import QCo.
Theorem Yfuk input ctxt s0 k b first before fin rv lower lo buf:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Yyx Yk9 b first ->
reached QG.entry_call start sys_body first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->
reached sys_body first YeX before ->
FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) ->
FLOOKUP(globals before)(strlit "bal_accounts")=Some(ValWord lo) ->
(Y9c lo buf first before \/Yd04 start first lower lo buf) ->
Yj before lo 24=Word(n2w 0) /\YatM(fun _ _=>False)buf lo buf before /\YAj before.
Proof.
intros D start At Entry Root U P Time Run Here Buf DirName Cond.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)as M.
pose proof(Yad _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M Root)as Mf.
pose proof(evaluate_clock _ _ _ _ Run)as Tsys.
destruct(QbJB.YiNq input ctxt s0 k first lower D Root ltac:(lia)U P)
as(b2 & first2 & lo2 & buf2 & At2 & First & Same & Which & Builder & Buf2 & Low & (hp & Ptr & Size) & Route).
pose proof(YfZ start b2 b(proj1 M)At2 At)as ->.
destruct Which as[Eq|Later];[subst first2|exfalso;exact(Yef7 b first2 first(path_mapped _ _ _ _ M At)Entry First Later)].
rewrite Buf in Buf2;injection Buf2 as Ebuf;subst buf2.
destruct(Ya0J first before _(proj1 Mf)Here)as(Ix & Acc).
pose proof Builder as(last0 & Name & _).
change(FLOOKUP(globals first)(strlit "bal_accounts")=Some(ValWord lo2))in Name.
rewrite Acc,Name in DirName;injection DirName as Elo;subst lo2.
assert(Kept:Y9c lo buf first before).
{ destruct Cond as[Ok|Msg];[exact Ok|].
destruct(Route fin rv Time Run Msg)as(other & last & Seen & _ & _ & _ & _ & Fr & _).
pose proof(YGy first other before(proj1 Mf)Seen Here)as ->;exact Fr. }
split;[exact(Yldw first before lo buf hp Builder ltac:(lia)Kept)|].
assert(Fresh:reached QG.entry_call start fresh_tx_call first)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_tx_site_heap start first fresh_tx_call M Base eq_refl Fresh)as(h & PH & _ & _ & Al).
unfold Yo in Ptr;rewrite Ptr in PH;injection PH as <-.
assert(Cb:lower<=clock before).
{ pose proof(YaN _ _ _ _ Here)as T;rewrite Run in T;cbn[snd]in T;destruct(evaluate(YeX,before))as[r z]eqn:E;cbn in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yi8h start before lower M Base U P(Yn _ _ _ _ _ _ Root Here)Cb)
as(stop & fp & sp & (Hstop & _) & _ & _ & _ & _ & _ & Align & _).
assert(Floor:YaG(w2n hp)(globals before)).
{ refine(Yi8i first before _(proj1 Mf)_ Here);exists hp;split;[exact Ptr|lia]. }
destruct Floor as(g & Hg & Span);rewrite Hstop in Hg;injection Hg as <-.
split;[|exact(Yd1b first before lo buf hp stop _(proj1 Mf)Here Low ltac:(lia)Builder Kept(YbN _ _ _ _ Here) (YFv _ _ _ _ Here) (proj1 Span))].
refine(Yldv(fun _ _=>False)buf lo buf first before
(YdXP first lo buf hp(fun _ _=>False)Builder Low Ptr Al ltac:(lia)(proj2 Size)(fun _ _ Bad=>False_rect _ Bad))
(YbN _ _ _ _ Here) (YFv _ _ _ _ Here)Acc Ix _ Kept).
intros h H;unfold Yo in H;rewrite Ptr in H;injection H as <-;exists stop;exact(conj Hstop(conj Align Span)).
Qed.
End QcbK.

Module QcJ4.
Import Qbb7 QaMV Qa5r Qan.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import QaA Qakg Q9R Qa6Y Qbpl QaJM QbM Qas QY QbC QuV QZ QaD Qnq QdL QQ QtA QlT Qni QN Qad Qeu.
Import Qaz Qf8 Qaq Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.



Import QaYQ Qbt6 QQB QaK Qew Qah QB8 QcO Qac QG QJ Qab.
Local Example ancestor_storage_index:
keeps_key(Yae true)YgW Yz=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YftD {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:
let Inv:=YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=F)in
let Live:=fun x:state 64 F=>YjE x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in
mapped s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
mapped start ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 64)) ->evaluate(Yz,s)=(None,t) ->
Inv s ->Yce s ->driver_orders bs pl bo msg tx head s ->Live s ->
(Inv t /\driver_orders bs pl bo msg tx head t) /\Yce t /\Live t.
Proof.
intros Inv Live M PL Before After End BA Low M0 Site Fetch Call Pair(ev & rec & Fr & Lo & Gap & Stack) ((Warm & Fields) & Early)LiveS.
destruct LiveS as(prior & (rn & L & Facts) & Bound).
pose proof Facts as(_ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _).
change(Yf5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & _ & _ & _ & _ & Group & _).
change(w2n hp<=scratchStart)in Max.
destruct(Yauy start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)
as(St & G & Mem).
pose proof(YQp s t _ M Fetch YdhV Call)as J.
pose proof(Yao _ _(proj1 system_keeps_builder_globals)(Yz,s)(proj1 M)ancestor_storage_index _ _ Call)as Index.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,YNi bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B C;apply Mem;[exact B|lia]).
assert(Keep:forall a,w2n log<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B C;apply W;[right;lia|exact C]).
assert(Pt:Yo t hp)by(unfold Yo;rewrite G by(cbn;tauto);exact H).
pose proof(Ycfz s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm
Lay Pt A(conj(N.le_refl _)Max)ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)Dom Byte W)as Post.
split.
2:{ split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|].
destruct(YdhW s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L hp old fresh warm
Before After G J Dom Byte W Lay Post(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))
as(next & (count & Result) & Floor).
exists next;split;[exists count,L;exact Result|exact Floor]. }
split.
- refine(Yft1 s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp hp old fresh warm
M Pair Lay Pt A(conj(N.le_refl _)Max)_ _ _ _ Dom Byte Low ltac:(lia)ltac:(lia)_ Post _).
+ apply G;cbn;tauto.
+ apply G;cbn;tauto.
+ apply G;cbn;tauto.
+ intros[];[exact Index|apply G;cbn;tauto].
+ intros;apply Keep;lia.
+ exact(YeaC s t bs pl rows n bo arr tx log _ fence first hp _ Group W).
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(YqU s t msg ltac:(lia));[intros a[Start Limit];apply Keep;lia|exact Warm].
* apply(Yhg s t tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply Keep;rewrite Yq by lia;lia.
+ intros a E;rewrite <-(Early a E);apply W.
* unfold YNi;destruct E as[[<-|[<-|[<-|[<-|[]]]]]|(_ & Below & _)];try rewrite Yq by lia;lia.
* exact(YcOX head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 Pair)H a E).
Qed.
End QcJ4.

Module QcJ5.
Import Qbb7 QaMV Qa5r Qan.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import QaA Qakg Q9R Qa6Y Qbpl QaJM QbM Qas QY QbC QuV QZ QaD Qnq QdL QQ QtA QlT Qni QN Qad Qeu.
Import Qaz Qf8 Qaq Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.



Theorem YftQ {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:
let Inv:=YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=F)in
let Live:=fun x:state 64 F=>YjE x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in
mapped s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
(forall k,List.In k Qakg.rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall hp a,Yo s hp ->(w2n pl<=w2n a \/(w2n a+16<=w2n pl /\w2n YF<=w2n a /\YclD head a)) ->w2n a+8<=w2n hp ->Y9b bs log a ->memory t a=memory s a) ->
Inv s ->driver_orders bs pl bo msg tx head s ->Live s ->
(Inv t /\driver_orders bs pl bo msg tx head t) /\Live t.
Proof.
intros Inv Live M PL Before After End BA Low G Index J Dom Byte W Pair((Warm & Fields) & Early)LiveS.
destruct LiveS as(prior & (rn & L & Facts) & Bound).
pose proof Facts as(_ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _).
change(Yf5 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
assert(Keep:forall a,w2n log<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a B C;apply(W hp a H);[left;lia|exact C|unfold Y9b;lia]).
split.
2:{ destruct(YbCI s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L
Before After G J Dom Byte ltac:(intros top x Ptr Lx Ux Safe;exact(W top x Ptr ltac:(left;lia)Ux Safe)) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))
as(next & (count & Post) & Floor).
exists next;split;[exists count,L;exact Post|exact Floor]. }
split.
- refine(YbUk s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp hp old fresh warm
M Pair Lay _ A(conj(N.le_refl _)Max)_ _ _ _ Dom Byte Low ltac:(lia)ltac:(lia)_ _).
+ unfold Yo;rewrite G by(cbn;tauto);exact H.
+ apply G;cbn;tauto.
+ apply G;cbn;tauto.
+ apply G;cbn;tauto.
+ intros[];[exact Index|apply G;cbn;tauto].
+ intros;apply Keep;lia.
+ intros a Cell;apply(W hp a H).
* left;pose proof(YHe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a Cell);lia.
* exact(Ysq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a Cell).
* intros K1 K2.
destruct Cell as[C|[C|[C|(r & b & len & I & Seg & C)]]];unfold YA in C;try lia.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct(proj1 Group r I)as(_ & Away).
assert(Key:YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YE bs)64)
by(left;apply Qf8.active_key_region).
specialize(Away _ _ b len Key Seg);unfold YS in Away;lia.
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(YqU s t msg ltac:(lia));[intros a[Start Limit];apply Keep;lia|exact Warm].
* apply(Yhg s t tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply Keep;rewrite Yq by lia;lia.
+ intros a E;rewrite <-(Early a E);apply(W hp a H).
* destruct E as[Old|(LowWord & _ & FrontierWord & WorkspaceWord & _)].
-- left;destruct Old as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
-- right;auto.
* exact(YcOX head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 Pair)H a E).
* intros K1 K2;destruct E as[[<-|[<-|[<-|[<-|[]]]]]|(_ & Below & _)];try rewrite Yq by lia;lia.
Qed.
End QcJ5.

Module QcJ6.
Import Qbb7 QaMV Qa5r Qan.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.




Import QaA BBCopy Qakg Qqx QbJ3 Q9R Qbib Qavd QaKF Qb3o QaBF Qbt0 QiF QaJM QxM Qas QY QT Qah QbC QuV QcK QaK QZ QaE QaD QdL QQ QtA QaQ QlT Qbp Qab Qai QcO QJ Qaa QN Qaq QB8 QG QCo Qeu.
Import QaDT QaSC.
Open Scope N_scope.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.

Import ListNotations.




Theorem Ygko start sys head s t lower op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:
let main:=Yh guestFn_process_unchecked_system_transaction in
let Inv:=YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=HostMemory.HostMemory)in
let Live:=fun x:state 64 HostMemory.HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Inv s ->Yce s ->driver_orders bs pl bo msg tx head s ->Live s ->
YbnS s bs pl rows n bo arr tx log buf address msg fence first lo ->
(Inv t /\driver_orders bs pl bo msg tx head t) /\Yce t /\Live t.
Proof.
intros main Inv Live M Base U P Root Path At Time AtHead Range Fetch Call After PL BO Pair
(child & r & Fr & Lo & Gap & E' & R' & _) ((Warm & Fields) & Early)LiveS Ready.
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YftU s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo X After LiveS Ready)
as(L & hp & old & fresh & warm & Rows & Lay & Storage).
destruct(Yub s ev Buf Arena(Copy ev E))as(H32 & H64 & Gas & Align & _).
pose proof(Y3N start s t root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Ms N X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St & Bs & Ts & Keep & High & top & Pt & Al & Span).
pose proof(YQp s t _ Ms Fetch(YbJu op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & _).
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(item & b & len & I & Seg & Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists item,b,len;split;[apply in_or_app;now right|auto]. }
split.
2:{ split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|].
destruct(Ybue s t ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm L
Rows Lay After Dom Byte J(conj St(conj Bs(conj Ts(conj(fun a K=>Keep a(or_introl K))(proj2(proj2(proj2(proj2 Foot)))))))))
as(next & (count & Result) & Floor).
exists next;split;[exists count,L;exact Result|exact Floor]. }
split.
- destruct memory_route_keys as(KT & KF & KA).
refine(YbbD s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Ms Pair Lay Pt Al Span Bs Ts _ _ Dom Byte(fun a K=>Keep a(or_intror K))LK).
+ exact(Yao _ _(proj1 accounts_key_preserved)(Yz,s)(proj1 Ms)KA _ _ Call).
+ intros[].
* exact(Yao _ _(proj1 system_keeps_builder_globals)(Yz,s)(proj1 Ms)KT _ _ Call).
* exact(Yao _ _(proj1 system_account_index_name)(Yz,s)(proj1 Ms)KF _ _ Call).
- pose proof(w2n_lt hp);split.
+ split.
* apply(YqU s t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(Yhg s t tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply LK;right;left;unfold YA;rewrite Yq by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit);apply Keep;right.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|(_ & Below & _)];try rewrite Yq by lia;lia.
Qed.

Import QbC7.
End QcJ6.

Module QdBj.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qd6 QjY QYm QavQ QbOU QPb Qtj Qpa QcIF Qasz Qas QeL QT QU Qke Qm7 Qau Qan QZ Qcw Qaj Qm4 QaD Qhk QaV Qbr Qp1 Qeg QQ QbZ Qa6 QbS Qer Qab Qai QchW Qcf QJ QeR Qac Qaa QN QkW QG QBl QdZ Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Theorem Yd7Y input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YON ext)(Yv6 ext)[panLang.Var Local(strlit "addr")]T))))) ->
Yd9(effect_function YcE 3)T=true ->
(Yd9(effect_function YcE 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yah bs tx ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
let Rows:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
(ext=true ->forall en z v aa ak,
reached main sys(Yz7 ext)en ->Y7 en ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yz7 ext,en)=(Some(panSem.Return v),z) ->
Rows en ->Ya0 z ev rec /\Rows z) ->
Rows h ->Rows t.
Proof.
intros D start main builder Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Before After SP Nib OriginHead PL O BA DirLow Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Frame:forall x y,Yl y=Yl x ->Rows x ->Rows y)
by exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(Operand:forall x y,mapped x ->Yk5 x y ->Rows x ->Rows y).
{ intros x y Mx(G & Dom & Byte & Words).
apply(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte);[intros;now rewrite G|now rewrite G|exact Words]. }
assert(Stack:forall stmt x y fuel o,Yd9(effect_function YcE fuel)stmt=true ->
mapped x ->Ya0 x ev rec ->evaluate(stmt,x)=(o,y) ->YaU o ->Rows x ->Rows y).
{ intros stmt x y fuel o Check Mx St Call Flow.
destruct(Ysx stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
exact(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(Ye94 stmt x y fuel o Check Mx Call Flow)Words). }
destruct(YaiL _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[(_ & (_ & Done) & _)|(u1 & l1 & _ & S1 & M1 & B1 & (_ & Keep1) & _ & _ & R1 & F1)];[exact(Operand h t Ms Done Init)|apply(Frame l1 t F1)].
pose proof(Operand h u1 Ms Keep1 Init)as Rows1.
destruct(YaFw _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & (_ & Keep2) & _ & A2 & _ & R2 & F2);apply(Frame l2 l1 F2).
pose proof(Operand u1 u2 M1 Keep2 Rows1)as Rows2.
destruct(YauC _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[(_ & (_ & Done) & _)|(u3 & l3 & c & S3 & M3 & B3 & (_ & Keep3) & _ & Loc3 & R3 & F3)];[exact(Operand u2 l2 M2 Done Rows2)|apply(Frame l3 l2 F3)].
pose proof(Operand u2 u3 M2 Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(Stack chg u3 l3 2%nat _ Cc M3(proj1 LF3)E Lf Rows3). }
pose proof(Stack chg u3 u4 2%nat _ Cc M3(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in *;rewrite(YeV _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(YSX u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "c")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & Keep5 & aa & ak & B5).
pose proof(Yfsn u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b c(strlit "c")head buf cell dir floor packet stop M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before DirLow ltac:(lia)ltac:(lia)Rows4)as Rows5.
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
destruct(YhH _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yv6 ext)=Some([(strlit "addr",One)],(Yz7 ext,YON ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(Yv6 ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yhw(Yv6 ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Frame last l3 Ft).
pose proof(Yi0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfT h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(Yz7 ext)en).
{ eapply Yn;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(Frame u5 en eq_refl Rows5).
assert(HZ:Ya0 z ev rec /\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:YdQ en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
exact(YbbC input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ v
D M0 Sys Site U P RowsE PL Before ltac:(lia)O BA DirLow SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(Stack T u6 last 3%nat r Ct(path_mapped _ _ _ _ Ms Next)
(YhF z u6 ev rec eq_refl(proj1 HZ))Tail Lf
(Frame z u6 eq_refl(proj2 HZ))).
Qed.
End QdBj.

Module Qc30.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qwh QjY QaLP QaIq QbOU Qtj Qpa Qas QT QU Qa4g Qape Qan QZ Qaj QaD Qhk QrT QQ QbZ Qa6 QbS Qab Qai Qcf QJ QaW QeR QfY Qac Qaa QaG QN QG Qaz Qam QdZ Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Theorem YfVZ input ctxt s0 k sys ex ef v lower head buf cell dir floor packet stop bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock ef ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G ex ->
Yak ex bs pl rows n bo arr tx log builder msg fence first ->YfC ex tx(YE bs) ->YbS ex bs tx ->
Yah bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
G ef.
Proof.
intros D start builder G Sys Visit U P Time Sponge Gap After SP Nib OriginHead PL O BA Low Prefix RM C Idx Order Addr High Fit Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(YhH _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Idxen:YbS en bs tx)by exact(YdD ex en _ _ eq_refl Idx).
assert(Key:YdQ en bs tx target)by(left;exact(conj High Fit)).
destruct(YfL en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya4 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(VisitEn:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)en).
{ exact(Qaa.Yn _ _ _ _ _ _ Visit ltac:(rewrite Sh;exact In)). }
pose proof(YbbC input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v1
D M0 Sys VisitEn U P(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ex en eq_refl Prefix)
PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia))as CacheZ.
destruct(Ybfg input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YiI ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfC u1 tx(YE bs))by exact(YiI z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(YhH _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycd u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfC en2 tx(YE bs))by exact(YiI u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YN1 input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(YftI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en2 z2 v2(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z en2 eq_refl CacheZ)
C2 PL(proj1 Order)Gap ltac:(lia)O BA Low Me2 Sk Body2)as Cache2.
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 last2 Final(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z2 u2 eq_refl Cache2)).
Qed.
Theorem Ylc8 input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Y7 en ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->
Ya en(strlit "addr")(ev+n2w 240)%w ->
evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G en ->
Ya0 z ev rec /\G z.
Proof.
intros D start builder G main Sys Site U P Time Sponge Order Arena B Key Run Gap After SP Nib OriginHead PL O BA Low Rows.
pose proof B as(N & _ & _ & (R & Cache & Idx) & _).
destruct(YaJ _ _ _ N)as((Fr & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).

split.
- destruct(YbEk input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa & ak & _ & _ & (Stack & _) & _);exact Stack.
- pose proof(YaN _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YfVZ input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first(ev+n2w 240)%w
D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge Gap After SP Nib OriginHead PL O BA Low Rows R Cache Idx Order Key Hi Fit Run).
Qed.
End Qc30.

Module QcJ7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY Qtj QbM QeL Qah QhS QLI Qap QbQ Qxp QaD Qbr QQ QbS Qer QjM QchW Qcf QJ Qni QN QG QBl Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Example expand_catalog_frame:List.Forall Ybew(Yae true::Yie).
Proof. repeat(apply Forall_cons;[unfold Ybew;split;vm_compute;reflexivity|]);constructor. Qed.

Lemma Yh9I {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv head buf cell dir floor packet stop:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->Y7 x ->
QJ.entry_call x(strlit "extend_memory")args YcX ls rt ->
evaluate(YcX,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros site Cs Root M(N & (Xx & Res & Ox) & (_ & Links) & Handles)Bf Ba Enter Body.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(Keep:forall key,List.In key(Yae true::Yie) ->
FLOOKUP(globals t)key=FLOOKUP(globals x)key).
{ intros key I;destruct(proj1(Forall_forall _ _)expand_catalog_frame key I)as(Closed & Ok).
exact(Yao key Ya34 Closed(YcX,u) (proj1 M)Ok _ t Body). }
intros _ _.
exact(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x t M Dom Be
(fun key I=>Keep key(or_intror I))(Keep _(or_introl eq_refl))Low).
Qed.

Lemma Ye90 {F}(head:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop stmt x y ev rec fuel o:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
Yd9(effect_function YcE fuel)stmt=true ->
mapped x ->YG ev ->Ya0 x ev rec ->evaluate(stmt,x)=(o,y) ->YaU o ->G x ->G y.
Proof.
intros G Check Mx Fr St Call Flow.
destruct(Ysx stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_ & Keys & Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
exact(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(Ye94 stmt x y fuel o Check Mx Call Flow)Words).
Qed.
End QcJ7.

Module QdBk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY QavQ QaLP QcJ7 Q0R Qbnj Qxu QLx Qtj Qpa QcIF Qasz QoH Qas QeL QY QU Qau Qga Qcw QbQ Qaj Qm4 QaD QaV Qbr Qp1 Qeg QQ QbZ QbS Qer Qab Qai QJ Qac Qag Qbs Qaa QN QG Qaw.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem Yh9x input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start(copy_prefix q)h ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n log<=floor ->w2n log<=w2n arr+128 ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->evaluate(copy_prefix q,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\(Ydp h ev ->Yhd h t ev rec) \/
Yy2(copy_prefix q)h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\Yab u ev /\Y7 u /\
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u /\(Ydp h ev ->Yhd h u ev rec) /\
Ya u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start builder Root Buf Bh U P Before After DirLo ArrLo Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:Ydp h ev ->Yhd h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(Ycjj h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & H) & _)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & H3) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|];split;[exact(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h t Ms H Rows)|intro Al;exact(Yph h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h u3 Ms H3 Rows)as Rows3.
assert(G3:Ydp h ev ->Yhd h u3 ev rec)
by(intro Al;exact(Yph h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yd9(effect_function Ytc 2)Ye6=true)by(vm_compute;reflexivity).
assert(Ch:Yd9(effect_function YcE 2)Ye6=true /\
keeps_local(strlit "addr")Ye6=true /\keeps_local(strlit "acc")Ye6=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ split.
{ exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop l3 t F3(Ye90 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Ye6 u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Rows3)). }
intro Al;apply(Ymo h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YFp h u3 l3 ev rec(G3 Al)(YCg Ye6 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(YfT h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOQ h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye6 2 _ Cc M3 B3 E Lf). }
pose proof(Ye90 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Ye6 u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(YsC u3 u4 h root stack ev rec tail l bs tx msg fence first Ye6 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Yqa Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YrN Ye6 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in *;rewrite(YeV _(Ye6,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(Ykt _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(Yai5 u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YFJ u4).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya4 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YK2 start u4 lower(strlit "acc")M0(Yad _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(Yfsn u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b c(strlit "acc")head buf cell dir floor packet stop
M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before DirLo ArrLo ltac:(lia)Rows4)as Rows5.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in *;rewrite Loc5;exact A4).
pose proof(proj2(Yr8 Ye6 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(YcW u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists YFJ,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite <-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(Yph h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YFp h u3 u4 ev rec(G3 Al)(YCg Ye6 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End QdBk.

Module QdBl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qd6 QjY QavQ QaLP QcJ7 Q0R Q7K Qbnr QPb Qtj Qom Qasy QeL QT Qon Qbex QbQ QaD QaV Qbr Ql3 QQ QbS Qer Qab Qcf Qao QJ Qbv Qag QN QkW Qet Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Lemma Yh9n {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:
panSem.code x=Yi ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->copy_span x ev args ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\Yab z ev /\Yk5 x z.
Proof.
intros Cy(N & J & LF & LH)Buf Span En Body Flow.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(YjP _(Yju 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(Yboi x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(Yafh x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(YeK x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(conj G(conj D(conj B Low))). }
split;[exact N|split;[exact(Yak8 x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YQG x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.


Local Lemma Yf6J {F}(x y z:state 64 F):
Yk5 x y ->Yk5 y z ->Yk5 x z.
Proof.
intros(G & D & B & W) (G' & D' & B' & W').
exact(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)(fun a U=>eq_trans(W' a U)(W a U))))).
Qed.

Lemma Yiaz {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r head buf cell dir floor packet stop:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->mapped x ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
Yab x ev ->
(forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
Yab u ev ->copy_span u ev args) ->
evaluate(YzS,x)=(r,z) ->Yaf r ->
Ya0 z ev rec /\Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Before After Rows M B Buf Span Run Good.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\Yab u ev /\Yk5 x u).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I & Fp & G).
split;[exact(Y2J h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)|].
split;[exact(Yej s t ev E Fp)|].
apply(Yf6J x s t G);exact(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yd9 Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcC copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(Yh9n u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy(Yf6J x u y K Cells))). }
pose proof(YtX copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
assert(Id:Yk5 x x)by(repeat split;reflexivity).
destruct(Ykt _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Id))E Lf)as(I & _ & K);exact(conj(proj1(proj1(proj2(proj2 I))))(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z M K Rows)).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Id))E Logic.I)as(I & _ & K).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yd9(effect_function YcE 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+ exact(proj1(proj1(proj2(proj2(YOQ h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+ exact(Ye90 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop copy_pc y z ev rec 3 r CheckPC My Fr St R Lf(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M K Rows)).
Qed.
End QdBl.

Module QdBm.
Import Qcs Qdj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjY QdBk QcJ7 Q0R QaVf QaTN Qa4j Qa5u Q7K Qbnr Qc30 QaIq Qxu QLx Qtj Qpa QdBl Qas QT QU Qm7 QhS Qan Qga QZ QbQ Qaj Qxp QaD QaV QQ Qa6 QbS Qab Qai Qcf Qao QJ QaW Qac Qag Qbs Qaa QN Qa04 QG Qet Qaz Qam QdZ Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Theorem Yh95 input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yh guestFn_process_unchecked_system_transaction in
let fb:=Yh guestFn_op_extcodecopy in
reached QG.entry_call start main sys ->reached main sys fb h ->
lower<=clock(snd(evaluate(main,sys))) ->Yah bs tx ->Yab h ev ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\(Ydp h ev ->Yhd h t ev rec) \/
Yy2 fb h ev(strlit "warm_after_charge") /\Yy2 fb h ev(strlit "ext_code_of") /\
(exists u last aa ak,reached fb h YzS u /\mapped u /\Yab u ev /\Y7 u /\
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u /\(Ydp h ev ->Yhd h u ev rec) /\
evaluate(YzS,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start builder main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good Low.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
destruct(Yh9x input ctxt s0 k YyH h t r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop
D Root Buf Bh U P Before After DirLow ltac:(lia)Rows Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Bf & Ba & Bx & RowsX & Gx & Addr & Rx & F)].
{ left;exact Done. }
unfold YyH in S,Rx.
destruct(Ykt _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(Y7v x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YGi x).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(YcW x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(Yh9I start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv head buf cell dir floor packet stop
C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
destruct(Y7u start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv
C Hit M Bx Bf Ba Ent Eval)as(By & Bfy & Bay).
pose proof(YfT h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaL in *;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yej y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(YhH _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Yos(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(YfT h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & _ & _ & (RM & CodeCache & Idx) & _).
pose proof(Yn _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaN _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YfVZ input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first(ev+n2w 240)%w
D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After SP Nib OriginHead PL O BA DirLow
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y en Frame RowsY)RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(Ya2A input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1
D Sys(Yn _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az & Keep & aa & ak & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
pose proof Ben as(_ & _ & ((_ & _ & _ & Stack) & _) & Ix & _).
destruct(Ybi5 input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first
D Sys(Yn _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells & _).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:Ydp h ev ->Yhd h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in *.
assert(Inside:reached QG.entry_call start YcX dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Yrr start dx C Inside)as(amount & Arg & Small).
pose proof(YX4 start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al)
(proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(Ymo h y u5 ev rec(f_equal(@Yx _)Frame)Gy)as G5.
refine(Yph h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(YfT h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z u eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
Theorem YiGZ input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let main:=Yh guestFn_process_unchecked_system_transaction in
YdU h ->Yab h ev ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n pl+64<=w2n bs ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->
evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yaf r ->
Ya0 y ev rec /\Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y.
Proof.
intros D start builder main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(YaN _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(Yh95 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop
D Sys Site Time Order Bh Live Floor U V Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good Ty)
as[(Done & Saved & K)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & G & Tail & Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YJ site(strlit "buffer_read")args ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
Yab v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y49 h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl
(Y6A h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(Yiaz u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r head buf cell dir floor packet stop Before After Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(conj(YhF last y ev rec(f_equal(@Yx _)Frame)St)(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last y Frame Cl)).
Qed.
End QdBm.

Module Qcvw.
Import Qlj.
Import Qcs Qdj.
Import Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qctq QdBj QavQ Qqx Qc30 Qbib QiF Qtj Qpa QaGY QaVi Qctp QCE Qas QT Qke QVG Qan QuV Qp7 QaK QaE QuH QaD Qpb QQ QaQ Qab Qai QcO Qcf QJ QaW Qaa QN QG Qaz QdZ.
Import QdBm QciD BBCopy Qag Qet QbQ.
Import QaDT QaSC.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.



Theorem Ygkn input ctxt s0 k op lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(YE bs)+64<=w2n log ->(op=49 \/op=63 \/op=59 \/op=60) ->eval s Yan=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->
G s ->Live s ->G t /\Yce t /\Live t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Kind Fetch Call Before(prior & (rn & items & State) & Floor).
pose proof(YjS input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(_ & Ready & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(Yn _ _ _ _ _ _ Path At)as Hit.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
assert(Keep:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->G x ->G y).
{ intros x y[Eq|(Mx & Dm & Byte & Keys & Idx)]Words Gx.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx Words Gx). }
assert(Result:Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items /\G t /\Ya0 t ev rec).
2:{ destruct Result as((next & (count & End) & Bound) & Gt & StT).
split;[exact Gt|split;[exists ev,rec;auto|exists next;split;[exists count,items;exact End|exact Bound]]]. }
refine(Y6d G Keep main sys s t ev rec op bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
ltac:(destruct Kind as[->|[->|[->| ->]]];cbn;auto 8)Hit Fetch Ms Fr Gap Lo B After _ Call).
intros h y out Visit Eq Run Good.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Before)as Gh.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items B After Eq
(ex_intro _ prior(conj(ex_intro _ rn State)Floor)))as Rh.
pose proof(Yi0 s h h root stack ev rec tail l bs tx msg fence first N Eq
(conj X(conj C(fun addr _=>f_equal(fun st:state 64 HostMemory=>memory st addr)(eq_sym Eq)))))as J.
pose proof(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj St L)Ix))))as(_ & _ & LF & Ih).
assert(Bh:Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)
by exact(conj N(conj J(conj LF Ih))).
assert(Ty:lower<=clock y).
{ pose proof(YaN _ _ _ _ Visit)as Ht;rewrite Run in Ht;exact(N.le_trans _ _ _ Time Ht). }
assert(BaseS:w2n YF<=w2n bs)by lia.
destruct Kind as[->|[->|[->| ->]]].
- destruct(Yab4 input ctxt s0 k _ YCA YjM false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_balance_shape(proj1 account_tails_checked)YxT Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa & ak & _ & _ & Ly & _).
split.
+ exact(YaSX input ctxt s0 k _ YCA YjM false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items
D op_balance_shape(proj1 account_tails_checked)YxT Sys Visit Time Order Bh BaseS U P Run Good Ty B After ltac:(discriminate)Rh).
+ split;[|exact(proj1 Ly)].
exact(Yd7Y input ctxt s0 k _ YCA YjM false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop
D op_balance_shape(proj1 account_tails_checked)YxT Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low ltac:(discriminate)Gh).
- destruct(Yab4 input ctxt s0 k _ hash_tail YjM false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodehash_shape(proj2 account_tails_checked)YxT Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa & ak & _ & _ & Ly & _).
split.
+ exact(YaSX input ctxt s0 k _ hash_tail YjM false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items
D op_extcodehash_shape(proj2 account_tails_checked)YxT Sys Visit Time Order Bh BaseS U P Run Good Ty B After ltac:(discriminate)Rh).
+ split;[|exact(proj1 Ly)].
exact(Yd7Y input ctxt s0 k _ hash_tail YjM false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop
D op_extcodehash_shape(proj2 account_tails_checked)YxT Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low ltac:(discriminate)Gh).
- destruct(Yab4 input ctxt s0 k _ size_tail YBq true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa & ak & _ & _ & Ly & _).
split.
+ refine(YaSX input ctxt s0 k _ size_tail YBq true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Visit Time Order Bh BaseS U P Run Good Ty B After _ Rh).
intros _ en z v aa' ak' SiteE Arena Ben Addr Body Rows.
exact(YdXI input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' first(n2w 0)address lo items
D Sys SiteE U P Time BaseS Order Arena Ben Addr Body KeyGap After Rows).
+ split;[|exact(proj1 Ly)].
refine(Yd7Y input ctxt s0 k _ size_tail YBq true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low _ Gh).
intros _ en z v aa' ak' SiteE Arena Ben Addr Body Cat.
exact(Ylc8 input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first aa' ak' head buf cell dir floor packet stop
D Sys SiteE U P Time BaseS Order Arena Ben Addr Body KeyGap After Sponge Nib OriginHead PL O BA Low Cat).
- change(reached main sys(Yh guestFn_op_extcodecopy)h)in Visit.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(out,y))in Run.
pose proof(Yej s h ev(f_equal(@Yx _)Eq)Buf)as Buffer.
assert(Copy:YdU h).
{ intros active Aev;change(YxD(memory(Yl h))active=true);rewrite Eq.
apply Ready;change(YD(Yl s)active);rewrite <-Eq;exact Aev. }
destruct(Yese input ctxt s0 k sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items
D Copy Buffer Sys Visit U P Time BaseS Order Bh B KeyGap After Rh Run Good)as(Stack & Rows).
split;[exact Rows|split;[|exact Stack]].
exact(proj2(YiGZ input ctxt s0 k sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop
D Copy Buffer Sys Visit U P Time BaseS Order Bh B KeyGap After Sponge Nib OriginHead PL O BA Low Gh Run Good)).
Qed.

Import QbC7.
End Qcvw.

Module QdBn.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qc1w QbO3 QatJ QaAf QG QJ Qcn Qai QaN Qdh Qdm QbX QaA Qaz QCy Qkj QmN QbB QaQ Qa6 QcX QdE Qfc QY QU QaS QQ QN QT Qad Qb2 Qft Qan Qaa Qac Qau3 Qbn QAY QtX Qdj Qcs.

Import QaKc.
Open Scope N_scope.

Theorem YjcY input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
exists beacon first ws bs lo hi,
reached QG.entry_call start YaW beacon /\
reached YaW beacon(Yh guestFn_process_unchecked_system_transaction)first /\Yl first=Yl beacon /\
(first=sys \/Y0G Yk9 beacon YqL first sys) /\
Y5G lo hi /\Yba start ws /\
forall selected,reached YaW beacon(Yh guestFn_process_unchecked_system_transaction)selected ->
Yl selected=Yl beacon ->
forall fin ret,lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->
exists en after last frame msg te tx log builder pl rows n bo arr item fence head,
reached(Yh guestFn_process_unchecked_system_transaction)selected Ycl en /\
reached Ycl en Yax after /\
evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Ya after(strlit "child")frame /\Ya after(strlit "msg")msg /\
opened_child_layout after frame /\Ylw after frame /\
Yj after frame 112=panSem.Word msg /\Yg4 after msg te /\
YcR after bs pl rows n bo arr tx log builder msg fence head /\
YfK after msg bs /\Yc8 after frame msg /\
Yah bs tx /\w2n YF<=w2n bs /\
YbR after bs ws item /\Yul after ws bs lo hi /\
Yp1 start after ws lo hi.
Proof.
intros D start Site Cut Prior Saved.
destruct(YgaH input ctxt s0 k sys lower D Site Cut Prior Saved)
as(beacon & first & bs & pl & rows & n & bo & arr & ws & item & Beacon & First & Frame & Choice &
Base & Bs & Tables & KeyOrder & Workspace & Cache & Older & lo & hi & SourceLow & Forest & Registry).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspace|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(Yn _ _ _ _ _ _ Beacon Selected)as Reach.
assert(SelectedFrame:Yl selected=Yl first)by(now rewrite Same,Frame).
assert(BsSelected:FLOOKUP(globals selected)(strlit "bs")=Some(ValWord bs))
by(rewrite(f_equal(@globals _ _)SelectedFrame:globals selected=globals first);exact Bs).
assert(SelectedTables:YEJ selected bs pl rows n bo arr)
by(change(YEJ(Yl selected)bs pl rows n bo arr);rewrite SelectedFrame;exact Tables).
pose proof(YapM first selected bs ws item SelectedFrame Cache)as SelectedCache.
pose proof(YaSK first selected ws bs lo hi SelectedFrame(proj1(proj2(proj2 Forest))))as SelectedForest.
destruct(YgXh input ctxt s0 k selected fin lower bs pl rows n bo arr ret ws item
D Reach Prior Saved Enough Run Base BsSelected SelectedTables KeyOrder Workspace SelectedCache Older)
as(en & after & last & frame & msg & te & tx & log & builder & Entry & At & Ret & (Child & Message) &
Open & Packet & Link & Empty & Group & Cached & (Order & Floor) & (fence & head & Active & Inputs & Warm) & Preserve & OlderOpen).
destruct Group as(hp & old & new & Ptr & _ & Limit & BsBefore & TxBefore & BsKeep & _).
assert(Alloc:YaG(w2n bs)(globals after))by(exists hp;split;[exact Ptr|lia]).
assert(Protected:Yul after ws bs lo hi)
by(exact(conj BsKeep(conj Alloc(conj(Preserve lo hi SelectedForest)
(proj2(proj2(proj2 Forest))))))).
assert(RegistryAfter:Yp1 start after ws lo hi).
{ apply(YfjJ start first after bs ws lo hi).
- exact(YabZ start first selected after bs
(YaSL start first selected bs SelectedFrame)OlderOpen).
- exact Registry.
- exact(YaeS first bs ws item Cache).
- exact(proj2(proj2(proj2 Forest))).
- destruct(proj2(proj2(proj2 Workspace)))as(nib & Binding & _);now exists nib. }
exists en,after,last,frame,msg,te,tx,log,builder,pl,rows,n,bo,arr,item,fence,head.
repeat first[assumption|split].
Qed.
End QdBn.

Module QdBo.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import ffi.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdBn Qc1y QcIj QatJ QaAf QaS Qae QG QJ QaW Qaa Qai QaN Qdh Qdm Qb2 Qcn QaQ Qft QFx QaM Qcl QcX Qac QT QN Qaf Qrw Qba Qbk Qah QAY QtX Qdj Qcs.

Import QaKc.
Open Scope N_scope.
Local Opaque evaluate.

Local Example child_tail_keeps_bs:
keeps_key(strlit "bs")Ydm Yax=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YjcX input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
exists beacon first ws bs lo hi,
reached QG.entry_call start YaW beacon /\
reached YaW beacon(Yh guestFn_process_unchecked_system_transaction)first /\Yl first=Yl beacon /\
(first=sys \/Y0G Yk9 beacon YqL first sys) /\
Y5G lo hi /\Yba start ws /\
forall selected,reached YaW beacon(Yh guestFn_process_unchecked_system_transaction)selected ->
Yl selected=Yl beacon ->
forall fin ret,lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->
exists after last child,
reached(Yh guestFn_process_unchecked_system_transaction)selected Yax after /\
evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),last) /\
((evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),last) /\
exists finish,YAL true after finish last(ValWord child)) \/
exists launch launched item,reached Yax after Ycq launch /\
evaluate(Ycq,launch)=(Some(panSem.Return(ValWord child)),launched) /\
hi<=w2n ws /\w2n bs<=scratchStart /\lower<=clock launch /\
FLOOKUP(globals launch)(strlit "bs")=Some(ValWord bs) /\
YbR launch bs ws item /\YFu launch ws bs lo hi /\
Yp1 start launch ws lo hi).
Proof.
intros D start Site Cut Prior Saved.
destruct(YjcY input ctxt s0 k sys lower D Site Cut Prior Saved)
as(beacon & first & ws & bs & lo & hi & Beacon & First & Frame & Choice & SourceLow & Workspaces & Opens).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspaces|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(Yn _ _ _ _ _ _ Beacon Selected)as Reach.
destruct(Opens selected Selected Same fin ret Enough Run)
as(en & after & last & child & msg & te & tx & log & builder & pl & rows & n & bo & arr & item & fence & head &
Entry & At & Ret & Child & Msg & Layout & Packet & Link & Empty & Group & Inputs & Warm & Order & Floor & Cache & Forest & Registry).
pose proof(Yn _ _ _ _ _ _ Entry At)as Tail.
pose proof(YaN _ _ _ _ Tail)as Time;rewrite Run,Ret in Time;cbn[snd]in Time.
assert(Last:lower<=clock last)by(lia).
assert(PriorPlus:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
exists after,last,child;split;[exact Tail|split;[exact Ret|]].
destruct(YgWZ input ctxt s0 k selected after last lower child bs pl rows n bo arr tx log builder msg te fence head ws item
D Reach Tail Prior Saved ltac:(rewrite Run;exact Enough)Last Layout Link Empty Inputs Warm Group Order Floor Workspaces Cache Ret)
as[Fail|(post & Prepared & Finishes & Cached & Protect & OlderPrep)].
- now left.
- right.
destruct(YgP _ _ _ _ root_frame_launch_path _ _ _ _ _ Prepared Finishes)
as(launch & launched & Path & Launch & _ & RunLaunch).
assert(ReachPost:reached QG.entry_call start prepared post)
by(exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Reach Tail)Prepared)).
assert(PostTime:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finishes);lia).
assert(Fence:w2n bs<=scratchStart).
{ destruct(proj1(proj2 Forest))as(hp & Heap & Fit & Limit).
change(w2n hp<=scratchStart)in Limit;lia. }
destruct(Yg8K input ctxt s0 k lower post launch bs ws item
D PriorPlus SavedPlus ReachPost PostTime Path Fence Cached)as(LaunchCache & Keeps & OlderLaunch).
assert(TimeLaunch:lower<=clock launch).
{ pose proof(YaN _ _ _ _ Launch)as AfterLaunch.
rewrite Ret,RunLaunch in AfterLaunch;cbn[snd]in AfterLaunch.
pose proof(evaluate_clock _ _ _ _ RunLaunch);lia. }
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _
(YN _ _ C _ _(Yn _ _ _ _ _ _ Reach Tail))child_tail_keeps_bs Launch))as Bs.
exists launch,launched,item;split;[exact Launch|split;[exact RunLaunch|]].
split;[exact(proj2(proj2(proj2 Forest)))|split;[exact Fence|split;[exact TimeLaunch|split;[rewrite Bs;exact(proj1 Forest)|split;[exact LaunchCache|]]]]].
split;[exact(Keeps lo hi(Protect lo hi(proj1(proj2(proj2 Forest)))))|].
apply(YfjJ start after launch bs ws lo hi).
+ exact(YabZ start after post launch bs OlderPrep OlderLaunch).
+ exact Registry.
+ exact(YaeS after bs ws item Cache).
+ exact(proj2(proj2(proj2 Forest))).
+ destruct(proj2(proj2(proj2 Workspaces)))as(nib & Binding & _);now exists nib.
Qed.
End QdBo.
