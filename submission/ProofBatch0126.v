From Candidate Require Import ProofBatch0111 ProofBatch0079 ProofBatch0078 ProofBatch0073 ProofBatch0054 ProofBatch0060 ProofBatch0022 ProofBatch0067 ProofBatch0046 ProofBatch0068 ProofBatch0070 ProofBatch0009 ProofBatch0000 ProofBatch0018 ProofBatch0035 ProofBatch0004 ProofBatch0001 ProofBatch0076 ProofBatch0069 ProofBatch0065 ProofBatch0055 ProofBatch0047 ProofBatch0023 ProofBatch0042 ProofBatch0043 ProofBatch0014 ProofBatch0005 ProofBatch0125 ProofBatch0041 ProofBatch0074 ProofBatch0015 ProofBatch0057 ProofBatch0059 ProofBatch0013 ProofBatch0104 ProofBatch0088 ProofBatch0053 ProofBatch0052 ProofBatch0072 ProofBatch0089 ProofBatch0051 ProofBatch0112 ProofBatch0103 ProofBatch0044 ProofBatch0114 ProofBatch0056 ProofBatch0080 ProofBatch0063 ProofBatch0062 ProofBatch0034 ProofBatch0124 ProofBatch0039 ProofBatch0027 ProofBatch0016 ProofBatch0071 ProofBatch0012 ProofBatch0084 ProofBatch0102 ProofBatch0066 ProofBatch0003 ProofBatch0094 ProofBatch0093 ProofBatch0075 ProofBatch0105 ProofBatch0120 ProofBatch0006 ProofBatch0030 ProofBatch0049 ProofBatch0045 ProofBatch0037 ProofBatch0082 ProofBatch0083 ProofBatch0024 ProofBatch0028 ProofBatch0081 ProofBatch0090 ProofBatch0026 ProofBatch0091 ProofBatch0116 ProofBatch0086 ProofBatch0087 ProofBatch0036 ProofBatch0038 ProofBatch0064 ProofBatch0077 ProofBatch0033 ProofBatch0058 ProofBatch0011 ProofBatch0019 ProofBatch0007 ProofBatch0121 ProofBatch0123 ProofBatch0122 ProofBatch0092 ProofBatch0061 ProofBatch0040 ProofBatch0020 ProofBatch0029 ProofBatch0085 ProofBatch0119 ProofBatch0100 ProofBatch0101 ProofBatch0097 ProofBatch0096 ProofBatch0099 ProofBatch0095 ProofBatch0098.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require Lia.
From Galette.cakeml.semantics.ffi Require ffi.

Module QJ4.
Import QbrO.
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
Import Qa3c QWn QaAA QayO QaPl QaLg QaMU QaA Qiw QbR QbM Qew Qas QiW QhO Qm8 QY QT Qah QaP3 Q6F Qa3b QU QbC Qan QZ Qaj Qfn Qvv Q9f QAk Qa00 QaHu QavM QaNx Qa3e QaNy QaPk QeP QQ Qa6 Qcs Qab Qai Qdp QaFC Qawp Qaf QJ QaW Qa3d Qac QP8 QclJ QbZe QbA QaEz QUI Qzi Qes Qix Qaa QaG QaR QN QMP QaMT QXn QaAk Qaq Qar Qa3 QG Qaz QsV Qxh QaO QfG Qcg QbJ Qad Qazl QNs QCI QaiP.
Import QdF QiG.
Open Scope N_scope.
 
Definition Yr4(reserve:word 64->N->Prop) {F}(u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=
YdB u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X u dir packet) /\
YwR u dir buf tx reserve /\YrR u bs /\w2n tx<=w2n(Y8(memory u)tx 40) /\named_storage_index_covered u X.
Lemma YVl(reserve:word 64->N->Prop) {F}(u v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
Yl v=Yl u -> Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
Yr4 reserve v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E(Reg & Span & S & Ptr & Cov);split;[exact(YHG u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)|split;[exact(Y0l u v dir buf tx reserve E Span)|split;[exact(YKc u v bs E S)|]]].
split;[change(w2n tx<=w2n(Y8(memory(Yl v))tx 40));now rewrite E|exact(YaPB u v X X(YB5 u v E)(fun _ _ H=>H)Cov)].
Qed.
Theorem Yfi1(reserve:word 64->N->Prop) {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->
sourceBase<=w2n msg ->YdB u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X u dir packet) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
YnK x u tx ->
YwR u dir buf tx reserve ->Yq0 u z /\ YwR z dir buf tx reserve /\Y8(memory z)tx 40=Y8(memory u)tx 40.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span.
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
destruct Input as(Runtime & Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb5 20(YV r)key /\ Ybb u h r /\Yj u tx 16=Word(Yv r)).
{ intros key K;destruct(Y64 start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h & r & Ptr & Row & Field & W & Words).
destruct(Y83 x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top & Now & Slot);exists r,top;auto. }
assert(Body:List.In cmd YYT)by(change(List.In cmd(map snd Ysj));apply in_map_iff;exists(f,cmd);auto).
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key(Yae flag)Y9v cmd=true).
{ intros[];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & Storage & ix & Named & Width60 & Ready60 & Guard) & IX).
destruct Runtime as(h & os & fs & ws & Ptr & A & Max & BT & TF & FM & MF & FP & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Yale u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(YhmT start en b u z hp dir parts records zones f vs cmd ls rt rv ix M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand(conj Ready60 Guard))
as(top & more & rs & zs & Grow & Step & End & Live & GuardT).
split;[exact(YatX u z hp top ix H Named Ready60 ltac:(rewrite(Yao _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named)Live)|].
split.
- apply(YcCN z dir buf tx reserve top ix);[rewrite(Yao _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named|exact Live|exact(Span hp ix H Named Ready60)].
- destruct(Yaih start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(_top & _parts & _rs & _zs & _ & _ & _ & Keep).
unfold Y8;rewrite(Keep tx 72 _(proj1(proj2 Regions)));[reflexivity|unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
Qed.

Theorem YlMZ(reserve:word 64->N->Prop) {F}(start en b x z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 F->Prop):
let Reg:=fun u X=>Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
let Inv2:=fun u=>Inv u /\Carry u in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
reached Ybk en YbG b ->reached YbG b Ydw x ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->sourceBase<=w2n msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->YbA x msg ->
(forall u v,Yl v=Yl u ->Carry u ->Carry v) ->
(forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ydw x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->Carry x ->
YlA Ydw x Inv2(Yvy Yd7Q) ->
evaluate(Ydw,x)=(None,z) ->Inv2 z.
Proof.
intros Reg Tables Inv Inv2 M Base Root Build Scan Range Low Rx Capture Init Stable CF CV Cx Rest Run.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan)))as C.
assert(Frame:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X & Inc & T) & Su) & (Slot & Fields) & Early);split;[split;[exists X;split;[exact Inc|];destruct T as[T Mk];split;[exact(YVl reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E T)|exact(YyA u v bs tx buf arr msg owns X E Mk)]|exact(Ynm u v msg E Su)]|].
split;[split|];[change(Yj(Yl v)tx 16=Yj x tx 16);now rewrite E|intros aw H off I;change(Yj(Yl v)aw off=Yj x aw off);rewrite E;exact(Fields aw H off I)|].
intros a W;change(memory(Yl v)a=memory x a);rewrite E;exact(Early a W). }
assert(Frame2:forall u v,Yl v=Yl u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Fns:YlA Ydw x Inv2 QaAA.account_scan_writer).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
unfold QaAA.account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Other|Vec];[exact(Rest _ _ _ _ _ _ _ Here Call Other Entry _ _ Exec Pre)|].
destruct Pre as[Pre CPre].
pose proof(YeP Ydw x site caller f args body ls rt(Yac _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs & Args & Look & _);rewrite(YcV _ _ _ _ C Here)in Look.
unfold Yvy in Vec;apply existsb_exists in Vec as(name & Ns & Eq);apply bool_decide_spec in Eq;subst name.
assert(Target:List.In(f,body)Ysj).
{ change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))in Ns;destruct Ns as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];cbn[Ysj List.In];auto. }
set(u:=set_locals ls(dec_clock caller))in *.
destruct(Frame(Yl caller)u eq_refl Pre)as((Avail & Su) & Ret & Early).
destruct Avail as(X & Inc & Facts).
destruct(proj1 Facts)as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as T.
destruct(YYu u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)as(Group & Cat).
pose proof(Yd74 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret)as Next.
destruct(Yfi1 reserve start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret Span)as(Origin & SpanT & Word).
pose proof(YceI start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret)as Adv.
assert(SepT:YrR last bs).
{ apply(Yao3 u last bs Origin);[|exact(Yach last bs tx msg fence first owns(proj1 Next))|exact Apart].
intros h r P R S W CW;exact(Adv W CW h r P R S). }
assert(FloorT:w2n tx<=w2n(Y8(memory last)tx 40))by(now rewrite Word).
assert(Good:Reg last X)by(exact(conj Next(conj SpanT(conj SepT(conj FloorT(YaPB u last X X Origin(fun _ _ O=>O)CovIx)))))).
destruct(Yc8g start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Group Cat Rx Capture Ret)as(Keep & Slot & Fields).
enough(Old:Inv last).
{ split;[exact(Frame last(Yl last)eq_refl Old)|exact(CF last(Yl last)eq_refl(CV u last f vs body ls rt rv Target Look At Exec(Frame(Yl caller)u eq_refl Pre)Old(CF(Yl caller)u eq_refl CPre)))]. }
split;[split;[exists X;split;[exact Inc|];split;[exact Good|destruct(proj2 Facts)as(Mk & Buf & Prefix & Index & LC);split;[exact(Yd76 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret Mk)|exact(conj Buf(conj Prefix(conj(YceI start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X Index)(Yd75 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X LC))))]]|exact(Yg2h start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec T Su Rx Capture Ret)]|split;[split|]].
- exact(eq_trans Slot(proj1 Ret)).
- intros aw H off I;rewrite(Fields aw ltac:(now rewrite(proj1 Ret))off I);exact(proj2 Ret aw H off I).
- intros a W;destruct(Range a W)as(L & U);exact(eq_trans(Keep a L U)(Early a W)). }
assert(Calls:YlA Ydw x Inv2(fun f=>Yvy QaEz.scan_readers f ||QaAA.account_scan_writer f)).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(Fns _ _ _ _ _ _ _ Here Call Writer Entry _ _ Exec Pre)].
eapply(Ye4J Ydw x Inv2[]C);[intros site0 caller0 f0 args0 body0 ls0 rt0 R0 C0 Bad;discriminate Bad|exact Here|exact Call|apply Bool.orb_true_iff;now left|exact Entry|exact Exec|exact Pre]. }
apply(Frame2(Yl z)z eq_refl).
apply(Y0R Ydw x Inv2 C(fun _=>false)_ Calls ltac:(intros p Bad;discriminate Bad)_ checked_account_scan_writers _ _ _(lr0 _ _)Run Logic.I).
apply(Frame2 x(Yl x)eq_refl);split;[split;[exact(conj Init Stable)|split;[split;intros;reflexivity|intros;reflexivity]]|exact Cx].
Qed.

Theorem YlMN(reserve:word 64->N->Prop)input ctxt s0 k out en b x z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
let Inv2:=fun u=>Inv u /\Carry u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->reached YbG b Ydw x ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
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
refine(YlMZ reserve start en b x z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns wanted seed Carry M Base(Yn _ _ _ _ _ _ Root Sys)Build Scan Range Msg(Ypw x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Capture(ex_intro _ X0(conj Inc0(conj Initial Mark0)))Stable CF CV Cx _ Run).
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
destruct(YVl reserve x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X0 Fr Initial)as(Input & Span & Apart & ReadFloor & CovIx).
destruct(YyA x u bs tx buf arr msg owns X0 Fr Mark0)as(MkX & Xb & Xp & IndexCov & LookupCov).
set(prefix:=w2n arr+128-88);assert(Wide:lo<=88+prefix)by(unfold prefix;lia).
destruct(Yhpz reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X0 prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture
(Ypw x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Xb Xp Wide IndexCov(conj Input(conj Span(conj Apart(conj eq_refl(YB5 u u eq_refl)))))Align(Ynm x u msg Fr Stable)Ev ltac:(lia))as(_ & Y & Ext & LookupAfter & NewIndexes & Got & NewSpan & NewSep & Eq40 & EndOrigin).
assert(FloorT:w2n tx<=w2n(Y8(memory fin)tx 40))by(now rewrite Eq40).
assert(PrevMk:YaDb u bs tx Y)by(destruct MkX as(Key0 & Cover);split;[exact(Ext _ _ Key0)|intros h r H R S b0 len Piece;exact(Ext _ _(Cover h r H R S b0 len Piece))]).
destruct(YeAr input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(Build_record_table 40 52 56 8)ltac:(cbn;tauto)D Root ToScan At Ku Nu L F I Before Hi U P Capture
(Ypw x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))
(Yq8 x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(Ynm x u msg Fr Stable)Ev ltac:(lia))as(_ & Peer).
pose proof(YeTV u fin bs tx msg fence first owns Y(proj1(Yq8 x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init))Peer PrevMk)as Mk.
enough(Old:Inv(Yl fin))by(exact(conj Old(CIdx caller ls fin rv At Ev ltac:(lia)Pre Old CPre))).
split;[split;[exists Y;split;[intros p k0 A0;exact(Ext p k0(Inc0 p k0 A0))|];split;[|exact(YyA fin(Yl fin)bs tx buf arr msg owns Y eq_refl(conj Mk(conj(Ext _ _ Xb)(conj(Ext _ _ Xp)(conj NewIndexes(LookupAfter LookupCov))))))];exact(YVl reserve fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y eq_refl(conj Got(conj NewSpan(conj NewSep(conj FloorT(YaPB u fin X0 Y EndOrigin Ext CovIx))))))|exact(Ynm fin(Yl fin)msg eq_refl Sf)]|].
pose proof(YuP x u fin tx(Yfx owns lo bs arr buf) (YF3 x u tx _ Fr)Obs)as(Dsc & W).
split;[exact Dsc|intros a Own;exact(W a(Words a Own))].
- unfold Yvy in Code;apply existsb_exists in Code as(nm & [<-|[]] & E);apply bool_decide_spec in E;subst f.
pose proof(YeP Ydw x site caller _ args cmd ls rt(Yac _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs & Args & Look & _);rewrite(YcV _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_get_code).
set(u:=set_locals ls(dec_clock caller))in *.
pose proof(Yn _ _ _ _ _ _ ToScan At)as To.
pose proof Pre as PreKeep;destruct Pre as(((X & Inc & T & Mk) & Sc) & (Slot & Fields) & Early).
destruct(YVl reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Plain.
destruct(YyA(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as(Cover & Xb & Xp & Cov & LC).
pose proof(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoV input ctxt s0 k out _ u D Root To)as(owner & B & Sk).
destruct(proj1 Tu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
destruct(Yewe u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet Mu Sk Ord Low Cover Plain Ev)as(_ & Mf).
destruct(Yd5h reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Ygy u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>YaJH u fin hp top X H T))as(Done & Origin & NewSpan & Eq40).
assert(FloorT:w2n tx<=w2n(Y8(memory fin)tx 40))by(now rewrite Eq40).
assert(NewSep:YrR fin bs).
{ apply(Yao3 u fin bs Origin);[|exact(Yach fin bs tx msg fence first owns(proj1 Done))|exact Apart].
intros heap1 row1 Hp1 Ready1 Slot1 Zone CZ;exact(Ycez u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Zone Mu Sk Ord Low Tu Ev CZ heap1 row1 Hp1 Ready1 Slot1). }
pose proof(Ycez u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Mu Sk Ord Low Tu Ev Cov)as CI.
assert(CY:YAy fin bs(Ygy u fin X))by(intros hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece;left;exact(CI hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece)).
pose proof(YeiA u fin bs pl rows n bo arr tx log buf packet stop msg fence first rv X(Ygy u fin X)Mu Sk Ord(proj1 Tu)LC(fun p len O=>or_introl O)Mf Ev)as FinalCov.
pose proof(YfEW u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(Ynm(Yl caller)u msg eq_refl Sc)Ev)as Sf.
destruct(YfEY u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev)as((Slot' & Fields') & W).
enough(Old:Inv(Yl fin))by(exact(conj Old(CCode caller ls fin rv At Ev PreKeep Old CPre))).
split;[split;[exists(Ygy u fin X);split;[intros p k0 A0;exact(or_introl(Inc p k0 A0))|];split;[exact(YVl reserve fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Done(conj NewSpan(conj NewSep(conj FloorT(YaPB u fin X(Ygy u fin X)Origin(fun _ _ A=>or_introl A)CovIx))))))|exact(YyA fin(Yl fin)bs tx buf arr msg owns _ eq_refl(conj Mf(conj(or_introl Xb)(conj(or_introl Xp)(conj CY FinalCov)))))]|exact(Ynm fin(Yl fin)msg eq_refl Sf)]|].
split;[split|];[exact(eq_trans Slot' Slot)|intros aw H off J;exact(eq_trans(Fields' aw(eq_trans Slot H)off J)(Fields aw H off J))|].
intros a A;destruct(Words a A)as(_ & _ & _ & _ & base & len & Own & Word).
exact(eq_trans(W base len a Own Word(Selected a A))(Early a A)).
Qed.
End QJ4.

Module Qcwu.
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
Import QWn QbaT Qa8x QbgD QaBV QXp QaA Qcp QbR Qbb QbM Q3n QbgC Qeb Qew Qas QhO QY QT QU QlY Qau QbC Qan QZ Qaj Qfn QaVc Q9f QAH QaHu QYY QaI QQ QKs Qcs QQA Qab Qai Qbn QaFC ProtectedGlobal Qip Qaf QJ QaW Qac QbW QP8 QbZe Qccm QbA Qzi Qix Qcm Qk2 Qmy Qaa QDZ QaG QN QMP Qaq Qar QG Qi4 Qxh Qad Qa4 Qbm Qcb Qaun QfN QfW.
Open Scope N_scope.

 

Theorem YlME(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yq2 false)s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->Yay s h r ->Yj s bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len) ->
(forall h r,Yo s h ->Yay s h r ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) ->forall b len,YV r b len ->X b len) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->YbA s msg ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
YwR s dir buf tx reserve ->YrR s bs ->(forall h b len,Yo s h ->K b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h /\lo<=w2n b) ->
(forall b len,K b len ->YS b len buf 64) ->
(forall h r,Yo s h ->Ybb s h r ->Yj s bs 72=Word(Yv r) ->Yat K r) ->
(forall h r,Yo s h ->Yay s h r ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) ->Yat(YtV K buf)r) ->
evaluate(Yq2 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yb0 K s t.
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep KBd KBf K72 KAI Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
destruct(Yamc false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:YhJ g aw addr)by(change(YhJ(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaD=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaD=Some(ValWord nib));now rewrite En).
assert(SgT:=YHG s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yo g h ->Yay g h r ->Yj g bs 72=Word(Yv r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yo(Yl g)hp)in Hp;now rewrite En in Hp|change(Yay(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yv r))in S;now rewrite En in S]. }
destruct(Yd5j reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Y0l s g dir buf tx reserve En Span)(YKc s g bs En InitialSep)Read ltac:(lia))as(_ & OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).

pose proof(proj1 Init)as(hs & os & fs & ws & Hs & Als & Ms & BsTx & TxF & FM & MF & FH & Bsg & Tsg & Bl & Tl & Wl & Gr & ND & OB).
destruct(Ybg s bs _ _ YaC Bl ltac:(apply List.in_or_app;right;now left))as(xs & q & ys & Eq & (Slot72 & _ & _)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
pose proof(proj1(proj1 Gr q Iq))as Rq.
assert(G72:Yj s bs 72=Word(Yv q))by(exact(proj2 Slot72)).
pose proof(K72 hs q Hs Rq G72)as Kq.
assert(Lm:lower<=clock m)by lia.
assert(Hg:Yo g hs)by(change(Yo(Yl g)hs);rewrite En;exact Hs).
assert(Cg:code g=Yi)by(change(code(Yl g)=Yi);rewrite En;exact C).
destruct(Yhk(YP9 false)g m(w2n hs)v Cg eq_refl eq_refl eq_refl(ex_intro _ hs(conj Hg(conj(N.le_refl _)Ms)))Read)as(hm & Hm & HmB).
assert(KeepM:Yb0 K s m).
{ destruct(YoL block_lookup_tail g g m addr v(reached_root _ _)Cg Ga Read)as[Fm|(en2 & fin2 & before & last2 & rv2 & Mk & Entry2 & In2 & Exec2 & Next2 & _ & Visit2 & RunW & Exit2)].
- intros b len c Kb Cc;change(memory(Yl m)c=memory s c);rewrite Fm;change(memory(Yl g)c=memory s c);rewrite En;reflexivity.
- assert(Ce2:code en2=Yi)by(change(code(Yl en2)=Yi);rewrite Entry2;exact Cg).
assert(Bs2:FLOOKUP(globals en2)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en2))(strlit "bs")=Some(ValWord bs));rewrite Entry2;change(FLOOKUP(globals(Yl g))(strlit "bs")=Some(ValWord bs));rewrite En;exact Bsg).
assert(Sl2:Yaj en2 bs 72(Yv q))by(change(Yaj(Yl en2)bs 72(Yv q));rewrite Entry2;change(Yaj(Yl g)bs 72(Yv q));rewrite En;exact Slot72).
destruct(Yoj en2 fin2 bs(Yv q)rv2 Ce2 Bs2 Sl2 Exec2)as(en3 & fin3 & v3 & key3 & Entry3 & Exit3 & _ & T3 & K3 & V3 & Body3).
assert(R3:Ybb en3 hs q)by(exact(YGK en2 en3 hs q Entry3(YGK g en2 hs q Entry2(YGK s g hs q En Rq)))).
assert(H3:Yo en3 hs)by(change(Yo(Yl en3)hs);rewrite Entry3;change(Yo(Yl en2)hs);rewrite Entry2;exact Hg).
assert(M3:mapped en3)by(change(mapped(Yl en3));rewrite Entry3;change(mapped(Yl en2));rewrite Entry2;change(mapped(Yl g));rewrite En;exact(path_mapped _ _ _ _ M Full)).
assert(Keep3:forall b len c,K b len ->YA b len c ->memory fin3 c=memory en3 c).
{ intros b len c Kb Cc;destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & _).
exact(YjU en3 fin3 hs q key3(n2w 1)v3 R3 H3 Ms M3 T3 K3 V3 Body3 b len c B1 B2 B3(proj1(YeZ K q)Kq b len Kb)Cc). }
assert(He2:Yo en2 hs)by(change(Yo(Yl en2)hs);rewrite Entry2;exact Hg).
destruct(Yhk(Yh guestFn_record_pre_state_read)en2 fin2(w2n hs)rv2 Ce2 eq_refl eq_refl eq_refl(ex_intro _ hs(conj He2(conj(N.le_refl _)Ms)))Exec2)as(hb & Hf2 & HbB).
assert(Hb:Yo before hb)by(change(Yo(Yl before)hb);rewrite Next2;exact Hf2).
assert(Cb:code before=Yi)by(exact(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Full(Yn _ _ _ _ _ _ G Visit2)))).
assert(ToB:reached QG.entry_call start after_block_read before)by(exact(Yn _ _ _ _ _ _ Full(Yn _ _ _ _ _ _ G Visit2))).
assert(NibB:FLOOKUP(globals before)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out before _ D Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ G Visit2))),<-(YkW input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaN _ _ _ _ Visit2)as TimeW;change(evaluate(YP9 false,g))with(evaluate(block_lookup_tail,g))in Read;rewrite Read,RunW in TimeW;cbn[snd]in TimeW.
assert(KeepW:forall b len c,K b len ->YA b len c ->memory last2 c=memory before c).
{ intros b len c Kb(C1 & C2);destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & B4).
assert(Lo1:w2n nib+64<=w2n c /\w2n YF<=w2n c)by(unfold lo in B4;lia).
apply(YjH before last2 c v Cb);[|exact RunW].
exact(initialized_witness_word input ctxt s0 k before last2 hb nib c lower v D ToB Hb(proj2 HbB)ltac:(lia)NibB(proj1 Lo1)(proj2 Lo1)U P RunW ltac:(lia)). }
intros b len c Kb Cc.
change(memory(Yl m)c=memory s c);rewrite Exit2;change(memory last2 c=memory s c);rewrite(KeepW b len c Kb Cc).
change(memory(Yl before)c=memory s c);rewrite Next2;change(memory(Yl fin2)c=memory s c);rewrite Exit3;change(memory fin3 c=memory s c);rewrite(Keep3 b len c Kb Cc).
change(memory(Yl en3)c=memory s c);rewrite Entry3;change(memory(Yl en2)c=memory s c);rewrite Entry2;change(memory(Yl g)c=memory s c);rewrite En;reflexivity. }
destruct Reg as(RtM & hp2 & parts & records & zones & old & fresh & ai & Ptr & Dir & B & T & G2 & Strong & Sep & NameAI & WidthAI & StartAI & ReadyAI & _).
assert(hp2=hm)by(unfold Yo in Ptr,Hm;rewrite Hm in Ptr;now injection Ptr);subst hp2.
pose proof RtM as(hm' & _ & _ & _ & Hm' & AlM & _).
assert(hm'=hm)by(unfold Yo in Hm',Hm;rewrite Hm in Hm';now injection Hm');subst hm'.
assert(OriginB:YKt s m)by(exact(YBD s g m(YFa s g En)Origin)).
destruct(OriginB hm ai Hm ReadyAI NameAI)as(h0 & H0 & R0 & N0).
assert(h0=hs)by(unfold Yo in H0,Hs;rewrite Hs in H0;now injection H0);subst h0.
pose proof(KAI hs ai Hs R0 N0)as ApartAI.
assert(Ha:Yo a hm)by(change(Yo(Yl a)hm);rewrite After;exact Hm).
assert(RA:Yay a hm ai)by(change(Yay(Yl a)hm ai);rewrite After;exact ReadyAI).
assert(NA:FLOOKUP(globals a)(Yae false)=Some(ValWord(Yv ai)))by(change(FLOOKUP(globals(Yl a))(Yae false)=Some(ValWord(Yv ai)));rewrite After;exact NameAI).
assert(AlA:aligned 3 hm)by exact AlM.
assert(SB:sourceBase<=w2n hm)by(unfold lo in L;change(w2n YF)with 2701132496 in L;unfold sourceBase;lia).
assert(Bounds:forall b len,YtV K buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hm).
{ intros b len[Kb|(-> & ->)];[destruct(KBd hs b len Hs Kb)as(B1 & B2 & B3 & _);lia|unfold lo in L;change(w2n YF)with 2701132496 in L;lia]. }
destruct(Yac8 start a z hm ai buf ret K M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full A)Ha AlA SB(proj2 HmB)WidthAI RA ApartAI Bounds Align ltac:(pose proof(w2n_lt tx);lia)Key NA Alloc)as(top & arrays & _ & _ & _ & _ & _ & _ & KeepZ).
intros b len c Kb Cc.
change(memory(Yl t)c=memory s c);rewrite Exit;change(memory z c=memory s c).
rewrite(KeepZ b len c Kb Cc);[|pose proof(KBf b len Kb)as Sa;destruct Cc;unfold YS in Sa;lia].
change(memory(Yl a)c=memory s c);rewrite After;change(memory m c=memory s c);exact(KeepM b len c Kb Cc).
Qed.
Theorem YfiO(reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y u dir packet) /\ YwR u dir buf tx reserve /\YrR u bs /\Y8(memory u)tx 40=Y8(memory en)tx 40 /\Yq0 en u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->reached Ydw x(Yh guestFn_idx_start_account)en ->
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
evaluate((Yh guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yb0 K en t.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable KBd KBf K72 KAI Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx;pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X /\(Yje en bs tx msg owns X ->Yje a bs tx msg owns X) /\YAy a bs X /\YbA a msg).
set(Same:=fun a:state 64 HostMemory.HostMemory=>(forall key,FLOOKUP(globals a)key=FLOOKUP(globals en)key) /\memaddrs a=memaddrs en /\be a=be en /\forall c,(w2n c+8<=w2n buf \/w2n buf+64<=w2n c) ->memory a c=memory en c).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T & Span & S & W & OrU);split;[exact(YHG u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Y0l u v dir buf tx reserve E Span)(conj(YKc u v bs E S)(conj(eq_trans(f_equal(fun z=>Y8(memory z)tx 40)E)W)(YDH en u v OrU(YB5 u v E))))). }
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
destruct(YdeM reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib & Origin & SpanB & WB).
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
change(reached(Yh guestFn_idx_start_account)en(Yq2 false)a)in Reach;pose proof(YaN _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa1).
pose proof(Moved a Sa)as(MB & M72 & MAI).
pose proof(YlME reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix K D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa1 Arg Slot Row Key Low Hi Align SpanA SepA MB KBf M72 MAI Ev ltac:(lia))as KeepAB.
intros b0 len c Kb C;change(memory b c=memory en c);rewrite(KeepAB b0 len c Kb C).
apply(proj2(proj2(proj2 Sa)));pose proof(KBf b0 len Kb)as A;unfold YS in A;destruct C;lia.
Qed.
End Qcwu.

Module QdM.
Import Qy0 Q6w Qac.
Import QBr.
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
Import words alignment.
Import QWn QayO QaA Qf8 QaBI QbR Qbb QbM Qeb Qew Qas QhO Qm8 QY QT Qah QarM Q6F QNj QU QbC Qan QZ Qaj Qfn QavM QQ Qa6 Qcs Qa9 Qab Qai Qdp Qbn Qaf QJ QbW QP8 QclJ QJ4 Qcwu QbZe QbA Qzi Qes Qix Qcm Qk2 Qaa Qbf QaG QN QcJY Qbco QPz QMP QXn Qaq Qar QG Qaz QsV Qi4 Qxh QwS QaO Qcg QbJ Qad Qbm QaLm QaT Qcb Qazl QNs.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qah.entry_ok(Yae true)Y9v)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition account_snapshot {F}(s t:state 64 F)bs tx :=
YaMw s t bs /\mark_step s t bs tx.

Lemma Yja {F}(s:state 64 F)bs tx:account_snapshot s s bs tx.
Proof. exact(conj(YhL4 s bs)(YKJ s s bs tx eq_refl)). Qed.

Lemma YdM {F}(s u v:state 64 F)bs tx:
Yl v=Yl u ->account_snapshot s u bs tx ->account_snapshot s v bs tx.
Proof.
intros E(B & M);exact(conj(YhL3 s u v bs E B)
(YD3 s u v bs tx M(YKJ u v bs tx E))).
Qed.

Lemma Ycb {F}(s u v:state 64 F)bs tx:
account_snapshot s u bs tx ->account_snapshot u v bs tx ->account_snapshot s v bs tx.
Proof.
intros(B & M)(C & N);exact(conj(YfvS s u v bs B C)(YD3 s u v bs tx M N)).
Qed.

 

Theorem YfiW(reserve:word 64->N->Prop) {F}(u v:state 64 F)bs tx buf arr dir hu os fs:
memaddrs v=memaddrs u ->be v=be u ->Yo u hu ->
List.Forall2(YaP u bs)(block_rows++[YaC])os ->List.Forall2(YaP u tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybb u hu r) ->
w2n bs+80<w2n tx ->w2n tx+72<w2n hu ->
(forall h,Yo v h ->w2n hu<=w2n h) ->
Yb0(scan_kept u bs tx(os++fs))u v ->Yq0 u v ->
YwR v dir buf tx reserve ->w2n tx<=w2n(Y8(memory v)tx 40) ->
(forall h r,Yo v h ->Ybb v h r ->Yv r=Y8(memory v)bs 72 ->Yay v h r) ->
YrR v bs ->
YjJ u bs tx buf arr ->YjJ v bs tx buf arr.
Proof.
intros D Be Hu Bl Tr Rd BsTx TxHu Grow Keep Origin Span Floor Fresh72 Sep P hv old' fresh' ix Hv B' T' R' G' I'.
destruct(Origin hv ix Hv G' I')as(h0 & H0 & G0 & I0).
assert(h0=hu)by(unfold Yo in H0,Hu;rewrite Hu in H0;now injection H0);subst h0.
destruct(P hu os fs ix Hu Bl Tr Rd G0 I0)as(S1 & S2 & S3).
pose proof(Grow hv Hv)as Le;pose proof(w2n_lt hu).
assert(Slot72:Y8(memory v)bs 72=Y8(memory u)bs 72).
{ change(theWord(Yj v bs 72)=theWord(Yj u bs 72));f_equal;apply(YaH0 u v _ bs 80 72 Keep(or_introl(conj eq_refl eq_refl)));lia. }
assert(Slot40:Y8(memory v)tx 40=Y8(memory u)tx 40).
{ change(theWord(Yj v tx 40)=theWord(Yj u tx 40));f_equal;apply(YaH0 u v _ tx 72 40 Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia. }
 
assert(KeptReady:forall r,List.In r(os++fs) ->Yv r<>Y8(memory u)bs 72 ->Yv r<>Y8(memory u)tx 40 ->Ybb v hv r).
{ intros r In N72 N40;destruct(Rd r In)as(L & W & Wide & Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ylh u v hu hv _ _ _(table_lanes r)_ Content Le W eq_refl D Be _).
intros b n a S C;exact(Keep b n a(or_intror(or_intror(ex_intro _ r(conj In(conj N72(conj N40 S))))))C). }
 
assert(Same:forall base specs rows p spec len,(base=bs /\len=80 \/base=tx /\len=72) ->(forall sp,List.In sp specs ->record_offset sp+8<=len) ->
List.Forall2(YaP u base)specs rows ->(forall r,List.In r rows ->List.In r(os++fs)) ->
List.In spec specs ->YaP v base spec p ->Ybb v hv p ->
Yv p<>Y8(memory v)bs 72 ->Yv p<>Y8(memory v)tx 40 ->List.In p(os++fs)).
{ intros base specs rows p spec len Base Off Rows Sub Ins Rp Ready N72 N40.
destruct(Ybg u base specs rows spec Rows Ins)as(pre & r & post & Eq & Rr).
assert(Ir:List.In r rows)by(rewrite Eq;apply List.in_elt).
destruct Rp as((_ & Gp) & _);destruct Rr as((_ & Gr) & _).
assert(Cell:Yj v base(record_offset spec)=Yj u base(record_offset spec)).
{ pose proof(Off spec Ins);destruct Base as[(-> & ->)|(-> & ->)];
[apply(YaH0 u v _ bs 80 _ Keep(or_introl(conj eq_refl eq_refl)));lia|apply(YaH0 u v _ tx 72 _ Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia]. }
rewrite Cell,Gr in Gp;apply Yhru in Gp.
rewrite Slot72 in N72;rewrite Slot40 in N40.
assert(r=p).
{ apply(Ya6 v hv hv r p);[apply KeptReady;[exact(Sub r Ir)|rewrite Gp;exact N72|rewrite Gp;exact N40]|exact Ready|exact Gp]. }
subst r;exact(Sub p Ir). }
split;[exact S1|split;[|exact S3]].
intros b len c k Prot Sg.
destruct Prot as[(-> & ->)|[(-> & ->)|(p & In & PS)]].
- exact(S2 _ _ c k(or_introl(conj eq_refl eq_refl))Sg).
- exact(S2 _ _ c k(or_intror(or_introl(conj eq_refl eq_refl)))Sg).
- pose proof(R' p In)as Rp.
destruct(classic(Yv p=Y8(memory v)bs 72))as[E72|N72].
{ exact(proj2 Sep hv ix p Hv G' I'(Fresh72 hv p Hv Rp E72)E72 b len c k PS Sg). }
destruct(classic(Yv p=Y8(memory v)tx 40))as[E40|N40].
{ pose proof(Ytj v hv p b len Rp PS)as Above.
pose proof(proj1(proj2(Span hv ix Hv G' I' c k Sg)))as Below.
right;rewrite E40 in Above;lia. }
assert(Ip:List.In p(os++fs)).
{ apply List.in_app_iff in In;destruct In as[In|In].
- destruct(YajF _ _ _ _ B' In)as(spec & Is & Rs).
exact(Same bs _ os p spec 80(or_introl(conj eq_refl eq_refl))YcgC Bl(fun r I=>List.in_or_app _ _ _(or_introl I))Is Rs Rp N72 N40).
- destruct(YajF _ _ _ _ T' In)as(spec & Is & Rs).
exact(Same tx _ fs p spec 72(or_intror(conj eq_refl eq_refl))Yazd Tr(fun r I=>List.in_or_app _ _ _(or_intror I))Is Rs Rp N72 N40). }
exact(S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS))))Sg).
Qed.

Theorem Yfi2(reserve:word 64->N->Prop) {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X Y:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ybk en YbG b ->
reached YbG b Ydw x ->reached Ydw x cmd u ->
evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->
Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
Yr4 reserve z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
YnK x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YjJ u bs tx buf arr ->(YNA u z tx /\account_snapshot u z bs tx) /\YjJ z bs tx buf arr /\(forall a,YA tx 72 a ->memory z a=memory u a).
Proof.
intros M Base Root Target Look Build Scan At Run Low Ru Rz Rx Capture Retained BsBuf BufTx P.
destruct Ru as(Input & Span & Apart & ReadFloor & CovIx).
destruct Rz as(InputZ & SpanZ & SepZ & FloorZ & _).
destruct(Yfi1 reserve start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv X M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span)as(Origin & _ & _).
pose proof(YbNQ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Fresh.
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
assert(MarkStep:mark_step u z bs tx).
{ refine(Ygnj u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept _ _).
- intros r Ir;exact(Fresh hp r H(Rd r(in_or_app _ _ _(or_introl Ir)))).
- intros r Ir _ a C;exact(Keep _ _ a(Sep r(in_or_app _ _ _(or_introl Ir))_ _(or_introl(conj eq_refl eq_refl)))C). }
split;[split;[exact(YcAv u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YcgG u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YfiW reserve u z bs tx buf arr dir hp os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanZ FloorZ
(YbNQ z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputZ)SepZ P).
Qed.

Theorem YfiT(reserve:word 64->N->Prop)input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_code)u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->
Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydc u bs tx buf arr msg owns X ->
Yr4 reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YjJ u bs tx buf arr ->(YNA u fin tx /\account_snapshot u fin bs tx) /\YjJ fin bs tx buf arr /\(forall a,YA tx 72 a ->memory fin a=memory u a).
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
destruct(Yd5h reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Ygy u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>YaJH u fin hp top X H T))as(_ & Origin & _ & _).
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
assert(MarkStep:mark_step u fin bs tx).
{ refine(Ygnj u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(lia)Kept _ _).
- intros r Ir;exact(YbNQ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong hu r H(Rd r(in_or_app _ _ _(or_introl Ir)))).
- intros r J N40 a C.
assert(Ir:List.In r(os++fs))by(apply in_or_app;now left).
assert(S:YV r(Yv r)88)by(left;auto).
assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr & Wr & Wide & Live).
destruct(Ycu u hu _ _ _ _ Live Lr Wide(Yv r)88 S)as(B1 & B2 & B3).
apply(Keep(Yv r)88 a B1 B2 B3);[|intros c w Sc|exact C].
+ pose proof(proj2(proj1 Gr r Ir')key 64(Yv r)88 KeyOwn S)as Ap;unfold YS in *;lia.
+ refine(proj2 Gr q r Iq Ir' _(Yv r)88 c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
split;[split;[exact(YcAv u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YcgG u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YfiW reserve u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF
(YbNQ fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ StrongF)SepF P).
Qed.

Theorem YfiU(reserve:word 64->N->Prop)input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->reached Ydw x(Yh guestFn_idx_start_account)u ->
FLOOKUP(globals u)Ybz=Some(ValWord buf) ->FLOOKUP(globals u)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YAy u bs X ->
Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
aligned 3 buf ->YbA u msg ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
Yr4 reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->
YjJ u bs tx buf arr ->(YNA u fin tx /\account_snapshot u fin bs tx) /\YjJ fin bs tx buf arr /\(forall a,YA tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf Prot.
destruct Ru as(Input & Span & Apart & ReadFloor & CovIx).
destruct Rf as(InputF & SpanF & SepF & FloorF & _).
assert(Initial:YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X u dir packet) /\ YwR u dir buf tx reserve /\YrR u bs /\Y8(memory u)tx 40=Y8(memory u)tx 40 /\Yq0 u u)
by exact(conj Input(conj Span(conj Apart(conj eq_refl(YB5 u u eq_refl))))).
destruct(Yhpz reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable Ev Cut)
as(MarkStep & Y' & _ & _ & _ & (_ & _ & _ & _ & Origin)).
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
pose proof(YfiO reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
destruct(Yhk(Yh guestFn_idx_start_account)u fin(w2n hu)rv Cu eq_refl eq_refl eq_refl(ex_intro _ hu(conj H(conj(N.le_refl _)Lim)))Ev)as(top & Pt & GrowT).
assert(Grows:forall h',Yo fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yo in P';rewrite Pt in P';injection P' as <-;exact(proj1 GrowT). }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom & _ & Byte & _).
pose proof(w2n_lt fence).
split;[split;[exact(YcAv u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YcgG u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YfiW reserve u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF
(YbNQ fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputF)SepF Prot).
Qed.
End QdM.

Module QaqX.
Import Qk2.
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
Import Qbb QY QMQ Qa9 QBr Qx6 QTr QN QPz Qar Qare QaO Qcb.
Import Qy0 QdM Qi4 QZ Qa4 QaR Qaq QaG QbW Qad Qbx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Ydaa {F}(t before:state 64 F)bs tx h os:
memaddrs before=memaddrs t ->be before=be t ->
List.Forall2(YaP t bs)(block_rows++[YaC])os ->
(forall i,i<=48 \/ i=72 ->Yj before bs i=Yj t bs i) ->
(forall q,List.In q os ->Ybb t h q /\Yb0(YV q)t before) ->
account_snapshot t before bs tx.
Proof.
intros Dom Byte Bl Slots Keep.
split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slots;[exact Name|left;cbn[block_rows List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate]|].
destruct(Yz6 _ _ _ Bl spec(in_or_app _ _ _(or_introl J)))
as(q & I & (_ & Field) & _).
rewrite Name in Field;injection Field as Addr.
destruct(Keep q I)as(Q & Same).
assert(q=r).
{ refine(YE0 origin t hp h r q
(YaO origin hp r R)Q(eq_sym Addr)_).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Same b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(Yz6 _ _ _ Bl YaC ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Field) & _).
change(Yj t bs 72=panSem.Word(Yv q))in Field.
rewrite Slots,Field in Name by lia;injection Name as Addr.
destruct(Keep q I)as(Q & Same).
assert(r=q).
{ refine(YE0 t before h hp q r Q
R(eq_sym Addr)_).
intros a C;exact(Same _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;refine(Prev hp q _ Field b len Seg Early).
destruct R as(Base & Width & Stride & Contents).
split;[exact Base|split;[exact Width|split;[exact Stride|]]].
refine(Ylh before t hp hp _ _ _(table_lanes q)_ Contents
(N.le_refl _)Width eq_refl(eq_sym Dom)(eq_sym Byte)_).
intros p k a Piece C;exact(eq_sym(Same p k a Piece C)).
Qed.

Lemma Y1i {F}(t before:state 64 F)bs tx h os:
memaddrs before=memaddrs t ->be before=be t ->
List.Forall2(YaP t bs)(block_rows++[YaC])os ->
(forall i,i<=72 ->Yj before bs i=Yj t bs i) ->
(forall q,List.In q os ->Ybb t h q /\Yb0(YV q)t before) ->
account_snapshot t before bs tx.
Proof.
intros Dom Byte Bl Slots Keep;exact(Ydaa t before bs tx h os Dom Byte Bl
(fun i J=>Slots i ltac:(lia))Keep).
Qed.
End QaqX.

Module QaPv.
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
Import QbX Qbb QY QhW QZ Qa9 QaqX QdM Qbf Qaq Qar Qad Qcb.
Open Scope N_scope.
Import ListNotations.

Lemma Ygtv {F}(s t:state 64 F)bs tx hp old:
88<=w2n bs ->w2n bs+80<=w2n hp ->
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
(forall r,List.In r old ->Yay s hp r) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros Low Fit Bl Ready D B Keep.
refine(Y1i s t bs tx hp old D B Bl _ _).
- intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r I;pose proof(YaO s hp r(Ready r I))as R.
split;[exact R|];intros b size x Seg Cell.
destruct R as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b size Seg)as(L & _ & End).
unfold YA in Cell;apply Keep;lia.
Qed.

Lemma YaVA {F}(s t:state 64 F)bs pl rows n bo arr tx:
YGz s bs pl rows n bo arr ->
Yo s tx ->88<=w2n bs ->w2n bs+80<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(hp & log & buf & old & r & H & _ & _ & _ & _ & _ & Bl & Gr & _)Ptr Low Fit.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
exact(Ygtv s t bs tx tx old Low Fit Bl(fun q I=>proj1(proj1 Gr q I))).
Qed.

Lemma YaFc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp:
YaV s bs pl rows n bo arr tx log builder ->
Yo s hp ->88<=w2n bs ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(top & old & fresh & H & _ & _ & BT & Th & _ & _ & Bl & _ & _ & Gr & _)Ptr Low.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
exact(Ygtv s t bs tx hp old Low ltac:(lia)Bl
(fun q I=>proj1(proj1 Gr q(in_or_app _ _ _(or_introl I))))).
Qed.

Lemma Ydgt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp:
YaV s bs pl rows n bo arr tx log builder ->
Yo s hp ->88<=w2n bs ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(top & old & fresh & H & _ & _ & BT & Th & _ & _ & Bl & _ & _ & Gr & _)Ptr Low D B Keep.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
refine(Y1i s t bs tx hp old D B Bl _ _).
- intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r I;destruct(proj1 Gr r(in_or_app _ _ _(or_introl I)))as(Fresh & Apart).
pose proof(YaO s hp r Fresh)as R.
split;[exact R|];intros b size x Seg Cell.
destruct R as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b size Seg)as(L & _ & End).
destruct(Apart(n2w 88)(w2n bs+80-88)b size ltac:(left;do 5 right;split;reflexivity)Seg)as[A|A];
change(w2n(n2w 88:word 64))with 88 in A;unfold YA in Cell;apply Keep;lia.
Qed.
End QaPv.

Module QdGp.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QU QU9 QaI QQ Qac QcP Qcsu QN Qaq Qar Qbm Qcb Q7j.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YlJM {F}(s t:state 64 F)child tab key bs tx msg fence first owns:
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yaj s child 168 tab ->Yj s msg 152=Word tab ->
YaR s bs tx msg fence first owns ->
evaluate(delegated_warm,s)=(None,t) ->
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->YA b len x ->
memory t x=memory s x.
Proof.
intros M K Ev Frame Slot G Run b len x Low Size Fit Cell.
destruct(YbSl s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
assert(Ms:mapped setter)by(change(mapped(Yl setter));rewrite Input;exact M).
assert(Gs:YaR setter bs tx msg fence first owns)
by(change(YaR(Yl setter)bs tx msg fence first owns);rewrite Input;exact G).
destruct Gs as(hp & old & fresh & ws & H & _ & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & Gr & _).
destruct(Ybg _ _ _ _ _ Warm(or_introl eq_refl))as(pre & selected & post & Where & ((_ & Field) & _)).
change(Yj setter msg 152=Word(Yv selected))in Field.
assert(Name:Yj setter msg 152=Word tab)
by(change(Yj(Yl setter)msg 152=Word tab);rewrite Input;exact Slot).
rewrite Field in Name;injection Name as <-.
assert(I:List.In selected((old++fresh)++ws))by(apply in_or_app;right;rewrite Where;apply in_or_app;right;now left).
pose proof(YaO setter hp selected(proj1(proj1 Gr selected I)))as Ready.
change(memory(Yl t)x=memory(Yl s)x);rewrite Output,<-Input.
exact(YdTe setter last hp selected key(n2w 1)rv b len x Ready H Cap Ms T Key V SetRun Low Size Fit Cell).
Qed.
End QdGp.

Module QaOL.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbb QY Qjc QZ QdL QbW QakC QN Qaq Qar QaO Qad Qeu Qbm QaT QeE Qcd QcC.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Lemma Ya7e {F}(s t:state 64 F)bs tx msg fence first hp top old fresh warm owns:
YFq s bs tx msg fence first hp old fresh warm owns ->
(forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a) ->
Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->memaddrs t=memaddrs s ->be t=be s ->
Yau s ->Yau t.
Proof.
intros(H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)Cold Stop Grow BG TG Dom Byte Links b u B U.
pose proof H as Ptr;unfold Yo in Ptr.
rewrite BG in B;injection B as <-;rewrite TG in U;injection U as <-.
destruct(Links bs tx Bs Ts)as(Order & Fields & hb & q & Pb & Sb & Rb & Wb).
assert(Row:forall base spec r,
(base=tx /\List.In spec tx_rows \/base=bs /\spec=YaC) ->
Yj s base(record_offset spec)=Word(Yv r) ->YaM s hp r ->
YaM t top r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\
Yj s base(record_offset spec)=Word(Yv item)).
{ destruct Kind as[[-> I]|[-> ->]].
- destruct(Ybg s tx _ _ spec Tx I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Block I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item & I & Cell).
destruct(proj1 Gr item(in_or_app _ _ _(or_introl I)))as(Ready & Apart).
assert(Eq:item=r)by(apply(Ya6 s hp hp item r Ready(proj1 Tr));congruence).
subst item;apply(YpT t hp top r Grow);apply(Yed s t hp r Tr Dom Byte).
intros x len a Seg C;apply Cold;right;right;right;exists r,x,len;auto. }
assert(Cells:forall spec,List.In spec tx_rows ->
Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yj;apply Cold;right;left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(Yhg s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite Ptr in Pr;injection Pr as <-.
exists top,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)]].
- unfold Yo in Pb;rewrite Ptr in Pb;injection Pb as <-.
exists top,q;split;[exact Stop|split].
+ destruct Sb as(D & Val);split;[now rewrite Dom|unfold Yj;rewrite Cold;[exact Val|]].
left;unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ exact(conj(Row bs YaC q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)Wb).
Qed.

Lemma YgCj {F}(s t:state 64 F)bs tx msg fence first hp old fresh warm owns:
YFq s bs tx msg fence first hp old fresh warm owns ->
(forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a) ->
(forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
Yau s ->Yau t.
Proof.
intros L Cold Keys Dom Byte.
pose proof L as(H & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
refine(Ya7e s t bs tx msg fence first hp hp old fresh warm owns L Cold _(N.le_refl _)_ _ Dom Byte);
unfold Yo;now rewrite Keys.
Qed.
End QaOL.

Module QdGq.
Import QdM QaqX QZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbT QY QU QU9 QaI QQ Qac QaOL QaS QcP QakC QaG QN Qaq Qar QhU Qad Qbm Qcb Q7j QbSr QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem Yi6R {F}(s t:state 64 F)child tab key bs tx msg fence first owns:
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yaj s child 168 tab ->Yj s msg 152=Word tab ->
YaR s bs tx msg fence first owns ->
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(delegated_warm,s)=(None,t) ->
Yau s ->Yau t /\account_snapshot s t bs tx.
Proof.
intros M K Ev Frame Slot G BsO TxO MsgO Fit Query Run.
pose proof G as(hp & o & f & w & Hp & Al & Cap & B0 & T0 & F0 & F1 & F2 & Bs & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(YbSm s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_ & Updated & Kept).
destruct(YbSl s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
assert(Ms:mapped setter)by(change(mapped(Yl setter));rewrite Input;exact M).
assert(Front:YaG(w2n hp)(globals setter)).
{ pose proof G as(h & os & fs & ws & H & A & Limit & _).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
exists hp;split;[change(Yo(Yl setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YF6(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top & Pt & Span).
assert(Top:Yo t top)by(change(Yo(Yl t)top);rewrite Output;exact Pt).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
destruct(YcdA s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)
as(h & old & fresh & ws & H & Bl & Tr & Warm & Full & Unique & Peers).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
assert(OldPeers:forall r,List.In r(old++fresh) ->Yv r<>tab).
{ destruct(Ybg _ _ _ _ _ Warm(or_introl eq_refl))as(pre & selected & post & Where & ((_ & Field) & _)).
change(Yj s msg 152=Word(Yv selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yv pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yv(old++fresh)++map Yv pre)
(map Yv post)(Yv selected)).
- now rewrite <-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite <-Addr,<-Eq;apply in_map;exact In. }
assert(Reusable:YcS s hp owns((old++fresh)++ws)).
{ split;[|exact(proj2 Full)]. intros r I;destruct(proj1 Full r I)as(R & A).
exact(conj(YaO s hp r R)A). }
pose proof Updated as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BG & TG & _).
intro Links;split.
2:{ refine(Y1i s t bs tx hp old Domain Byte Bl _ _).
- intros i J;unfold Yj;apply(Kept bs 80 _ BsO);unfold YA.
rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros r I;assert(R:List.In r(old++fresh))by(apply in_or_app;auto).
assert(A:List.In r((old++fresh)++ws))by(apply in_or_app;auto).
split;[exact(proj1(proj1 Reusable r A))|].
intros b len x Seg Cell;exact(Peers r b len x A(OldPeers r R)Seg Cell). }
refine(Ya7e s t bs tx msg fence first hp top old fresh ws owns _ _ Top(proj1 Span)BG TG Domain Byte Links).
- unfold YFq;repeat first[assumption|split].
- intros a[B|[T0'|[W|(r & b & len & I & Seg & C)]]].
+ exact(Kept bs 80 a BsO B).
+ exact(Kept tx 72 a TxO T0').
+ apply(Kept fence(w2n first-w2n fence)a MsgO);unfold YA in *;lia.
+ exact(Peers r b len a(in_or_app _ _ _(or_introl I))(OldPeers r I)Seg C).
Qed.
End QdGq.

Module Q4F.
Import QdGp.
Import QaPv QdM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaTG QZ QaX Qae QdGq QaJZ QcC.
Import QaA3 QbSq QbNM Qsw QrB QaA QcP Qage Qas Qap QaI QU9 QsF Qem Qad QbT Qaq QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.

Open Scope N_scope.
Local Opaque evaluate.

Definition YIH {F}(s t:state 64 F)(tx:word 64):=
forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->YA b len x ->memory t x=memory s x.

Theorem Yi6S {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->YG child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yaj copied child 168 first ->Yaj copied msg 152 first ->
YaR copied bs tx msg fence first owns ->
YfN copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
Yau copied ->evaluate(Yj8,copied)=(None,last) ->
exists warmed fin,reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\Yl last=Yl fin /\
Ya warmed(strlit "daddr")key /\YaR warmed bs tx msg fence first owns /\
YfN warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yau warmed /\account_snapshot copied warmed bs tx /\YIH copied warmed tx.
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Links Run.
pose proof(YnF copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Low:88<=w2n bs).
{ destruct Warm as(h0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
exact(proj1(Bounds bs 80 BsO)). }
refine(YbGV copied last child first key bs tx msg fence first owns
(fun s=>YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yau s /\account_snapshot copied s bs tx /\YIH copied s tx)
(fun s=>YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yau s /\account_snapshot copied s bs tx /\YIH copied s tx)
M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yo mid h)by(unfold Yo;now rewrite Globals).
destruct(Y9E copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))as(G & C).
split;[exact C|split].
2:{ split;[|intros b len x _ _ _ _;exact(f_equal(fun m=>m x)Mem)]. exact(YaFc copied mid bs pl rows n bo arr tx log builder h Group Hp Low Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem)). }
exact(Y3V copied mid bs pl rows n bo arr tx log builder Group G h h Hp TopPtr
(N.le_refl _)Domain Byte(fun _ a _ _ _=>f_equal(fun m=>m a)Mem)Links).
- intros s t fee Ms Es Tables Charge(Before & Live & Snap & Hold).
pose proof(YnF s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
destruct(Ye1N s t child fee bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Ms Fr Es G Before Charge)as(Gt & C).
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_ & Globals & Words).
pose proof G as(hp & os & fs & Ptr & A & Limit & _).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Charge)as(Domain & _ & Byte & _).
split;[exact C|split].
2:{ split.
2:{ intros b len x L Size Fit0 Cell.
refine(eq_trans _(Hold b len x L Size Fit0 Cell)).
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
pose proof Tables as(hh & _ & _ & _ & _ & _ & Upper & _ & _ & _ & _ & HH & _);change(w2n hh<=scratchStart)in Upper;unfold YA in Cell;
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Ycb copied s t bs tx Snap
(YaFc s t bs pl rows n bo arr tx log builder hp G Ptr Low Domain Byte _)).
intros a _ End;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Y3V s t bs pl rows n bo arr tx log builder G Gt hp hp Ptr Stop
(N.le_refl _)Domain Byte _ Live).
intros p a P _ End;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as <-.
change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros s t Ms Name Es Ss Field Tables Write(Before & Live & Snap & Hold).
split;[exact(proj2(Yfh3 s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write))|].
destruct(Yi6R s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write Live)as(Lt & Step).
split;[exact Lt|split;[exact(Ycb copied s t bs tx Snap Step)|]].
intros b len x L Size End Cell.
exact(eq_trans(YlJM s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write
b len x L Size ltac:(lia)Cell)(Hold b len x L Size End Cell)).
- intros s Before;exact Before.
Qed.
End Q4F.

Module Qcwv.
Import Qaq.
Import QaPv QdM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QbX QrB QaA QgD QaJZ QbM Qas QY Qkj QU QU9 QaoK QbC Qayj QZ Qap QNI QaI QQ Qab Qbq Qjn QJ Qac Q4F QcP QKy Qaa QaO6 Qad Qbl QcC Qsw.
Open Scope N_scope.
Local Opaque evaluate.

Theorem Ydzm {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->YG child ->Yc8 s child msg ->
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yaj s msg 152 first ->
YaR s bs tx msg fence first owns ->Yau s ->
evaluate(YvJ,s)=(Ydq false rv,t) ->
exists gate ended,
reached YvJ s Ye3 gate /\Yl t=Yl ended /\
evaluate(Ye3,gate)=(Ydq false rv,ended) /\
((YaAF gate ended gate false rv /\YaR gate bs tx msg fence first owns /\
YfN gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yau gate /\account_snapshot s gate bs tx /\YIH s gate tx)
\/ exists end_arm key stop warmed fin,
reached Ye3 gate Yjb warmed /\
evaluate(Yjb,warmed)=(None,fin) /\Yl end_arm=Yl fin /\
Ya warmed(strlit "daddr")key /\aligned 3 key /\w2n bs<=w2n key /\w2n key+24<=w2n stop /\
YaR warmed bs tx msg fence first(Yag owns key stop) /\
YfN warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yau warmed /\account_snapshot s warmed bs tx /\YIH s warmed tx /\YaAF gate ended end_arm false rv).
Proof.
intros Cover M Msg Fr Handle G C First Warm Links Run.
destruct(YJx _ _ _ _ msg rv(proj1 M) (reached_root _ s)Msg Run)
as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(Yb8 s gate Frame Links)as Live.
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:YaV gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(YaV(Yl gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(Yzl s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yaj gate msg 152 first).
{ change(Yaj(Yl gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Yc8 gate child msg).
{ change(Yc8(Yl gate)child msg);now rewrite Frame. }
assert(WarmGate:YaR gate bs tx msg fence first owns)
by(change(YaR(Yl gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
exists gate,ended;split;[exact Here|split;[exact Exit|split;[exact Eval|]]].
destruct(YG6 gate ended false rv bs tx msg fence first owns Mg WarmGate Eval)
as[(_ & Skip)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ left;refine(conj Skip(conj WarmGate(conj Catalog(conj Live(conj(YdM s s gate bs tx Frame(Yja s bs tx))_))))).
intros b len x _ _ _ _;change(memory(Yl gate)x=memory s x);now rewrite Frame. }
right.
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:Yo copied stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yo in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(YbN _ _ _ _ At)as Domain.
pose proof(QNI.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(Y9E gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog
Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc & Cc).
assert(FirstCopied:Yaj copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yj;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YKy gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(Low:w2n bs<=w2n hp).
{ pose proof Gate as(h0 & os & fs & H & _ & _ & A & B & _);unfold Yo in H;rewrite Ptr in H;injection H as <-;lia. }
assert(Linked:Yau copied).
{ refine(Y3V gate copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Gate Gc hp stop Ptr Top ltac:(lia)Domain Byte _ Live).
intros x a X _ L;unfold Yo in X;rewrite Ptr in X;injection X as <-;exact(Keep a(or_introl L)). }
destruct WarmHandle as(tab & Ev & WarmCell & MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as <-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yaj copied child 168 first).
{ split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
destruct(Yi6S copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yag owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)
(YrT hp stop owns Al Room)Linked Tail)
as(warmed & fin & Site & Finish & Last & Addr & Tables & Before & Good & Snap & Hold).
assert(Pre:account_snapshot s copied bs tx).
{ refine(Ycb s gate copied bs tx
(YdM s s gate bs tx Frame(Yja s bs tx))_).
refine(YaFc gate copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp Gate Ptr _
Domain Byte(fun a _ E=>Keep a(or_introl E))).
destruct Gate as(h0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))). }
assert(Held:YIH s warmed tx).
{ intros b len x L Size Fit0 Cell.
pose proof Gate as(h0 & os & fs & H & _ & _ & A & B & _);unfold Yo in H;rewrite Ptr in H;injection H as <-.
assert(XEnd:w2n x+8<=w2n hp)by(unfold YA in Cell;lia). refine(eq_trans(Hold b len x L Size Fit0 Cell)(eq_trans(Keep x(or_introl XEnd))_)).
change(memory(Yl gate)x=memory s x);now rewrite Frame. }
exists end_arm,hp,stop,warmed,fin.
exact(conj(Yn _ _ _ _ _ _ At Site)(conj Finish(conj(eq_trans End Last)
(conj Addr(conj Al(conj Low(conj Room(conj Tables(conj Before(conj Good(conj(Ycb s copied warmed bs tx Pre Snap)(conj Held Back)))))))))))).
Qed.
End Qcwv.

Module QaC9.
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
Import QRF QY Qa4 Qac4 QaBw Qar QnD Qim QajG Qi4 QZ Qaq QcD QN QT.
Open Scope N_scope.

 
Theorem YbMr {F}(s t:state 64 F)hp stop bs tx old others rows peers outer:
Ys0 s hp bs tx old others ->
Yj s bs 32=panSem.Word(Yv outer) ->
Yj t bs 32=Yj s bs 32 ->
List.In outer old ->Yay s hp outer ->
(forall r,List.In r rows ->Yv r=Yv outer ->r=outer) ->
w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
Yb0(YV outer)s t ->
(forall r,List.In r others ->Yas r=32 ->Yay s hp r ->
w2n(Yv r)<w2n tx ->List.In r peers /\Yb0(YV r)s t) ->
Ys0 t stop bs tx rows peers.
Proof.
intros Prior Slot Field I Ready Unique Grow Dom Byte Keep Carry bw Name.
rewrite Field,Slot in Name;injection Name as <-.
destruct(Prior _ Slot)as(Entries & Links).
split.
- refine(YaIZ t _ _ _ _ _
(Y59 s t hp outer _ _ Ready Entries Dom Keep)).
intros v((q & J & Addr & Width & Good) & Low).
destruct(Carry q J Width Good ltac:(now rewrite Addr))as(Hit & Same).
split;[|exact Low].
exists q;refine(conj Hit(conj Addr(conj Width _))).
destruct Good as(Base & Key & Stride & Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(Yfr s t hp stop _ _ _(table_lanes q)_ Contents Grow Key eq_refl Dom Byte Same).
- intros r J Eq;rewrite(Unique r J Eq).
destruct(Links outer I eq_refl)as[Zero|(pos & next & live & tag & slots & root & P & Linked)].
+ left;unfold Yd5,Yj in *.
destruct Ready as(Base & Key & Stride & Contents).
destruct(YgU s hp _ _ _ _ Contents Base Stride(Yv outer)88
(or_introl(conj eq_refl eq_refl)))as(_ & _ & End).
rewrite <-Zero;apply(Keep(Yv outer)88);[left;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ right;exists pos,next,live,tag,slots,root;split;[exact P|].
destruct Ready as(_ & Key & _ & _ & Al & _).
exact(YeFK s t outer pos next live tag slots root Al Key Dom Byte Keep Linked).
Qed.
End QaC9.

Module Qbe1.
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
Import extra.
Import HostMemory.
Import Qig QcH QbwY QaIu Qah Qa1 Qbj Qc6 QbE Qa5 QQ Qab Qo7 QN Qaq Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YcuF(head:S)lower(packet:word 64):Prop:=
forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->lower<clock y ->
forall hp ws item next,Yo x hp ->YaA x ws item ->YaA y ws next ->
Y5l x y ws(Yv item) ->
w2n packet+96<=w2n hp /\Yo6 hp item next.
End Qbe1.

Module Qr6.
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
Import extra.
Import HostMemory.
Import Qig QcH QbwY QaIu Qah Qa1 Qbj Qc6 QbE Qa5 QQ Qab Qo7 QN Qaq Qar Qad.
Import Qbe1 QeW Qf3 QcX QbW Qe0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


 
Definition YmG(bs arr tx packet:word 64)item :=
forall b len,YV item b len ->
w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b /\w2n b+len<=w2n tx) \/ w2n packet+96<=w2n b.

Lemma Ybyq(s:S)h hp ws w item next:
YbR s h ws item ->YbR s hp w next ->next=item.
Proof.
intros(Key & (_ & At) & _ & _ & B' & W' & S' & T') (K & (_ & Slot) & _ & _ & B & W & St & T).
rewrite K in Key;injection Key as <-.
rewrite Slot in At;injection At as Same.
pose proof(Yqh s h item
(conj B'(conj W'(conj S'(YJM _ _ _ _ _ _ T')))))as X.
pose proof(Yqh s hp next
(conj B(conj W(conj St(YJM _ _ _ _ _ _ T)))))as Y.
rewrite Same in Y;rewrite X in Y;exact(eq_sym Y).
Qed.

Lemma YcS6(bs arr tx packet hp:word 64)item next:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
w2n packet+96<=w2n hp ->Yo6 hp item next ->
YmG bs arr tx packet item ->YmG bs arr tx packet next.
Proof.
intros L A B C D Step Old c k Seg.
assert(Block:YS bs(w2n arr+128-w2n bs)c k).
{ apply Step;try lia;[|exact Seg].
intros b len Part;specialize(Old b len Part);unfold YS;lia. }
assert(Tx:YS tx(w2n packet+96-w2n tx)c k).
{ apply Step;try lia;[|exact Seg].
intros b len Part;specialize(Old b len Part);unfold YS;lia. }
unfold YS in *;lia.
Qed.

Theorem Yi4q(start sys head:S)lower bs arr tx packet:
mapped head ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
YdZ start sys bs arr ->
(exists w q,YaA sys w q /\YbR head tx w q) ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<clock x ->
exists ws item,YaA x ws item) ->
YcuF head lower packet ->
forall x,QbE.driver_prefix head x ->Yal Yap x=true ->lower<clock x ->
forall ws item,YaA x ws item ->YmG bs arr tx packet item.
Proof.
intros M L A B C(h & world & old & _ & _ & Witness & _ & Layout)
(w0 & q & (top & _ & _ & _ & Base & First) & Second)Ready Grow x Pr.
induction Pr as[|a b P IH On Step];intros Again Lt.
- intros w next(hp & _ & _ & _ & _ & New).
rewrite(Ybyq head tx hp w0 w q next Second New).
pose proof(Ybyq sys h top world w0 old q Witness First)as E;subst q.
intros c k Seg;destruct(Layout c k Seg)as[Low|[High _]];[now left|right;left].
exact(conj High(proj2(proj2(Ykw head tx w0 old Base Second c k(or_intror Seg))))).
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(ws & item & Cache).
intros w next New.
pose proof Cache as(hp & Ptr & _ & _ & _ & K & _).
pose proof New as(_ & _ & _ & _ & _ & Kw & _).
pose proof(path_mapped _ _ _ _ M(Ycf head a P))as Ma.
pose proof(Yao _ _(proj1 ws_pointer_after_init) (YU,dec_clock a) (proj1 Ma)eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as <-.
destruct(classic(Y5l a b ws(Yv item)))as[Change|Same].
+ destruct(Grow a b P On Step Again Lt hp ws item next Ptr Cache New Change)as(Fit & Carry).
exact(YcS6 bs arr tx packet hp item next L A B C Fit Carry(IH ws item Cache)).
+ pose proof(YaGD a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache).
Qed.
End Qr6.

Module QAS.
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
Import QcH Qos Qbb Qcq QY QT Qah QU Qn7 Qax Qan QZ Qdw Q5X QOo Qa0 QdL QQ Qa9 Qai Qaf QJ QaW Qac QeW QmF Qaa Qbf QaR Qaq QAh Qar QG Qmd QaPj Qabe QbJ Qad Qa4 Qbm Qcb QcX.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.

Lemma YeIy:keeps_key(strlit "ws")Ynx Yon=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst.

Lemma Yj1E {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns:word 64->N->Prop)property:
YZ s bs tx msg fence first owns ->
YxM s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
w2n msg+176<=w2n packet ->owns packet bytes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h,Yo s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
YtS s bs property ->YtS t bs property.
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
intros top other Bt Rt.
pose proof(Yt9 t top hp bs _ other old Bt BlT Rt ReadyT)as ->.
exact(R0 hp old B(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
Qed.

Theorem YeIn(start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):
w2n YF<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start Yon s ->
Ya s(strlit "out")packet ->
evaluate(Yon,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YZ s bs tx msg fence first owns ->
YxM s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->
YdZ start s bs arr ->
(forall hp world item,Yo s hp ->YbR s hp world item ->
forall b len,YV item b len ->~YA b len(packet+n2w 40)%w) ->
YdZ start t bs arr.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own(h & world & item & Ptr & Work & Cache & Place & Gap)Apart.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:YsP hp).
{ unfold YsP;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YaLr start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
pose proof Work as(Low & _).
pose proof(Ykw s hp world item(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_ & (_ & Slot) & _ & Room & Ready).
destruct Place as(lo & hi & Min & Forest).
pose proof Forest as(tab & _ & _ & _ & _ & Eq & End & _).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Small;apply Write;[lia|intros ->;rewrite Yq in Small by(pose proof(w2n_lt hp);lia);lia]. }
exists top,world,item;refine(conj Top(conj Work(conj _(conj _ _)))).
- refine(Yh4 s t hp top world item Cache(proj1 Span)_ Dom Byte _).
+ exact(Yao _ _(proj1 decoder_keeps_ws)(Yon,s)
(YN _ _(proj1 M)_ _ Site)YeIy _ t Done).
+ intros b len a Reg Cell;specialize(Fit b len Reg).
destruct Reg as[(-> & ->)|Seg];[apply Early;unfold YA in Cell;lia|].
apply Write;[unfold YA in Cell;lia|intros E;subst a;exact(Apart hp world item H Cache b len Seg Cell)].
- exists lo,hi;split;[exact Min|].
apply(Yrp s t world bs lo hi(Yv item)Forest Eq Room).
intros a L R;apply Early;lia.
- intros b len Seg;destruct(Gap b len Seg)as[EarlySeg|[Late Sep]];[now left|right;split;[exact Late|]].
refine(Yj1E s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ Tables Catalog Msg Own Dom Byte _ Sep).
intros h Ptr a Small Away.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
apply Write;[exact Small|intros ->;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia].
Qed.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Definition Ycpe(start sys:state 64 HostMemory.HostMemory)bs arr :=
exists before mark packet,reached body sys YeX before /\
Ya before(strlit "out")packet /\evaluate(Ybk,before)=(None,mark) /\
YdZ start mark bs arr /\
forall hp world item,Yo mark hp ->YbR mark hp world item ->
forall b len,YV item b len ->~YA b len(packet+n2w 40)%w.

Theorem YdBN(start sys fin:state 64 HostMemory.HostMemory)rv lower bs pl rows n bo arr cell:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start body sys ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->YOh sys fin rv bs pl rows n bo arr cell ->
Ycpe start sys bs arr ->YdZ start fin bs arr.
Proof.
intros M Base U P Root Run Cut Sponge Merge(u & v & out & Ru & Out & Ev & Cache & Apart).
destruct Merge as(before & mark & last & packet & tx & log & buf & directory & floor & msg & fence & tab & stop &
At & Packet & Inc & Mark & RetFrame & Geo & J & Early & Room & Ext & Rows & Output & Keep & Gr & Safe).
assert(u=before)by exact(YGy sys u before(YN _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as <-.
unfold Ya in Out;rewrite Packet in Out;injection Out as <-.
assert(Visit:reached body sys Yon mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(Yhv _ _ _ _ Inc);exact Packet).
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
change(YdZ start(Yl fin)bs arr);rewrite RetFrame.
exact(YeIn start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P(Yn _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext
(or_intror(conj eq_refl eq_refl))Cache Apart).
Qed.
End QAS.

Module QD3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qh0 Qn8 Quz Qn7 QZ QtA Qcn Qac QbW QmF QN Qaq Qar Qi4 QqW Qad Qcb QcX.
Import QcH Qr6 Qo7 QckE QgK QeW QAS Qah QbO3 Qmd Qabe QbJ QU QT QJ QOo QaP2 QzP Qcg Qaf QY Qos Qa4 Qaa.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.


 
Definition Ydr(arr:word 64):word 64:=n2w(w2n arr-48).

Lemma Yaau(arr:word 64):
48<=w2n arr ->w2n(Ydr arr)+176=w2n arr+128.
Proof.
intros A;unfold Ydr;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt arr);lia);lia.
Qed.

Lemma YcTx(s:state 64 HostMemory.HostMemory)ws item bs arr tx packet:
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
YaA s ws item ->Yb7 s ws bs ->YmG bs arr tx packet item ->
YgI s ws bs(n2w 88) (Ydr arr) (Ydz(Ydr arr)item)item /\
(forall b len,Ydz(Ydr arr)item b len ->YS b len packet 96).
Proof.
intros L A B C(h & Ptr & _ & _ & Base & W & Slot & Size & Older & Ready)Place Bands.
pose proof(Yaau arr ltac:(lia))as Cut.
unfold sourceBase in Base.
split.
- refine(conj _(conj Place(conj Slot(conj Size(conj Older(conj(ex_intro _ h Ready)(conj _ _))))))).
+ change(w2n(n2w 88:word 64))with 88;lia.
+ intros c k Seg.
pose proof(YHH s h item c k(YaO s h item Ready)Seg)as Span.
specialize(Bands c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
+ exact(fun _ _ J=>J).
- intros c k(Seg & High);specialize(Bands c k Seg);unfold YS;lia.
Qed.

Lemma YcS8 {F}(s t:state 64 F)ws bs pl msg X item:
YaA s ws item ->memaddrs t=memaddrs s ->be t=be s ->
Yb0 X s t ->(forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
YgI s ws bs pl msg X item ->YgI t ws bs pl msg X item.
Proof.
intros(hp & _ & _ & _ & _ & _ & _ & _ & _ & Ready)Dom Byte Keep Early(PW & Placed & (D & Slot) & Size & Older & (h & L & W & Wide & Live) & Loc & High).
pose proof Placed as(lo & hi & Min & Forest).
pose proof Forest as(tab & bound & kinds & live & child & At & End & _).
unfold Yj in Slot;rewrite Slot in At;injection At as <-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(Yrp s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold Yj;rewrite Early;[exact Slot|rewrite Yq by(pose proof(w2n_lt bs);lia);lia|rewrite Yq by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _(conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(Yfr s t h h _ _ _(table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C.
pose proof(YHH s hp item b len(YaO s hp item Ready)J)as Span.
destruct(Loc b len J)as[(P & E)|A].
+ unfold YA in C;apply Early;lia.
+ exact(Keep b len a(High b len(conj J A))C).
Qed.

Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

 
Theorem Yi5p(start sys before mark:state 64 HostMemory.HostMemory)
bs pl rows n bo arr tx log builder msg fence first packet:
code sys=Yi ->YdZ start sys bs arr ->
reached body sys YeX before ->
Ya before(strlit "out")packet ->evaluate(Ybk,before)=(None,mark) ->
88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->
w2n packet+96<=dimword 64 ->
Ykh before bs pl rows n bo arr tx log builder msg fence first ->
(forall w q,YaA before w q ->YmG bs arr tx packet q) ->
(forall ws item,YaA before ws item ->Yb7 before ws bs ->
YmG bs arr tx packet item ->Yba start ws ->
forall build mid,reached Ybk before YbG build ->
Yl build=Yl before ->evaluate(YbG,build)=(None,mid) ->
exists next,YgI mid ws bs(n2w 88) (Ydr arr)
(fun p k=>YS p k packet 96)next /\
forall en z ret,reached Ybk before(Yh guestFn_merge_tx_into_block)en ->
Yl en=Yl mid ->
evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->
Yl mark=Yl z ->clock mark=clock z ->
exists w hp old others region,
region(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,Ydz(Ydr arr)next c k ->region c k) /\
Yb0 region en z /\Yl w=Yl z /\Yhn w hp region bs tx arr old others) ->
Ycpe start sys bs arr.
Proof.
intros M(_ & world & q & _ & Work & (Name & _) & _)At Out Inc L A B C End
(ws & item & _ & Place & Cache & _)Layout Merge.
pose proof Cache as(_ & _ & _ & _ & _ & Key & _).
rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)body sys _ _ M system_keeps_cache_pointer At)),Name in Key.
injection Key as <-.
assert(Visit:reached body sys Yon mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(W:FLOOKUP(globals mark)(strlit "ws")=Some(ValWord world)).
{ rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)body sys _ _ M system_keeps_cache_pointer Visit));exact Name. }
specialize(Layout world item Cache).
destruct(Y14 before mark(YN _ _ M _ _ At)Inc)
as(build & mid & en & z & ret & Br & Run & Fb & Er & Fe & Done & Fz & Time).
destruct(Merge world item Cache Place Layout Work build mid Br Fb Run)as(next & Data & Finish).
destruct(evaluate_invariants _ _ _ _ Run)as(Db & _ & Bb & _).
assert(Dom:memaddrs mid=memaddrs before)by exact(eq_trans Db(f_equal(@memaddrs 64 HostMemory.HostMemory)Fb)).
assert(Byte:be mid=be before)by exact(eq_trans Bb(f_equal(@be 64 HostMemory.HostMemory)Fb)).
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & Gap).
pose proof(Yv1 mid world bs(n2w 88) (Ydr arr)_(Ydz(Ydr arr)next)
next Data(fun p k J _=>J))as Next.
destruct(Finish en z ret Er Fe Done Fz Time)as(w & hp & old & others & region & Early & Late & Keep & Fw & Top).
assert(Frame:Yb0 region mid mark).
{ intros c k a J K;exact(eq_trans(f_equal(fun x=>memory x a)Fz)(eq_trans(Keep c k a J K)(f_equal(fun x=>memory x a)Fe))). }
destruct(evaluate_invariants _ _ _ _ Inc)as(D & _ & E & _).
assert(Min:88<=w2n(n2w 88:word 64))by(change(w2n(n2w 88:word 64))with 88;lia).
exists before,mark,packet;refine(conj At(conj Out(conj Inc _))).
exact(YeI6 start mid mark w bs(n2w 88) (Ydr arr)tx arr hp old others region world next packet
Min ltac:(rewrite Yaau by lia;lia)ltac:(lia)End Work W
Next
Gap Early Late(eq_trans D(eq_sym Dom))(eq_trans E(eq_sym Byte))Frame(eq_trans Fw(eq_sym Fz))Top).
Qed.
End QD3.

Module Qa0n.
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
Import QRF QaC9 QY Qar QajG QtA QaG QrX QaTi Qr3 Qcb QbW Qi4 QD3 Quz QahL QQ QG QJ QtB Qeu Qac Qa4 QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YdzC {F}(s:state 64 F)hp(owns:word 64->N->Prop)bs tx arr old others prior:
Yhn s hp(fun b n=>owns b n \/Ydu prior b n)bs tx arr old others ->
owns bs 80 ->owns tx 72 ->
(forall r,List.In r prior ->Yay s hp r /\Yat owns r /\Yat(YBh bs arr)r) ->
(forall r q,List.In r prior ->List.In q prior ->Yv r<>Yv q ->Yat(YV r)q) ->
exists peers,Yhn s hp owns bs tx arr old peers /\
(forall r,List.In r others ->List.In r peers) /\
(forall r,List.In r prior ->Yas r=32 ->List.In r peers).
Proof.
intros(H & A & Max & Bs & Ts & Old & Fresh & Ready & Group & ND & Gap & Bounds & K & L & T & _)OB OT Good Pair.
destruct(YgoM s hp owns(old++others)prior Group ND
(fun r I _=>conj(YaO s hp r(proj1(Good r I)))(proj1(proj2(Good r I))))Pair)
as(xs & All & Unique & Sub & Cover).
exists(others++xs);split.
- unfold Yhn;rewrite !app_assoc.
refine(conj H(conj A(conj Max(conj Bs(conj Ts(conj Old(conj _(conj Ready(conj All(conj Unique _)))))))))).
+ intros spec I;destruct(Fresh spec I)as(q & J & Row).
exists q;split;[apply in_or_app;now left|exact Row].
+ split.
* intros r I;apply in_app_or in I as[J|J];[exact(Gap r J)|exact(proj2(proj2(Good r(proj1(Sub r J))))) ].
* exact(conj(fun b n O=>Bounds b n(or_introl O))(conj K(conj L(conj T(conj OB OT))))).
- split;[intros r I;apply in_or_app;now left|].
intros r I Width.
destruct(Cover(Yv r)(ex_intro _ r(conj I(conj eq_refl Width))))as(q & J & Eq & _).
assert(Same:q=r).
{ exact(Ya6 s hp hp q r
(YaO s hp q(proj1(Good q(proj1(Sub q J)))))
(YaO s hp r(proj1(Good r I)))Eq). }
subst q;apply in_or_app;now right.
Qed.

Import QaO Qbxh QajG Qi4 QahL QD3.
Theorem Yi5F {F}(initial s z:state 64 F)ret hp bs tx arr old others hp0 outer sources next:
let region:=merge_protected bs tx(Ydz(Ydr arr)next)in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
Yhn s hp region bs tx arr old others ->
Yia s tx hp0 outer sources ->
(forall v,YfM sources v ->YZy others v) ->
Ys0 s hp bs tx old others ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
YbT s tx ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h rows peers R,
R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,Ydz(Ydr arr)next c k ->R c k) /\
Yb0 R s z /\Yl w=Yl z /\Yhn w h R bs tx arr rows peers.
Proof.
intros region M At Top Directory Members Prior Floor Fields Run.
pose proof(Fields(Build_record_table 32 20 24 8) (Yv outer)
ltac:(cbn;tauto) (proj2(proj1(proj2 Directory))))as Bound.
destruct(Yf7W initial s z ret hp region bs tx arr old others hp0 outer sources
M At Top Directory Members Prior Floor ltac:(lia)Run)as(Keep & w & h & rows & peers & Frame & Final).
exists w,h,rows,peers,region.
split;[right;left;split;reflexivity|split;[intros c k J;right;now right|]].
exact(conj Keep(conj Frame Final)).
Qed.

Theorem Yi5H {F}(initial s z:state 64 F)ret hp bs tx arr old others hp0 outer sources next(prev:state 64 F)h0 previous prior br:
let region:=merge_protected bs tx(Ydz(Ydr arr)next)in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
Yhn s hp(fun b n=>region b n \/Ydu prior b n)bs tx arr old others ->
Yia s tx hp0 outer sources ->
(forall v,YfM sources v ->YZy others v) ->
Ys0 prev h0 bs tx previous prior ->
Yj prev bs 32=panSem.Word(Yv br) ->Yj s bs 32=Yj prev bs 32 ->
List.In br previous ->Yay prev h0 br ->
(forall r,List.In r old ->Yv r=Yv br ->r=br) ->
w2n h0<=w2n hp ->memaddrs s=memaddrs prev ->be s=be prev ->
Yb0(YV br)prev s ->
(forall r,List.In r prior ->Yay prev h0 r /\Yb0(YV r)prev s /\
Yat region r /\Yat(YBh bs arr)r) ->
(forall r q,List.In r prior ->List.In q prior ->Yv r<>Yv q ->Yat(YV r)q) ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
YbT s tx ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h rows peers R,
R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,Ydz(Ydr arr)next c k ->R c k) /\
Yb0 R s z /\Yl w=Yl z /\Yhn w h R bs tx arr rows peers.
Proof.
intros region M At Top Directory Members Prior Slot Field I Ready Unique Grow Dom Byte Keep Carry Pair Floor Fields Run.
assert(Good:forall r,List.In r prior ->Yay s hp r /\Yat region r /\Yat(YBh bs arr)r).
{ intros r J;destruct(Carry r J)as((Base & Key & Stride & Contents) & Same & Rest).
split;[|exact Rest].
refine(conj Base(conj Key(conj Stride _))).
exact(Yfr prev s h0 hp _ _ _(table_lanes r)_ Contents Grow Key eq_refl Dom Byte Same). }
destruct(YdzC s hp region bs tx arr old others prior Top
(or_introl(or_introl(conj eq_refl eq_refl)))(or_introl(or_intror(conj eq_refl eq_refl)))Good Pair)
as(peers & Final & New & Old).
refine(Yi5F initial s z ret hp bs tx arr old peers hp0 outer sources next
M At Final Directory _ _ Floor Fields Run).
- intros v V;destruct(Members v V)as(q & J & E);exists q;exact(conj(New q J)E).
- refine(YbMr prev s h0 hp bs tx previous prior old peers br Prior Slot Field I Ready Unique Grow Dom Byte Keep _).
intros r J Width _ _;exact(conj(Old r J Width)(proj1(proj2(Carry r J)))).
Qed.
End Qa0n.

Module QSk.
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
Import QRF QY Qar QajG QaI Qbd QlE Qmx QtA QaO QMQ Qayq QaG.
Open Scope N_scope.

 
Definition Yy3 {F}(s:state 64 F)bs v:=
exists tab nodes next(i:word 64),Yj s bs 32=panSem.Word tab /\
Yaj s tab 40 nodes /\Yaj s tab 64 next /\
0<w2n i<w2n next /\Yfa s nodes i 24(n2w 20*n2w 8)%w /\Yfa s nodes i 8 v.

Lemma Yh1K(P:table_instance->Prop) (xs:list table_instance):
exists ys,forall q,List.In q ys <->List.In q xs /\P q.
Proof.
induction xs as[|r xs(ys & Y)].
- exists nil;intros q;cbn;tauto.
- destruct(classic(P r))as[Yes|No].
+ exists(r::ys);intros q;cbn;rewrite Y;split.
* intros[<-|[I Q]];auto.
* intros([E|I] & Q);auto.
+ exists ys;intros q;rewrite Y;cbn;split;[tauto|].
intros([<-|I] & Q);[contradiction|auto].
Qed.

Theorem YdNt {F}(s:state 64 F)hp owns bs tx arr old others later:
Yhn s hp owns bs tx arr old others ->
Ys0 s hp bs later old others ->
exists prior,Ys0 s hp bs later old prior /\
(forall q,List.In q prior ->List.In q others /\Yas q=32 /\
Yay s hp q /\Yy3 s bs(Yv q)) /\
(forall q,List.In q prior ->Yat owns q /\Yat(YBh bs arr)q) /\
(forall r q,List.In r prior ->List.In q prior ->Yv r<>Yv q ->Yat(YV r)q).
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & Group & _ & Gap & _)Prior.
destruct(Yh1K(fun q=>Yas q=32 /\Yay s hp q /\
Yy3 s bs(Yv q))others)as(prior & Pick).
exists prior;split.
- intros bw Slot;destruct(Prior bw Slot)as((nodes & next & Ns & Nx & Targets) & Links).
split;[|exact Links].
exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i v Index Tag Value.
destruct(Targets i v Index Tag Value)as((q & I & Addr & Width & Ready) & Low).
split;[|exact Low];exists q;split;[|auto].
apply Pick;refine(conj I(conj Width(conj Ready _))).
rewrite Addr;exists bw,nodes,next,i;auto 8.
- split;[intros q;apply Pick|split].
+ intros q I;apply Pick in I.
pose proof(in_or_app old others q(or_intror(proj1 I)))as J.
exact(conj(proj2(proj1 Group q J))(Gap q J)).
+ intros r q I J E;apply Pick in I;apply Pick in J.
exact(proj2 Group q r(in_or_app _ _ _(or_intror(proj1 J)))
(in_or_app _ _ _(or_intror(proj1 I)))(fun Eq=>E(eq_sym Eq))).
Qed.
End QSk.

Module Qa1m.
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
Import QRF QaC9 Qa0n QSk QMQ QaO Qaq QY Qar QajG QtA QaG QrX QaTi Qr3 Qcb QbW Qi4 QD3 Quz QahL QQ QG QJ QtB Qeu Qac Qa4 QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


 
Theorem Yi5G {F}(initial s z:state 64 F)ret bs tx arr hp0 outer sources next
(prev:state 64 F)h0 previous prior oldTx oldOwn:
let region:=merge_protected bs tx(Ydz(Ydr arr)next)in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
Yhn prev h0 oldOwn bs oldTx arr previous prior ->
oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->
Ys0 prev h0 bs tx previous prior ->
Yj s bs 32=Yj prev bs 32 ->
memaddrs s=memaddrs prev ->be s=be prev ->
(forall br,List.In br previous ->Yj prev bs 32=panSem.Word(Yv br) ->
Yb0(YV br)prev s) ->
(forall q,List.In q prior ->Yas q=32 ->Yay prev h0 q ->
Yy3 prev bs(Yv q) ->
Yb0(YV q)prev s /\Yat(Ydz(Ydr arr)next)q) ->
(forall targets,(forall q,List.In q targets ->List.In q prior /\Yas q=32 /\
Yay prev h0 q /\Yy3 prev bs(Yv q)) ->
exists hp old others,Yhn s hp(fun b n=>region b n \/Ydu targets b n)bs tx arr old others /\
(forall v,YfM sources v ->YZy others v)) ->
Yia s tx hp0 outer sources ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
YbT s tx ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h rows peers R,
R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,Ydz(Ydr arr)next c k ->R c k) /\
Yb0 R s z /\Yl w=Yl z /\Yhn w h R bs tx arr rows peers.
Proof.
intros region M At Prev Prefix Limit Registry Field Dom Byte Outer Targets Group Directory Floor Fields Run.
destruct(YdNt prev h0 oldOwn bs oldTx arr previous prior tx Prev Registry)
as(xs & Pr & Sub & Avoid & Pair).
destruct(Group xs Sub)as(hp & old & others & Top & Members).
pose proof Prev as(_ & _ & _ & _ & _ & Rows & _ & R & _ & _ & _ & _ & _ & _ & _ & OB & _).
destruct(Yz6 _ _ _ Rows(Build_record_table 32 20 24 32)
ltac:(cbn;tauto))as(br & I & (_ & Slot) & _).
change(Yj prev bs 32=panSem.Word(Yv br))in Slot.
pose proof(Outer br I Slot)as Keep.
pose proof Top as(_ & _ & _ & _ & _ & _ & _ & Fresh & _ & _ & _ & Bounds & _ & _ & _ & _ & OT).
destruct(Bounds tx 72 OT)as(_ & _ & End).
assert(Grow:w2n h0<=w2n hp)by lia.
refine(Yi5H initial s z ret hp bs tx arr old others hp0 outer sources next prev h0 previous xs br
M At Top Directory Members Pr Slot Field I(R br I)_ Grow Dom Byte Keep _ Pair Floor Fields Run).
- intros r J Eq.
refine(Ya6 s hp hp r br(YaO s hp r(Fresh r J))
(YaO s hp br _)Eq).
destruct(R br I)as(Base & Key & Stride & Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(Yfr prev s h0 hp _ _ _(table_lanes br)_ Contents Grow Key eq_refl Dom Byte Keep).
- intros q J;destruct(Sub q J)as(InQ & Width & Ready & Target).
destruct(Targets q InQ Width Ready Target)as(Same & High).
destruct(Avoid q J)as(Low & Gap).
refine(conj Ready(conj Same(conj _ Gap))).
intros b n c k[[(-> & ->)|(-> & ->)]|[(-> & ->)|Hi]]Seg.
+ exact(Low bs 80 c k OB Seg).
+ destruct Ready as(Base & Key & Stride & Contents).
destruct(YgU prev h0 _ _ _ _ Contents Base Stride c k Seg)as(_ & _ & Bound).
right;lia.
+ exact(Low _ _ c k Prefix Seg).
+ exact(High _ _ c k Hi Seg).
Qed.
End Qa1m.

Module QZU.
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
Import QaA QfR Qbb Qas Qyv QY QT QNj QbC QEb Qr3 Qagz QahL QMQ QtA Qa9 QbW Qx6 Qzi Qes Qix QaG QaR QN QPz Qar Qaz QsV QwS QrX QajG QqW Qad Qeu Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbTK.
Import QRF QaC9 Qa0n QSk QMQ QaO Qaq QY Qar QajG QtA QaG QrX QaTi Qr3 Qcb QbW Qi4 QD3 Quz QahL QQ QG QJ QtB Qeu Qac Qa4 QN QT.
Import Qa1m Qayq.

 
Definition Yan9(h:word 64)previous(oldOwn:word 64->N->Prop)b k:=
w2n h<=w2n b \/oldOwn b k \/exists r,List.In r previous /\YV r b k.

Lemma YcZt {F}(prev:state 64 F)h oldOwn bs oldTx arr previous prior q:
Yhn prev h oldOwn bs oldTx arr previous prior ->
List.In q prior ->Yay prev h q ->
Yat(Yan9 h previous oldOwn)q.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & Group & ND & _)J Ready b n c k[Late|[Own|(r & I & Seg)]]S.
- destruct Ready as(Base & Key & Stride & Contents).
destruct(YgU prev h _ _ _ _ Contents Base Stride c k S)as(_ & _ & End).
right;lia.
- exact(proj2(proj1 Group q(in_or_app _ _ _(or_intror J)))b n c k Own S).
- exact(proj2 Group q r(in_or_app _ _ _(or_intror J))(in_or_app _ _ _(or_introl I))
(fun Eq=>YadE previous prior r q ND I J(eq_sym Eq))b n c k Seg S).
Qed.

Theorem Yi6b {F}(initial start s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X next
(prev:state 64 F)h0 previous prior oldTx oldOwn:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->
Yhn prev h0 oldOwn bs oldTx arr previous prior ->
oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->
Ys0 prev h0 bs tx previous prior ->
Yj s bs 32=Yj prev bs 32 ->
memaddrs s=memaddrs prev ->be s=be prev ->
(forall br,List.In br previous ->Yj prev bs 32=panSem.Word(Yv br) ->
Yb0(YV br)prev s) ->
(forall q,List.In q prior ->Yas q=32 ->Yay prev h0 q ->
Yy3 prev bs(Yv q) ->
Yb0(YV q)prev s) ->
(forall q,List.In q prior ->Yay prev h0 q ->
Yat(Ydz(Ydr arr)next)q) ->
(forall h old,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
(forall r,List.In r old ->Yay s h r) ->forall r,List.In r old ->
forall b k,YV r b k ->Yan9 h0 previous oldOwn b k) ->
Yia s tx hp0 outer sources ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yld X s dir packet) ->
Ydc s bs tx buf arr msg owns X ->
Yqs start s bs tx sources ->
Ylr s bs bo buf(Ydu sources) ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->
owns bs 80 ->owns tx 72 ->
88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->
YeL s bs arr ->YbT s tx ->
YhU s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yv r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yv r<>Yv q ->Yat(YV r)q) ->
YZ s bs tx msg fence first(Ydz(Ydr arr)next) ->
(forall r,List.In r sources ->Yas r=32 ->Yat(Ydz(Ydr arr)next)r) ->
evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->
exists w h finalRows peers R,
R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,Ydz(Ydr arr)next c k ->R c k) /\
Yb0 R s z /\Yl w=Yl z /\Yhn w h R bs tx arr finalRows peers.
Proof.
intros owns bytes M At Prev Prefix Limit Registry Field Dom Byte Outer Targets High Blocks Directory
Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep Run.
refine(Yi5G initial s z ret bs tx arr hp0 outer sources next prev h0 previous prior oldTx oldOwn
M At Prev Prefix Limit Registry Field Dom Byte Outer _ _ Directory Floor Fields Run).
- intros q I W Ready Target;split;[exact(Targets q I W Ready Target)|].
exact(High q I Ready).
- intros targets Pick.
refine(Ydzz start s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X
(Ydz(Ydr arr)next)(Ydu targets)
Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep _ _).
+ intros b k(q & J & W & Seg).
destruct(Pick q J)as(_ & _ & (Base & Key & Stride & Contents) & _).
destruct(YgU prev h0 _ _ _ _ Contents Base Stride b k Seg)as(A & B & C);lia.
+ intros h old O D r I b k c l(q & J & W & Seg)S.
destruct(Pick q J)as(InQ & _ & Ready & _).
destruct(YcZt prev h0 oldOwn bs oldTx arr previous prior q Prev InQ Ready c l b k
(Blocks h old O D r I c l S)Seg)as[A|B];[now right|now left].
Qed.
End QZU.

Module QLT.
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
Import Qbb QY QMQ Qa9 QBr Qx6 QTr QN QPz Qar Qare QaO Qcb.
Import Qi4 QdM Qy0 QbW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma Ye39 {F}(z sys:state 64 F)bs tx h rows:
List.Forall2(YaP z bs)(block_rows++[YaC])rows ->
(forall r,List.In r rows ->Yay z h r) ->
(forall i,i<=72 ->Yj sys bs i=Yj z bs i) ->
(forall r,List.In r rows ->Yb0(YV r)z sys) ->
account_snapshot z sys bs tx.
Proof.
intros Rows Ready Slot Keep;split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slot;[exact Name|pose proof(Yacj spec J);lia]|].
destruct(Yz6 _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))
as(q & I & (_ & Field) & _).
rewrite Name in Field;injection Field as Addr.
assert(r=q).
{ symmetry;refine(YE0 origin z hp h r q
(YaO origin hp r R)
(YaO z h q(Ready q I))(eq_sym Addr)_).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Keep q I b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(Yz6 _ _ _ Rows YaC ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Field) & _).
change(Yj z bs 72=panSem.Word(Yv q))in Field.
rewrite Slot,Field in Name by lia;injection Name as Addr.
assert(r=q).
{ refine(YE0 z sys h hp q r
(YaO z h q(Ready q I))
R(eq_sym Addr)_).
intros a C;exact(Keep q I _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exact(Prev h q(YaO z h q(Ready q I))Field b len Seg Early).
Qed.

Lemma Y4S {F}(z t:state 64 F)bs tx h rows:
List.Forall2(YaP z bs)(block_rows++[YaC])rows ->
(forall r,List.In r rows ->Yay z h r) ->
account_snapshot z t bs tx ->
forall hp old,List.Forall2(YaP t bs)(block_rows++[YaC])old ->
(forall r,List.In r old ->Yay t hp r) ->forall r,List.In r old ->
forall b k,YV r b k ->w2n b<w2n tx ->
exists r0,List.In r0 rows /\YV r0 b k.
Proof.
intros Rows Ready(Snap & Mark)hp old Final End r I b k Seg Early.
destruct(YajF _ _ _ _ Final I)as(spec & J & (_ & Slot) & _).
destruct(Yz6 _ _ _ Rows spec J)as(q & Q & (_ & Name) & _).
apply in_app_or in J as[J|[<-|[]]].
- destruct(Snap spec J z h q(Ready q Q)Name(fun _ _ _ _ _=>eq_refl))as(Same & Keep).
rewrite Slot in Same;injection Same as E.
assert(r=q).
{ refine(YE0 z t h hp q r(YaO z h q(Ready q Q))
(YaO t hp r(End r I))E _).
intros a C;exact(Keep _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exists q;auto.
- refine(Mark(fun c len=>exists r0,List.In r0 rows /\YV r0 c len)
_ hp r(YaO t hp r(End r I))Slot b k Seg Early).
intros ht u U Bind c len Piece _.
change(Yj z bs 72=panSem.Word(Yv q))in Name.
rewrite Name in Bind;injection Bind as Addr.
assert(q=u)by exact(Ya6 z h ht q u
(YaO z h q(Ready q Q))U Addr).
subst u;exists q;auto.
Qed.
End QLT.

Module QqJ.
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

Import QcH Qbb QtA Qa9 QZU QuY QLT QdM QN Qar Qa4.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition target_clear(sys:S)bs tx arr q :=
(forall c len,YV q c len ->
w2n bs+80<=w2n c /\24<=len /\w2n c+len<=w2n tx) /\
Yat(YBh bs arr)q /\
(exists w prev,YaA sys w prev /\Yat(YV prev)q) /\
(forall u,account_snapshot sys u bs tx ->
forall hp old,List.Forall2(YaP u bs)(block_rows++[YaC])old ->
(forall r,List.In r old ->Yay u hp r) ->
forall r,List.In r old ->Yat(YV r)q).

Theorem YQ6(z sys:S)h oldOwn bs oldTx arr previous prior tx w prev q:
Yhn z h oldOwn bs oldTx arr previous prior ->
oldOwn(n2w 88:word 64)(w2n bs+80-88) ->
YaA sys w prev ->(forall b k,Yyc bs prev b k ->oldOwn b k) ->
w2n h<=w2n tx ->account_snapshot z sys bs tx ->
List.In q prior ->Yay z h q ->target_clear sys bs tx arr q.
Proof.
intros Top Prefix Live More End Seed I R.
pose proof Top as(_ & _ & _ & _ & _ & Rows & _ & Ready & _ & _ & Gap & _).
pose proof(YcZt z h oldOwn bs oldTx arr previous prior q Top I R)as Away.
assert(Span:forall c len,YV q c len ->
w2n bs+80<=w2n c /\24<=len /\w2n c+len<=w2n tx).
{ intros c len Seg;destruct R as(Base & _ & Stride & Contents).
destruct(YgU z h _ _ _ _ Contents Base Stride c len Seg)as(Beg & Size & Fit).
destruct(Away _ _ c len(or_intror(or_introl Prefix))Seg)as[A|B];
change(w2n(n2w 88:word 64))with 88 in *;lia. }
split;[exact Span|split;[exact(Gap q(in_or_app _ _ _(or_intror I)))|split]].
- exists w,prev;split;[exact Live|].
intros b k c len Piece Seg.
destruct(N.lt_ge_cases(w2n bs)(w2n b+k))as[High|Low].
+ exact(Away b k c len(or_intror(or_introl(More b k(conj Piece High))))Seg).
+ left;pose proof(proj1(Span c len Seg));lia.
- intros u Step hp old O D r J b k c len Piece Seg.
apply(Away b k c len);[|exact Seg].
destruct(N.lt_ge_cases(w2n b)(w2n tx))as[Early|Late];[|left;lia].
right;right;exact(Y4S z u bs tx h previous Rows Ready
(Ycb z sys u bs tx Seed Step)hp old O D r J b k Piece Early).
Qed.
End QqJ.

Module QdGr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QdV Qem QT QNj QU QQ QD2 QDw QqJ QdM QN QPz Qar Qaz Qi4 Qad Qeu Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section PriorInner.
Context(sys:S)(bs pl rows count bo arr tx log buf:word 64)(extra:word 64->N->Prop)(q:table_instance).
Local Abbreviation extended := (fun b len=>extra b len \/YV q b len).

Lemma target_mark_layout(s:S):
target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->
YbT s tx ->
Ycs bs pl rows count bo arr tx log buf extra s ->
Ycs bs pl rows count bo arr tx log buf extended s.
Proof.
intros(Span & _ & _ & Block)Snap Tx(Active & Bounds & Apart).
split;[exact Active|split].
- intros hp Ptr b len[E|Seg];[exact(Bounds hp Ptr b len E)|].
pose proof Active as(h0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Range).
destruct Active as(h & old & fresh & H & _ & _ & _ & Fit & _).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj1(Range bs 80(or_introl(or_introl(conj eq_refl eq_refl)))))as Low.
destruct(Span b len Seg)as(L & K & F);lia.
- intros hp old fresh Ptr Rows Fresh Group item I b len c k[E|Seg]Piece.
+ exact(Apart hp old fresh Ptr Rows Fresh Group item I b len c k E Piece).
+ apply in_app_or in I as[J|J].
* assert(Ready:forall r,List.In r old ->Yay s hp r)
by(intros r R;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl R))))).
destruct(Block s Snap hp old Rows Ready item J c k b len Piece Seg)as[A|A];[now right|now left].
* destruct(YajF _ _ _ _ Fresh J)as(spec & Member & (_ & Slot) & _).
pose proof(Tx spec(Yv item)Member Slot)as Low.
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror J))))as Ready.
pose proof(Ytj s hp item c k
(YaO s hp item Ready)Piece)as Above.
left;pose proof(Span b len Seg);lia.
Qed.


Context(cell directory:word 64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).






End PriorInner.
End QdGr.

Module Qa16.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qf8 QbR Qem Qm8 QT QU Qan Qaj QQ Qcs QD2 Q7U Q1u Q3b QQL QqA QDw Qab Qai QJ Qac QqJ QgA QdGr QdM Qe4 Qgh Qaa QN Qaq Qar QG Qaz Qi4 Qeu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import alignment.
Import lemmas.

Local Abbreviation Yrq := (Yh guestFn_get_code).

Theorem target_ext_code sys q input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->
Ycs bs pl rows n bo arr tx log buf
(Ymy(YoR bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->
w2n nib+64<=w2n addr ->w2n YF<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->YbT s tx ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yb0(YV q)s t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Clear Snap Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=Ymy(YoR bs pl rows n bo arr tx log buf)addr).
set(wide:=fun b len=>extra b len \/YV q b len).
pose proof(target_mark_layout sys bs pl rows n bo arr tx log buf extra q s Clear Snap Floor Tables)as Full.
pose proof Clear as(Span & Gap & _).
assert(Q:query_owned wide addr).
{ destruct(YaFl(YoR bs pl rows n bo arr tx log buf)addr Al Fit)as(F & Covered).
split;[exact F|]. intros x X;destruct(Covered x X)as(b0 & len & R & C).
exists b0,len;exact(conj(or_introl R)C). }
destruct(ordinary_account_return input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
wide nib addr a D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)Account)
Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(intros b0 len[[[_ Hi]|[-> ->]]|Seg];try pose proof(Span b0 len Seg);split;lia)Cell Buf ltac:(lia)U P
Full
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan)Q eq_refl Get TimeMid)as(Layout & Catalog & Keep).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))as Final.
pose proof(Yn _ _ _ _ _ _ Site CodeSite)as Hit.
destruct(YoV input ctxt s0 k out Yrq code_entry D Out Hit)as(block & NameB & KeyB).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);change(FLOOKUP(globals code_entry)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in NameB;injection NameB as <-.
pose proof(YuZ input ctxt s0 k out Yrq code_entry _ _ D Out Hit Bs KeyB)as Ord.
assert(Own:wide(YE bs)64)by(left;left;split;[apply active_key_region|lia]).
destruct(YctY bs pl rows n bo arr tx log buf wide code_entry post v
(path_mapped _ _ _ _ Mo Hit)Layout Own KeyB ltac:(lia)ltac:(lia)CodeRun)as(_ & Words).
intros c len x Seg CellX.
change(memory(Yl t)x=memory s x);rewrite Final.
refine(eq_trans(Words c len x(or_intror Seg)CellX _) (Keep c len x(or_intror Seg)CellX)).
destruct(Gap(YE bs) (Yc5(YE bs)arr)c len
(conj eq_refl eq_refl)Seg);unfold Yc5 in *;unfold YA in CellX;lia.
Qed.
End Qa16.

Module QcLU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbT Qbb Qas Qem QY QT QU QZ Qb5 QbGj QQ Qa9 QD2 Qbn QbW QBr QaqX Qy0 QdM QaG QN Qaq Qar QaO Qad Qbm QaT Qcd Qcb QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (Yda(Ybp bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma Ydg9(s t:state 64 F) (in_block:bool)row tab key value ret:
Ycs bs pl rows count bo arr tx log buf extra s ->Yau s ->
(in_block=true ->row=YaC) ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,extra b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros((hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Group & Bounds) & Ext & Apart)
Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:YcS s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A).
split;[exact(YaO s hp r R)|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,Yct key(record_key_size row)a ->exists b len,combined b len /\YA b len a)
by(intros a Q;destruct(Covered a Q)as(b & len & E & C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[YaC]else tx_rows)in *.
set(owner:=if in_block then bs else tx)in *.
assert(Sel:exists pre item post,old++fresh=pre++item::post /\YaP s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++fresh);split;[rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. pose proof Unique as ND;rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yv item))by(congruence).

destruct(Links bs tx Bs Ts)as(Floor & Fields & hb & br & Pb & Sb & Rb & Wb).
unfold Yo in Pb;rewrite H in Pb;injection Pb as <-.
assert(Live:YaM s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Ya6 s hp hp item br Ready(proj1 Rb));
pose proof(proj2 Sb);change(Yj s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as <-.
assert(E:item=r)by(apply(Ya6 s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(Yb2I s t hp combined pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit Live Full Run)as(stop & a & P & Align & Span & Origin & New & Kept & Keep).
assert(W:forall b len x,combined b len ->YA b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall q,List.In q(old++fresh) ->q<>item ->
forall b len x,YV q b len ->YA b len x ->memory t x=memory s x).
{ intros q I NE b len x Seg C;apply(Keep b len x);[|exact C]. right;exists q;split;[|exact Seg].
rewrite ListEq,in_app_iff in I;apply in_or_app;destruct I as[I|[Eq|I]];congruence ||auto. }
assert(Ready:forall q,List.In q(old++fresh) ->Ybb s hp q).
{ intros q I;rewrite ListEq in I;exact(proj1(proj1 Full q I)). }
assert(End:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Slots:forall i,i<=72 ->Yj t bs i=Yj s bs i).
{ intros i Low;unfold Yj;apply(W bs 80);[left;left;left;auto|].
unfold YA;rewrite Yq by lia;lia. }
destruct in_block.
- specialize(BlockOnly eq_refl);subst row;unfold owner in Slot.
change(Yj s bs 72=Word tab)in Slot.
assert(SlotI:Yj s bs 72=Word(Yv item))by congruence.
split.
+ refine(YcgG s t bs tx hp old fresh[]Block Tx Ready _ End _).
* now rewrite app_nil_r.
* intros b len x[(-> & ->)|[(-> & ->)|(q & I & Ne & _ & Seg)]]Cell.
-- exact(W bs 80 x(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))Cell).
-- exact(W tx 72 x(or_introl(or_intror(conj eq_refl eq_refl)))Cell).
-- refine(Peer q I _ b len x Seg Cell).
intro Eq;subst q;apply Ne;change(Yv item=theWord(Yj s bs 72));now rewrite SlotI.
+ refine(Yb3q s t bs tx hp stop item(Ydt item a) (proj1 Live)SlotI(proj1 New)_ ltac:(lia)eq_refl Origin).
rewrite Slots by lia;exact SlotI.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(Y1i s t bs tx hp old D B Block Slots _).
intros q I;assert(J:List.In q(old++fresh))by(apply in_or_app;auto).
split;[exact(Ready q J)|];refine(Peer q J _).
intro Eq;subst q.
unfold specs in Member.
destruct(Ybg _ _ _ _ _ Tx Member)as(xs & r & ys & EF & ((_ & Sl) & _)).
assert(Ir:List.In r fresh)by(rewrite EF;apply in_elt).
assert(E:item=r)by(apply(Ya6 s hp hp item r(proj1 Live)(Ready r(in_or_app _ _ _(or_intror Ir))));unfold owner in Slot;congruence).
subst r;rewrite map_app,EF,map_app in ND;cbn[map]in ND.
rewrite app_assoc in ND;apply(List.NoDup_remove_2 _ _ _ ND);apply in_or_app;left;apply in_or_app;left;apply in_map;exact I.
Qed.
End OrdinaryMarks.
End QcLU.

Module Qc6Y.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QdV Qf8 QgD Qc6M QbT QbR Qas Qem Qm8 Q78 QY QT QU QZ Qaj QQ Qbc QD2 Q1u Q3b QQL QqA Qab QJ Qac QcLU QaqX QdM Qaa QN Qaq Qar QG Qaz QaO Qad Qbm QaT Qcb QcC.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import panLang.
Local Abbreviation body:=(Yh guestFn_get_code).

Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (Ycs bs pl rows n bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YE bs).
Lemma Yh5u(s t:state 64 F):
mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->
Ya s(strlit "k")addr ->evaluate(YdR 40 "k",s)=(None,t) ->
Yau s ->account_snapshot s t bs tx.
Proof.
intros M Layout Own Bound Addr Run Links.
pose proof Layout as((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _) & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(YkP s t 40 "k" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Le:layout en)by(change(layout(Yl en));rewrite Entry;exact Layout).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,Yct addr(record_key_size row)a ->exists b len,extra b len /\YA b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YA;rewrite(Ynn addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }

refine(YdM s fin t bs tx Exit
(Ycb s en fin bs tx(YdM s s en bs tx Entry(Yja s bs tx))_)).
exact(Ydg9 bs pl rows n bo arr tx log buf extra en fin false row(Yv item)addr(n2w 1)rv
Le(Yb8 s en Entry Links)ltac:(intro E;discriminate E)Member Se Me T K V Fit Query Body).
Qed.

Lemma Ye5i(s t:state 64 F):
layout s ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n addr)52 ->
account_snapshot s t bs tx.
Proof.
intros((hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _ & Gr & _) & _)Low Bound D B Around.
refine(Y1i s t bs tx hp old D B Bl _ _).
- intros i J;unfold Yj;apply Around;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r I;destruct(proj1 Gr r(in_or_app _ _ _(or_introl I)))as(Fresh & Away).
split;[exact(YaO s hp r Fresh)|].
intros b len x Seg Cell;apply Around.
destruct(Away addr 64 b len(Qf8.active_key_region _ _ _ _ _ _ _ _ _)Seg)as[L|R];unfold YA in Cell;lia.
Qed.

Theorem Yh5n(s t:state 64 F)rv:
mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->

Yau s ->account_snapshot s t bs tx.
Proof.
intros M Layout Own Key Low Bound Run Links.
destruct(Yaaq s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Data & Dom & Byte)|(u & mid & At & K & Gl & Dom & Byte & Around & Mark & Final & Df & Bf)].
- exact(Ye5i s t Layout Low Bound Dom Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- pose proof(Yb40 s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
destruct(Ygvu bs pl rows n bo arr tx log buf extra u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark)as(Lm & _).
refine(Ycb s u t bs tx(Ye5i s u Layout Low Bound Dom Byte Around)
(Ycb u mid t bs tx _
(Ye5i mid t Lm Low Bound Df Bf(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))))).
apply(Yh5u u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark).
pose proof Layout as((h & _ & _ & H & _) & _).
assert(Hu:Yo u h)by(unfold Yo;now rewrite Gl).
refine(Yg2A s u bs pl rows n bo arr tx log(BuilderKeyBuffer buf) (proj1 Layout)Low Bound
(ex_intro _ h(ex_intro _ h(conj H(conj Hu(N.le_refl _)))))Dom Byte _ _(fun h0 x _ _ _=>Around x)Links);now rewrite Gl.
Qed.
End Code.
Theorem Yfn3 input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=Ymy(YoR bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Ycs bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->

Yau s ->account_snapshot s t bs tx.
Proof.
intros regions D start Out Site Cell Buf Early End Layout Scan Run Links.
destruct(YoV input ctxt s0 k out body s D Out Site)as(block & Name & Key).
pose proof Layout as((_ & _ & _ & _ & _ & _ & _ & _ & Bs & _) & _);rewrite Bs in Name;injection Name as <-.
pose proof(YuZ input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
refine(Yh5n bs pl rows n bo arr tx log buf regions s t rv
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))Layout _ Key ltac:(lia)ltac:(lia)Run Links).
left;split;[apply active_key_region|lia].
Qed.
End Qc6Y.

Module QdGs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaLb Qem Qas Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn QaT Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.

Local Opaque evaluate Yi guestAst.

Import QaFf Qcp Qip QaB Qcq QoG QdR QuA Qcb Qfv QfS Qii QaT QaL QDw QBv QbX QcV Qa4 Qbx Qae QZ.


Import QD2 Qcsj QcC.

Import Qeu Qng Qg6 Qcd.
Import QgD QcLU QdM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Abbreviation regular := (Yda(Ybp bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s := (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).

Local Abbreviation Lyt := (Ycs bs pl rows count bo arr tx log buf extra).
Lemma YlfE(s t:state 64 F)addr ret :
mapped s ->Lyt s ->Yau s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr[Fit Query]Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & Bs & _ & Block & _) & _).
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block In)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(ent & fin & v & key & En & Exit & Bind & T & K & V & Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
assert(L:Lyt ent)by(change(Lyt(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yv item))
by(change(Yj(Yl ent)bs 72=Word(Yv item));rewrite En;exact(proj2 Slot)).

assert(Le:Yau ent)by exact(Yb8 s ent En Links).
refine(YdM s fin t bs tx Exit
(Ycb s ent fin bs tx(YdM s s ent bs tx En(Yja s bs tx))_)).
exact(Ydg9 bs pl rows count bo arr tx log buf extra ent fin true YaC(Yv item)addr(n2w 1)v
L Le(fun _=>eq_refl)In SlotE Me T K V Fit Query Body).
Qed.
Lemma YlfK(s t:state 64 F)addr :
mapped s ->Lyt s ->Yau s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(YdR 8 "addr",s)=(None,t) ->
account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr[Fit Query]Run.
pose proof Layout as((hp & old & fresh & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _) & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybg s tx _ fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(ent & fin & v & T & K & V & En & Body & Exit).
assert(L:Lyt ent)by(change(Lyt(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yv item))
by(change(Yj(Yl ent)tx 8=Word(Yv item));rewrite En;exact(proj2 Slot)).

assert(Le:Yau ent)by exact(Yb8 s ent En Links).
refine(YdM s fin t bs tx Exit
(Ycb s ent fin bs tx(YdM s s ent bs tx En(Yja s bs tx))_)).
exact(Ydg9 bs pl rows count bo arr tx log buf extra ent fin false row(Yv item)addr(n2w 1)v
L Le(ltac:(intro E;discriminate E))In SlotE Me T K V Fit Query Body).
Qed.
End OrdinaryMarks.
End QdGs.

Module QcLV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters SourceSemantics.
Import alignment.
Import QgD QaJZ Qas Qem QT Qah QU Qan Qaj QQ Qcs QD2 QHU QDw QaFf Qab Qai Qaf QJ Qac QdGs QaPv QdM Qaa QN QG Qaz QcC QfN QfW QhV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation optional := (Yh guestFn_get_account_optional).
Theorem Yhym input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->w2n nib+64<=floor ->w2n YF<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yau s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
Yau t /\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Lyt:=Ycs bs pl rows n bo arr tx log buf extra).
set(scan:=fun x:state 64 HostMemory.HostMemory=>withdrawal_scan_catalog x bs pl rows n bo arr tx log buf cell directory floor).
refine(owned_catalog_optional_observer extra(fun u=>Lyt u /\scan u /\Yau u /\account_snapshot s u bs tx)
_ _ _ s t addr rv Ms(conj L(conj C(conj Links(Yja s bs tx))))Q Addr _ Run).
- intros u v Frame(Lu & Cu & W & Snap);split.
+ change(Lyt(Yl v));rewrite Frame;exact Lu.
+ split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(conj(Yb8 u v Frame W)(YdM s u v bs tx Frame Snap)).
- intros u v key Mu(Lu & Cu & W & Snap)Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(Yd87 bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark)
(Ycb s u v bs tx Snap(YlfK bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark))))).
- intros u v key r Mu(Lu & Cu & W & Snap)Covered K Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key r Mu Lu Cu K Covered Mark)as(Lv & Cv & Keep).
exact(conj Lv(conj Cv(conj(Yd85 bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark)
(Ycb s u v bs tx Snap(YlfE bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark))))).
- intros u v r Here(Lu & Cu & Live & Snap)Body Time.
assert(Nu:FLOOKUP(globals u)YaD=Some(ValWord nib)).
{ rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YbKV Here));exact Nib. }
destruct(Yfn6 input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D(Yn _ _ _ _ _ _ At Here)Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv & Cv & W).
refine(conj Lv(conj Cv(conj(W Live)(Ycb s u v bs tx Snap _)))).
pose proof(proj1 Lu)as(hp & old & fresh & Ptr & _ & Hi & _).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
refine(Ydgt u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp(proj1 Lu)Ptr
ltac:(change(2701132496<=w2n bs)in SB;lia)Dom Byte _).
intros x Low End;apply(YjH u v x r(YN _ _(proj1 Ms)_ _ Here));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v hp nib x lower r D(Yn _ _ _ _ _ _ At Here)
Ptr Hi End Nu ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
Qed.
End QcLV.

Module QcLW.
Import QaPv QcLV QdM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QaL.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import extra.
Import panLang.
Import QHU QrB QoD Qe4 Qbo QBX Qau QT Qgh QaB QbR QbN.
Local Abbreviation account := (Yh guestFn_get_account).

Import QaJZ QgD QcC.
Theorem Ydg4 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->w2n nib+64<=floor ->w2n YF<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ycs bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yau s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycs bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
Yau t /\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycs bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->
Layout u /\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v /\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite Yvf in Run,At.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le & Ce).
destruct(Yhym input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce(Yb8 s en eq_refl Links)Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz & Cz & Saved & Snap).
pose proof(Yb8 z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb & Cb).
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(Yjk _ _ _ _ End))as Result.
assert(Transition: Layout mid /\Catalog mid bs pl rows n bo arr tx log buf cell directory floor /\
Yau mid /\account_snapshot b mid bs tx).
{ destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj Lb(conj Cb(conj LbLinks(Yja b bs tx))))].
assert(E:reached QG.entry_call start YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group & Ext & _).
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M(Yad _ _ _ D)
E Ptr Align Hi ltac:(lia)Call)as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm & Cm).
split;[exact(YYc b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].

split.
2:{ exact(YaFc b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp Group Hp
ltac:(change(2701132496<=w2n bs)in SB;lia)Dom Byte(fun a _=>Keep a)). }
refine(Y3V b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm hp top Hp Top
(proj1 Span)Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold Yo in Hh;rewrite Hp in Hh;injection Hh as <-;exact(Keep x Hx). }
destruct Transition as(Lm & Cm & W & More);destruct(Frame mid t Result(conj Lm Cm))as(Lt & Ct).
refine(conj Lt(conj Ct(conj(Yb8 mid t Result W)_))).
exact(YdM s mid t bs tx Result
(Ycb s b mid bs tx
(YdM s z b bs tx eq_refl
(Ycb s en z bs tx(YdM s s en bs tx eq_refl(Yja s bs tx))Snap))More)).
Qed.
End QcLW.

Module QaPw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QbX QbAl Qcwp QgD QbR Qas Qem QT QU Qan Qaj QQ Qcs QD2 Q3b QQL Qab Qai QJ Qe4 Qgh Qaa QN Qaq QG Qaz Qad QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import alignment.
Import lemmas.

Local Abbreviation Yrq := (Yh guestFn_get_code).

 
Lemma YaBD {F}(s:state 64 F)bs pl rows n bo arr tx log buf addr:
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->
Ycs bs pl rows n bo arr tx log buf
(Ymy(YoR bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Group Low Bound.
destruct(Ya4V s bs pl rows n bo arr tx log buf Group)as(_ & Size & Apart).
pose proof Group as(h & old & fresh & Ptr & _ & _ & BT & Th & _).
assert(Lo:88<=w2n addr)by(unfold sourceBase in Low;lia).
split;[exact Group|split].
- intros hp H b len[Owned|[-> ->]];[exact(Size hp H b len Owned)|].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-;lia.
- intros hp os fs H Bl Tr G q I b len c k[Owned|[-> ->]]Seg.
+ exact(Apart hp os fs H Bl Tr G q I b len c k Owned Seg).
+ destruct(proj2(proj1 G q I)(n2w 88)(w2n bs+80-88)c k
ltac:(left;do 5 right;split;reflexivity)Seg)as[L|R];change(w2n(n2w 88:word 64))with 88 in *;unfold YS;lia.
Qed.

Theorem YcTs input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->
Ycs bs pl rows n bo arr tx log buf
(Ymy(YoR bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->
w2n nib+64<=w2n addr ->w2n YF<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yau s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yau t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=Ymy(YoR bs pl rows n bo arr tx log buf)addr).
destruct(YaS7 input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
extra nib addr a D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)Account)
Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(intros b0 len[[_ Hi]|[-> ->]];split;lia)Cell Buf ltac:(lia)U P
Tables
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (Yb8 s account_entry eq_refl Seen)
(YaFl _ addr Al Fit)eq_refl Get TimeMid)as(Layout & Catalog & Links).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))as Final.
apply(Yb8 post t Final).
exact(Yd82 input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr
D Out(Yn _ _ _ _ _ _ Site CodeSite)Cell Buf Key Arr Layout(withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog)CodeRun
(Yb8 mid code_entry eq_refl Links)).
Qed.

Theorem Ya4Y input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n addr ->w2n YF<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yau s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yau t.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(YcTs input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out Site(YaBD s bs pl rows n bo arr tx log buf addr Tables Lo Near)
Scan Bound Name ltac:(lia)ltac:(lia)Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Seen Run Time).
Qed.
End QaPw.

Module QaY8.
Import Qc6Y QcLW QaPw QdM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QbX QbAl Qcwp QgD QbR Qas Qem QT QU Qan Qaj QQ Qcs QD2 Q3b QQL Qab Qai QJ Qe4 Qgh Qaa QN Qaq QG Qaz Qad QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import alignment.
Import lemmas.

Local Abbreviation Yrq := (Yh guestFn_get_code).

Theorem YcTt input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->
Ycs bs pl rows n bo arr tx log buf
(Ymy(YoR bs pl rows n bo arr tx log buf)addr)s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->
w2n nib+64<=w2n addr ->w2n YF<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yau s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=Ymy(YoR bs pl rows n bo arr tx log buf)addr).
destruct(Ydg4 input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
extra nib addr a D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)Account)
Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(intros b0 len[[_ Hi]|[-> ->]];split;lia)Cell Buf ltac:(lia)U P
Tables
(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (Yb8 s account_entry eq_refl Seen)
(YaFl _ addr Al Fit)eq_refl Get TimeMid)as(Layout & Catalog & Links & Snap).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))as Final.
refine(YdM s post t bs tx Final
(Ycb s code_entry post bs tx
(YdM s mid code_entry bs tx eq_refl
(Ycb s account_entry mid bs tx
(YdM s s account_entry bs tx eq_refl(Yja s bs tx))Snap))_)).
exact(Yfn3 input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr
D Out(Yn _ _ _ _ _ _ Site CodeSite)Cell Buf Key Arr Layout(withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog)CodeRun
(Yb8 mid code_entry eq_refl Links)).
Qed.

Theorem YbfF input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs<=floor ->FLOOKUP(globals s)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n addr ->w2n YF<=w2n addr ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yau s ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(YcTt input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out Site(YaBD s bs pl rows n bo arr tx log buf addr Tables Lo Near)
Scan Bound Name ltac:(lia)ltac:(lia)Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Seen Run Time).
Qed.
End QaY8.

Module Qcww.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QaA Qas Qage QD2 Q3b QQL QcP Qaq Qad Qcb.
Open Scope N_scope.

 
Lemma Ydzu {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns addr:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
(exists b len,owns b len /\w2n b<=w2n addr /\w2n addr+24<=w2n b+len) ->
Ycs bs pl rows n bo arr tx log buf
(Ymy(YoR bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Cover Group(b & len & Own & L & R).
pose proof(YnF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Group)as G.
destruct(Ya4V s bs pl rows n bo arr tx log buf G)as(_ & Size & Apart).
destruct Group as(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & B & T & _ & Rows & _ & Bounds).
destruct(Bounds b len Own)as(Lo & _ & Hi).
split;[exact G|split].
- intros hp H c k[Owned|[-> ->]];[exact(Size hp H c k Owned)|].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-;lia.
- intros hp os fs H Bl Tr Gr q I c k x y[Owned|[-> ->]]Seg.
+ exact(Apart hp os fs H Bl Tr Gr q I c k x y Owned Seg).
+ assert(E:old=os).
{ refine(Yt9 s h hp bs _ old os B Bl _ _);intros r J.
- exact(proj1(proj1 Rows r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl J)))))).
- exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J)))). }
assert(Fs:fresh=fs).
{ refine(Yt9 s h hp tx _ fresh fs T Tr _ _);intros r J.
- exact(proj1(proj1 Rows r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror J)))))).
- exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror J)))). }
subst os fs.
destruct(proj2(proj1 Rows q(in_or_app _ _ _(or_introl I)))b len x y Own Seg)as[A|A];unfold YS;lia.
Qed.
End Qcww.

Module QbHz.
Import HostMemory.
Import Qa16 QqJ Qi4 Qar Q4F.
Import QdM QaY8.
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
Import QaA QgD QbR Qas QT QU QU9 QaoK QbC Qan Qaj QQ Qa6 QsQ QDw Qab Qai QfU Qarl QJ QaW Qac QaPw Qcww Qaa QN QG QAg Qaz Qa8f QcC Qsw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).

Definition target_step(sys s t:state 64 HostMemory.HostMemory)bs tx arr :=
account_snapshot s t bs tx /\
(account_snapshot sys s bs tx ->forall q,target_clear sys bs tx arr q ->Yb0(YV q)s t).

Lemma target_step_trans sys s u t bs tx arr:
target_step sys s u bs tx arr ->target_step sys u t bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros(A & L)(B & R);split;[exact(Ycb s u t bs tx A B)|].
intros Seed q Clear b len x Seg Cell.
exact(eq_trans(R(Ycb sys s u bs tx Seed A)q Clear b len x Seg Cell)
(L Seed q Clear b len x Seg Cell)).
Qed.

Lemma target_step_frame sys s u t bs tx arr:
Yl t=Yl u ->target_step sys s u bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros E(Snap & Carry);split;[exact(YdM s u t bs tx E Snap)|].
intros Seed q Clear b len x Seg Cell.
change(memory(Yl t)x=memory s x);rewrite E;exact(Carry Seed q Clear b len x Seg Cell).
Qed.

Lemma target_step_earlier sys s t bs tx arr:
88<=w2n bs ->account_snapshot s t bs tx ->YIH s t tx ->target_step sys s t bs tx arr.
Proof.
intros Low Snap Prior;split;[exact Snap|].
intros Seed q Clear b len x Seg Cell.
destruct(proj1 Clear b len Seg)as(L & Size & End).
exact(Prior b len x ltac:(lia)Size End Cell).
Qed.

Theorem history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YF<=w2n bs ->Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
reached body sys YaF dispatch ->reached YaF dispatch Yjb warmed ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=Yag base key stop in
Ysl bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
w2n bs<=w2n key ->Yau warmed ->evaluate(Yjb,warmed)=(None,fin) ->
exists post last,reached Yjb warmed YnU post /\
evaluate(YnU,post)=(None,last) /\Yl fin=Yl last /\clock fin=clock last /\
Ysl bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post /\
Yau post /\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjb warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YA4 _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrT key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaN _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(YDc bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(YbzX input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active(Yn _ _ _ _ _ _ At Entry)))as Hit.
destruct(YDr input ctxt s0 k out ext ex D Out Hit)as(owner & nib & B & Nib & Above).
destruct Before as(Tables & Before).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
assert(Area:exists b len,owns b len /\w2n b<=w2n key /\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(Ydzu ex bs pl rows n bo arr tx log buf msg fence first owns key
(fun b len Own=>or_introl(Cover b len Own))Tables Area)as Layout.
pose proof(YcTs input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P
(Yb8 warmed ex eq_refl Links)Call Cut)as Kept.
pose proof(YcTt input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P
(Yb8 warmed ex eq_refl Links)Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P
Clear(YdM sys warmed ex bs tx eq_refl Seed)
(proj1(Yb8 warmed ex eq_refl Links bs tx Bs Ts))Call Cut). }
exact(YdM warmed ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))bs tx eq_refl
(Ycb warmed ex ef bs tx
(YdM warmed warmed ex bs tx eq_refl(Yja warmed bs tx))Snap)). }
2:{ exact(Yb8 ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Kept). }
exact(YDc bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End QbHz.

Module QdGt.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbb QY QZ QbW QcP QN Qar QaO Qad Qa4 Qeu Qbm QaT QeE Qcd Qcb QcC.
Open Scope N_scope.

Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Lemma Yi5L {F}(s t:state 64 F)bs tx msg fence first owns:
YaR s bs tx msg fence first owns ->
YaR t bs tx msg fence first owns ->
owns fence(w2n first-w2n fence) ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a) ->
Yau s ->Yau t.
Proof.
intros(hp & old & fresh & warm & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BG & TG & _)Area Same Dom Byte Keep Links b u B U.
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Same).
pose proof H as Ptr;unfold Yo in Ptr.
rewrite BG in B;injection B as <-;rewrite TG in U;injection U as <-.
destruct(Links bs tx Bs Ts)as(Order & Fields & hb & q & Pb & Sb & Rb & Wb).
assert(Row:forall base spec r,
(base=tx /\List.In spec tx_rows \/base=bs /\spec=YaC) ->
Yj s base(record_offset spec)=Word(Yv r) ->YaM s hp r ->
YaM t hp r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\
Yj s base(record_offset spec)=Word(Yv item)).
{ destruct Kind as[[-> I]|[-> ->]].
- destruct(Ybg s tx _ _ spec Tx I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ _ Block I)as(pre & item & post & Eq & (_ & Sl) & _).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item & I & Cell).
destruct(proj1 Gr item(in_or_app _ _ _(or_introl I)))as(Ready & Apart).
assert(Eq:item=r)by(apply(Ya6 s hp hp item r(YaO s hp item Ready)(proj1 Tr));congruence).
subst item;apply(Yed s t hp r Tr Dom Byte).
intros x len a Seg(Lo & Hi).
destruct Ready as(Base & Width & Stride & Contents).
pose proof(YgU _ _ _ _ _ _ Contents Base Stride x len Seg)as(_ & _ & Cap).
destruct(Apart fence(w2n first-w2n fence)x len Area Seg);apply Keep;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->
Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(Yhg s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr & r & Pr & Sr & Tr).
unfold Yo in Pr;rewrite Ptr in Pr;injection Pr as <-.
exists hp,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)]].
- unfold Yo in Pb;rewrite Ptr in Pb;injection Pb as <-.
exists hp,q;split;[exact Stop|split].
+ destruct Sb as(D & Val);split;[now rewrite Dom|unfold Yj;rewrite Keep;[exact Val| |]].
all:rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ exact(conj(Row bs YaC q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)Wb).
Qed.
End QdGt.

Module Qcwx.
Import Q4F.
Import QdM QaqX QZ Qbf Qcb Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA Qas QbGc QY Qb1 Qa2 QawZ QYN QaJ9 QZ Qap QQ Qai QfU Qaf Qarl QJ QdGt QcP QN QG QcC Qsw.
Open Scope N_scope.
Local Opaque evaluate Yi.

Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:YdJ child.
Hypothesis Fr:YG child.
Hypothesis Link:Yj en child 112=Word msg.

Local Lemma YfQM(s t:state 64 F)p res depth:
call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")depth)p=true ->
reached YaF en p s ->
YaR s bs tx msg fence first owns ->
YaR t bs tx msg fence first owns ->
evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->
Yau s ->Yau t /\account_snapshot s t bs tx /\YIH s t tx.
Proof.
intros Check At G New Run Keep.
pose proof G as(hp & old & fresh & warm & Ptr & A & Hi & _ & _ & _ & MsgEnd & End & _).
pose proof(YbD(strlit "heap_ptr")_(Ybw(strlit "heap_ptr")depth)p Check s t _
(YN _ _(proj1 M)_ _ At)Run)as EqHeap.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
intro Links.
assert(OutsideWords:forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a).
{ intros a Old Outside.
apply Keep;[exact Old| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
}
split.
- exact(Yi5L s t bs tx msg fence first owns G New(Cover _ _(or_intror(conj eq_refl eq_refl)))EqHeap Domain Byte OutsideWords Links).
- split.
2:{ intros b len x L Size Fit Cell.
pose proof G as(h & os & fs & ws & _ & _ & Max & BT & TF & FM & MF & FH & _).
change(w2n h<=scratchStart)in Max;unfold YA in Cell;apply OutsideWords;lia. }
pose proof G as(h & os & fs & ws & _ & _ & Max & BT & TF & FM & MF & FH & _ & _ & Bl & _ & _ & Gr & _).
change(w2n h<=scratchStart)in Max.
refine(Y1i s t bs tx h os Domain Byte Bl _ _).
+ intros i J;unfold Yj;apply OutsideWords;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
+ intros r I;assert(A0:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Gr r A0)as(R & Away).
pose proof(YaO s h r R)as Ready.
split;[exact Ready|].
intros b len x Seg Cell.
destruct Ready as(Base & _ & Str & Rep).
destruct(Ycu s h _ _ _ _ Rep Base Str b len Seg)as(_ & _ & End0).
destruct(Away fence(w2n first-w2n fence)b len(Cover _ _(or_intror(conj eq_refl eq_refl)))Seg);
unfold YA in Cell;apply OutsideWords;lia.
Qed.
Theorem YdzD(s t:state 64 F):
reached YaF en YnU s ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(YnU,s)=(None,t) ->
Yau s ->YaR t bs tx msg fence first owns /\
YfN t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yau t /\account_snapshot s t bs tx /\YIH s t tx.
Proof.
intros At G Bound Run Links.
destruct(Yem9 en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
Cover M Ev Cells Fr Link s t At G Bound Run)as(New & C).
split;[exact New|split;[exact C|]].
refine(YfQM s t YnU _ 0 ltac:(vm_compute;reflexivity)At G New Run _ Links).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.

Theorem Ydzo(start s t:state 64 F)lower rv:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaF en ->
reached YaF en Yfn s ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yfn,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Yau s ->YaR t bs tx msg fence first owns /\
YfN t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yau t /\account_snapshot s t bs tx /\YIH s t tx.
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time Links.
destruct(Yetn en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
Cover M Ev Cells Fr Link start s t lower rv Mapped Base Un Saved AtDispatch At G Bound Run Time)as(New & C).
split;[exact New|split;[exact C|]].
refine(YfQM s t Yfn _ 6 ltac:(vm_compute;reflexivity)At G New Run _ Links).
intros a Low Outside _.
exact(YRT start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low
(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End Qcwx.

Module QclK.
Import QdM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbX QaA QgD QbR Qas QY QT Qb1 Qkj QU QYN Qau QbC Qan Qap Qaj QaI QQ Qa6 Qab Qai Qbq Qjn QfU Q4B QJ QaW Qac Qcwv QbHz Qcwx QcP Qaa QN QG Qaz QaO6 QcC Qsw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Theorem history_suffix_links input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YF<=w2n bs ->Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
reached body sys YaF dispatch ->reached YaF dispatch YvJ post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
YG child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
Yj dispatch child 112=Word msg ->
evaluate(YaF,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
Ya post(strlit "msg")msg ->Yc8 post child msg ->
YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YfN post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yaj post msg 152 first ->YaR post bs tx msg fence first base ->Yau post ->
evaluate(YvJ,post)=(Ydq false rv,resumed) ->
Yau ended /\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Md);apply(Yca dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(Ydzm post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base
CoverBase(path_mapped _ _ _ _ Md Post)Name Fr Handle Group BoundPost First TablesPost Live TailPost)
as(gate & last & Gate & Exit & Guard & Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaN _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached YaF dispatch Yfn s ->
YaR s bs tx msg fence first base ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yfn,s)=(Some(panSem.Return rv),last) ->
Yau s ->target_step sys post s bs tx arr ->Yau ended /\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(Ydzo dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)
as(_ & _ & Kept & Step & Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr(eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap(target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(Yb8 last ended(eq_trans Return Exit)Kept). }
destruct Cases as[((At & Eval) & WarmGate & Catalog & L & SkipSnap & SkipKeep)|
(end_arm & key & stop & warmed & fin & Warmed & WarmRun & ArmFrame & Address & Al & Low & Room & WarmTables & Before & Good & WarmSnap & WarmKeep & AfterArm & Eval)].
- exact(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval L(target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(Yn _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaN _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room Low Good WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & Links & ExtSnap).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yag base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YdzD dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables & AfterCatalog & Held & ResultSnap & ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame
(target_step_trans sys post warmed tail bs tx arr(target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep)
(target_step_trans sys warmed done_ tail bs tx arr ExtSnap
(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(Yb8 tail end_arm Frame Held)|exact EndSnap].
+ change(YaR(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YzY tail bs tx msg fence first owns base Cover AfterTables).
+ exact(Yzl tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End QclK.

Module Qc6Z.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbGb QDw QbCL Qsw QPB Qem QaA Qa6 QVo QfU Qage Qas Qaz QbR Qaj Qan Qe4 Qgh Qac Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Import Qa8f QcLO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Yrq:=(Yh guestFn_get_code).

 
Theorem YhfM input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached sys_body sys YaF dispatch ->reached YaF dispatch ext s ->
lower<=clock(snd(evaluate(YaF,dispatch))) ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
(forall a,Ykd dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@YDc HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mid:Catalog mid).
{ apply(Yfc4 input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(YnF code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(YeNN input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd
D Out(Yn _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit & Words).
pose proof(Yepg input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT & Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(Yzl post t bs pl rows count bo arr tx log buf cell directory floor ceiling
(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))(proj2 Done)).
Qed.
End Qc6Z.

Module QdGu.
Import HostMemory.
Import Qa16 QqJ Qi4 Qar Q4F.
Import QdM QaY8.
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
Import QaA QgD QbR Qas QT QU QU9 QaoK QbC Qan Qaj QQ Qa6 QsQ QDw Qab Qai QfU Qarl QJ QaW Qac QaPw Qcww Qaa QN QG QAg Qaz Qa8f QcC Qsw.
Import QbHz Qc6Z.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).

 
Theorem Yi4J input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YF<=w2n bs ->Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
reached body sys YaF dispatch ->reached YaF dispatch Yjb warmed ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,dispatch))) ->lower<=clock fin ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=Yag base key stop in
Ysl bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
w2n bs<=w2n key ->Yau warmed ->evaluate(Yjb,warmed)=(None,fin) ->
exists post last,reached Yjb warmed YnU post /\
evaluate(YnU,post)=(None,last) /\Yl fin=Yl last /\clock fin=clock last /\
Ysl bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post /\
Yau post /\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjb warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YA4 _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrT key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaN _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(YDc bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(YhfM input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active(Yn _ _ _ _ _ _ At Entry)))as Hit.
destruct(YDr input ctxt s0 k out ext ex D Out Hit)as(owner & nib & B & Nib & Above).
destruct Before as(Tables & Before).
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
rewrite Bs in B;injection B as <-.
assert(Area:exists b len,owns b len /\w2n b<=w2n key /\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(Ydzu ex bs pl rows n bo arr tx log buf msg fence first owns key
(fun b len Own=>or_introl(Cover b len Own))Tables Area)as Layout.
pose proof(YcTs input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P
(Yb8 warmed ex eq_refl Links)Call Cut)as Kept.
pose proof(YcTt input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P
(Yb8 warmed ex eq_refl Links)Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YPX _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P
Clear(YdM sys warmed ex bs tx eq_refl Seed)
(proj1(Yb8 warmed ex eq_refl Links bs tx Bs Ts))Call Cut). }
exact(YdM warmed ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))bs tx eq_refl
(Ycb warmed ex ef bs tx
(YdM warmed warmed ex bs tx eq_refl(Yja warmed bs tx))Snap)). }
2:{ exact(Yb8 ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Kept). }
exact(YDc bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End QdGu.

Module Qccn.
Import QdM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbX QaA QgD QbR Qas QY QT Qb1 Qkj QU QYN Qau QbC Qan Qap Qaj QaI QQ Qa6 Qab Qai Qbq Qjn QfU Q4B QJ QaW Qac Qcwv QbHz Qcwx QcP Qaa QN QG Qaz QaO6 QcC Qsw.
Import QclK QdGu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

 
Theorem Yi6H input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n YF<=w2n bs ->Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
reached body sys YaF dispatch ->reached YaF dispatch YvJ post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(YaF,dispatch))) ->lower<=clock ended ->
YG child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
Yj dispatch child 112=Word msg ->
evaluate(YaF,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
Ya post(strlit "msg")msg ->Yc8 post child msg ->
YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
YfN post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
Yaj post msg 152 first ->YaR post bs tx msg fence first base ->Yau post ->
evaluate(YvJ,post)=(Ydq false rv,resumed) ->
Yau ended /\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Md);apply(Yca dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(Ydzm post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base
CoverBase(path_mapped _ _ _ _ Md Post)Name Fr Handle Group BoundPost First TablesPost Live TailPost)
as(gate & last & Gate & Exit & Guard & Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaN _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached YaF dispatch Yfn s ->
YaR s bs tx msg fence first base ->
YfN s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yfn,s)=(Some(panSem.Return rv),last) ->
Yau s ->target_step sys post s bs tx arr ->Yau ended /\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(Ydzo dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)
as(_ & _ & Kept & Step & Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr(eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap(target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(Yb8 last ended(eq_trans Return Exit)Kept). }
destruct Cases as[((At & Eval) & WarmGate & Catalog & L & SkipSnap & SkipKeep)|
(end_arm & key & stop & warmed & fin & Warmed & WarmRun & ArmFrame & Address & Al & Low & Room & WarmTables & Before & Good & WarmSnap & WarmKeep & AfterArm & Eval)].
- exact(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval L(target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(Yn _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaN _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(Yi4J input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room Low Good WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & Links & ExtSnap).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yag base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YdzD dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables & AfterCatalog & Held & ResultSnap & ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame
(target_step_trans sys post warmed tail bs tx arr(target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep)
(target_step_trans sys warmed done_ tail bs tx arr ExtSnap
(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(Yb8 tail end_arm Frame Held)|exact EndSnap].
+ change(YaR(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YzY tail bs tx msg fence first owns base Cover AfterTables).
+ exact(Yzl tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End Qccn.

Module QAr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.

Open Scope N_scope.

Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.

Import QlK QkT Qqp.
Import QkG Qdd.
Import Q2O.
 
Definition Yig {F}(start:state 64 F)(cut:N):=
forall x en r fin ev rec msg,
cut<=clock x ->reached QG.entry_call start Ycq x ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
Ypc x ev rec ->YG ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->YasC r ->cut<=clock fin ->
Yj en ev 112=Word msg ->~YiL en msg ->
Yhjj en.

Lemma Y2t {F}(start:state 64 F)low high:low<=high ->Yig start low ->Yig start high.
Proof.
intros Le Sites x en r fin ev rec msg Cut Origin Site Frame Root Fr Floor Gap Run End Time Ptr Busy.
exact(Sites x en r fin ev rec msg ltac:(lia)Origin Site Frame Root Fr Floor Gap Run End ltac:(lia)Ptr Busy).
Qed.
End QAr.

Module Qcco.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QZ QDD QaLj QyY QaR QbB QaQ Qah QiP Qai QdE QmN QY QfD QJ Qaf QG Qag QQ QN QT Qab Qft QbD Qad QaF Qae Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qbh8 Qfc QdH QaN QaE Qce QpM.
Import Qbdp QA5.
Import Qa6W QbeC.
Import Qaa Qa9D Qe6 QblR QaoD Qbcc Q5T Qb1 Qbq QQ8 Qbl Qbg Qm9 Qes Qfn QKu Q6t QrW Qa3 Qao QaLj.

Theorem YgF1 input ctxt s0 k prep depth entry lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YcZ2 start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep YaX depth ->Yx depth=Yx prep ->reached YaX depth Ycy entry ->
Yc4z entry.
Proof.
intros D start U P Cases At Time Step Same Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At Step)as Depth;pose proof(path_mapped _ _ _ _ M Depth)as Md.
destruct(Yc2n start prep(proj1 M)At)as(o & ls & rt & ev & t & arg & Ro & Enter & Run & Eq & _).
assert(T:lower<=clock t)by(now rewrite Eq in Time).
destruct(Y1z input ctxt s0 k o ls rt t ev lower D U P Ro Enter Run T)as(_ & Fr & Ev & _).
assert(Active:YD prep ev)by(rewrite Eq;exact Ev).
destruct(Ya5i input ctxt s0 k prep ev lower D U P At Time Active)as(msg & Message & _).
assert(ActiveDepth:YD depth ev)by(unfold YD;rewrite(f_equal snd Same:globals depth=globals prep);exact Active).
assert(Link:Yj depth ev 112=panSem.Word msg)by(unfold Yj;rewrite(f_equal fst Same:memory depth=memory prep);exact Message).
assert(Cells:YdJ ev)by(apply YkS;rewrite <-(proj2 Md);apply(Yca depth ev _ Md Fr);[lia|reflexivity|lia|reflexivity]).
destruct(YbFs depth entry ev msg Md ActiveDepth Cells Link Visit)as(te & cnt & Env & Count & Pos).
pose proof(YeSK input ctxt s0 k prep depth lower ev msg te cnt D U P Cases At Time Same ActiveDepth Link Env Count Pos)as Words.
pose proof(Yen2 depth entry ev msg Md ActiveDepth(Yca depth ev 112 Md Fr ltac:(lia)eq_refl)Link Visit Words)as Seed.
exact(Yga2 input ctxt s0 k entry D(Yn _ _ _ _ _ _ Depth Visit)Seed).
Qed.
End Qcco.

Module QbZf.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbC2 QbOp QbC3 Qacp QKu Qb3e QbOu Q6t QrW Qbly QaDz QbXL QaA Qf8 Qas QaR QG Qaf QJ Qa3 Qcr QT QN QU QdP Qaz Qao.
Open Scope N_scope.

 
Definition YeW2 {F}(en:state 64 F):=forall gate g u,
lreach Ycy en Yjc gate ->reached Yjc gate(bodyof g)u ->
(In g Yauq \/ g=strlit "get_code") ->
exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,
Ya gate(strlit "written")written /\Ya gate(strlit "set_for")second /\
YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\
(g=strlit "get_code" ->forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).

Lemma YkwN {F}(en:state 64 F):
code en=Yi ->YeW2 en ->Yf2Z en /\Yd7C en /\YcLD en.
Proof.
intros C Cats.
split.
- intros gate w d Pre Order W D;split.
+ intros g u I At.
destruct(Cats gate g u Pre At(or_introl I))as(w' & d' & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & W' & D' & Layout & _).
unfold Ya in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as <-;injection D' as <-.
eapply YjqK;exact Layout.
+ intros u hp a b At Ptr Pair.
rewrite <-YcRT in At.
destruct(Cats gate(strlit "get_code")u Pre At(or_intror eq_refl))as(w' & d' & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & W' & D' & Layout & Regions).
unfold Ya in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as <-;injection D' as <-.
eapply YjqO;[exact Layout|exact(Regions eq_refl)|exact Ptr|exact Pair].
- split.
+ intros g u I At.
destruct(YfNy en u _ C At(or_introl(ex_intro _ g(conj I eq_refl))))as(gate & Pre & Sub).
destruct(Cats gate g u Pre Sub(or_introl I))as(w & d & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & _ & _ & Layout & _).
destruct Layout as(h & a & b & X & _ & _ & _ & _ & _ & _ & _ & Scan & _).
exists bs,tx,msg,fence,first,owns;exact(proj1 Scan).
+ intros u At;destruct(YfNy en u _ C At(or_intror eq_refl))as(gate & Pre & Sub).
rewrite <-YcRT in Sub.
destruct(Cats gate(strlit "get_code")u Pre Sub(or_intror eq_refl))as(w & d & bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & packet & stop & msg & fence & first & owns & _ & _ & Layout & Regions).
destruct Layout as(h & a & b & X & _ & _ & _ & _ & _ & _ & _ & Scan & _).
exists bs,tx,msg,fence,first,owns,64;split;[exact(proj1 Scan)|split;[apply(Regions eq_refl);left;apply active_key_region|lia]].
Qed.

Import Qbzt QbXN QbJS Qao1 QaWR QaD Qes Qbt3 Qb28 Qaur Qaj QQ Qaa.
Import finite_map.
End QbZf.

Module Qbct.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.

Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.
Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qay6 Qaur QanF QEc Qcd QNi QY QcV.
Import Qcih QaEX QbB Qch QaU QbU QfT Qak Qk2 Qe0 Qbh5 QlZ QlG QcT QaG Qc5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QZ QDD QaLj QyY QaR QbB QaQ Qah QiP Qai QdE QmN QY QfD QJ Qaf QG Qag QQ QN QT Qab Qft QbD Qad QaF Qae Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qbh8 Qfc QdH QaN QaE Qce QpM.

Import Qa6W.
Import Qa9D QblR QaoD Qbcc Q5T Qb1 Qbq QQ8 Qbl Qbg Qm9 Qfn QrW Qa3 Qao QaLj.

Import Qau QvR Qdy Qa7c QvS QbeC QAf Qbdp Qdb Qf0 Qa8 QaZ QA5.
Import Qcco QbC3 Qacp Qbly QaDz QaWR QaD Qes QbC2 Qaa Qcr QNW QaA Qas.

Import QT9 QbZf Qe6 QbGy QbGz QbOp QbJS Qao1 QKu Q6t.
Local Opaque evaluate Yi guestAst.
 
Definition Ylyv {F}(lower:N):YbuR F:=
fun s written claim=>lower<=clock s ->YeAK s written ->claim.


 
 
Definition Yhh0 {F}(lower:N)(en:state 64 F):=forall gate g u,
lreach Ycy en Yjc gate ->reached Yjc gate(bodyof g)u ->lower<=clock u ->
(In g Yauq \/g=strlit "get_code") ->
exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,
Ya gate(strlit "written")written /\Ya gate(strlit "set_for")second /\
YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\
(g=strlit "get_code" ->forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).
Definition Yfek {F}(lower:N)(en:state 64 F):=forall site u xs b ls rt,
reached Ycy en site u ->YJ site(strlit "warm_address")xs ->
QJ.entry_call u(strlit "warm_address")xs b ls rt ->
let e:=set_locals ls(dec_clock u)in lower<=clock e ->
exists hp child warm,Yo e hp /\w2n hp<=w2n Yy /\
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) /\Yj e child 168=Word(Yv warm) /\
Ybb e hp warm /\
(forall gate written second a d,lreach Ycy en Yjc gate ->lreach Yjc gate site u ->
Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
YdC u hp(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->
forall row,List.In row[auth_row written a;auth_row second d] ->Yat(YV row)warm).






 
End Qbct.

Module QcLX.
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
Import list.
Import pan_commonProps.
Import words.
Import alignment.
Import lemmas.
Import QahX Qao0 QSP QaiG Qap1 QrW QamL Q3u QlZ QdP QG Qafy Qd9 QCz QDK QX5 Qau Qaj Qav Qaog Qauq Qcw QaoD QasU Qh6 Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qbr Qbg QbL Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QbV QXc Qqw Qaur Qdq QiM Q6G QasV QagN QasM Qao1 QaGb Qayy Qajc Qvc Qj6 Qom Qwt QaNp Qjb QbY Qjr Qpq Qjv Qaz Qb7 Qck QeC Qan Qem QbX QeU QhA Qcb QlC QhW Qbn Qd2 QjG Qeb Qb5 Qmu QjS QeB Qv9 Qjo QzM QkQ QLj QaL QbM QiI QdJ Qbf Qc4 Qbb Qcq QlH QdU QhX Q81 Qac2 QBS QRV Qaah Qic QabZ QDp QCT Qie QrE QcsK QaLh Qzv QEc QcV Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QQ QNi QgM Qcd QbI QaV QVI QT Qmy QhU QmD Qag QlG QN Qk2 Qaf QarM Qbm Qa9 QaI QaO QaT Qaqq Qm7 Qpp QtS Qcr QYx QbO QcA QiB QaN Qcu Qao QfC Qf1 Qdw Qax Qbi Qf9 Qis Qa3 Qab Qaa QJ QIr QcU QcT Qge QaD Qas QZ QW1 QaA QY Qbe QbC Qdp QaR QaCk Qbo QaS9 QdI QaYK Q58 QaPd Q2p QaS QqG QIP QTq QWm QZB Q83 QaG Qe0 Qar QbW QaVg QaRP Q6t Qac QaDz QaTa QaXT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation publish:=(Yh guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Local Abbreviation Yrq:=(Yh guestFn_set_code).
Definition YdPX {F}(s:state 64 F)(dst:word 64):=
exists hp row,Yo s hp /\Yv row=dst /\Yay s hp row.
Lemma YkxO {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:
YZ s bs tx msg fence first owns ->Yo s h ->Yo t top ->
w2n h<=w2n top ->owns log YH ->List.In spec tx_rows ->
Yj s tx(record_offset spec)=Word dst ->YdPX s dst ->
memaddrs t=memaddrs s ->be t=be s ->YwP s t h log ->
YaLk t spec dst.
Proof.
intros(hp & os & fs & ws & Hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _)H T Span Own Member Field(h1 & row & H1 & Addr1 & Rdy)Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as <-.
pose proof(eq_trans(eq_sym Hp)H1)as Equal;injection Equal as <-.
destruct(Ybg s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq & Apart).
assert(q=row)by(apply(Ya6 s hp hp q row Rq(YaO s hp row Rdy));congruence).
subst q.
assert(After:Yay t top row).
{ apply(ready_frame s t hp top row Rdy Span Dom Byte).
intros b len a Seg[Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base & Width & Wide & Live).
pose proof(Ycu _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold YS in Far;lia. }
right;intros p item Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as <-.
assert(item=row)by(apply(Ya6 t top top item row Item(YaO t top row After));congruence).
subst item;exact After.
Qed.
Theorem YkEl {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped s ->(forall b len,base b len ->owns b len) ->Ybt s log ->YbH bs tx log bo arr floor ->
List.In spec tx_rows ->record_offset spec<=64 ->Yj s tx(record_offset spec)=Word dst ->
YdPX s dst ->Yb5(record_key_size spec)owns key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reg s ->
evaluate(publish,s)=(Some(panSem.Return rv),t) ->
reg t /\forall b len a,owns b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a.
Proof.
intros base reg Ms Base(J & Cap) (Before & Bo & Arr & Tx & Floor)Member Off Slot Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(YWF publish s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value(reached_root _ _)Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log YH)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YbIM s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Jown Nm Dom Byte Write)as Ren.
assert(Strong:YaLk en spec dst).
{ exact(YkxO s en bs tx msg fence first owns h top spec dst log(proj1 R)Ptr Top(proj1 Span)
Jown Member Slot Ready Dom Byte Write). }
assert(Field:Yj en tx(record_offset spec)=Word dst).
{ rewrite <-Slot;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(YeZb false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base(path_mapped _ _ _ _ Ms Visit)Ren Member Strong Field(proj1 Query)(proj2 Query)T K V Exec)as(_ & RF & Cells).
split;[exact(YfV fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(Yl t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
Definition Yc4k {F}(en:state 64 F)written second tx dst key:=
forall hp a d,Yo en hp ->YdC en hp(Yr7 Yl3 written)[auth_row written a;auth_row second d] ->
exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,
Ybr en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
YdPX en dst /\Yb5 32 owns key /\
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
Ybt en log /\YbH bs tx log bo arr floor /\w2n log+YH<=w2n written /\
forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,
YV row c k ->exists b len,owns b len /\w2n b<=w2n c /\w2n c+k<=w2n b+len.

Theorem YkxY {F}(en t:state 64 F)written second tx tab key val rv:
mapped en ->w2n written<=w2n second ->
Yh0 en written second ->Yc4k en written second tx tab key ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")val ->
Yj en tx 48=Word tab ->evaluate(publish,en)=(Some(panSem.Return rv),t) ->Yh0 t written second.
Proof.
intros M Order(hp & a & d & H & A & Cap & Group)Reg Tab Key Val Slot Run.
destruct(Reg hp a d H Group)as(bs & pl & rows & n & bo & arr & log & buf & ws & dir & floor & msg & fence & first
& packet & stop & owns & R & Linked & Owned & Included & Names & Bounds & Before & Cover).
destruct(YkEl en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns code_row tab key val rv
M Included Names Bounds ltac:(unfold tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot
Linked Owned Tab Key Val R Run)as((Final & _) & Keep).
destruct publish_frontier_checks as(Mark & Pure & No).
destruct Final as(top & os & fs & ws0 & Ptr & Al & Max & _).
assert(Init:YaG(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(YWE _ _ _ _ _(proj1 M)Mark Pure No Init Run Logic.I)as(h & P & Size).
unfold Yo in Ptr;rewrite Ptr in P;injection P as <-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);apply(YwA en t hp top _ _ Group(proj1 Size)D B).
intros row c k cell I Seg In;destruct(Cover row I c k Seg)as(b & len & O & L & U).
apply(Keep b len cell O);destruct In as(Lo & Hi).
- unfold YA;lia.
- pose proof(proj1(Yc1 en hp row c k(proj1(proj1 Group row I))Seg))as Low.
destruct I as[<-|[<-|[]]];cbn[auth_row Yv]in Low;lia.
Qed.
Theorem YkxD {F}(en t:state 64 F)written second tx ptr n hash rv:
mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
Ya en(strlit "h")hash ->Ya en(strlit "code")ptr ->Ya en(strlit "code_len")n ->
(forall x tab,reached YiA en publish x ->Ya x(strlit "key")hash ->Yj x tx 48=Word tab ->
Yc4k x written second tx tab hash) ->
(forall x,reached YiA en(Yh guestFn_get_account)x ->
Ya7D(Yh guestFn_get_account)x written second) ->
(forall x,reached YiA en(Yh guestFn_modify_state_commit)x ->Ybpr x written second) ->
Yh0 en written second ->evaluate(YiA,en)=(Some(panSem.Return rv),t) ->
Yh0 t written second.
Proof.
intros M Base Order Ts Hash Code Len Pub Get Commit Pair Run.
refine(Yb6p en(fun v=>Yh0 v written second)tx ptr n hash M _ _ _ _ _ t rv Ts Hash Code Len Run Pair).
- intros x y E;change(Yh0(Yl x)written second ->Yh0(Yl y)written second);now rewrite E.
- intros x(h & a & d & H & A & Cap & _);eauto.
- intros x y h top _ Fr _ Live.
exact(Yvn x y written second h top Live(table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr)
(table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr)
(table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi)Order).
- intros x y v tab desc Visit Tab K V Slot Live Ev.
exact(YkxY x y written second tx tab hash desc v(path_mapped _ _ _ _ M Visit)Order Live
(Pub x tab Visit K Slot)Tab K V Slot Ev).
- intros b x y v[->| ->]Visit _ Live Ev.
+ exact(YgVU x y written second v(path_mapped _ _ _ _ M Visit)
(eq_trans(YOq _ _ _ _ Visit)Base)Order Live(Get x Visit)Ev).
+ exact(YfFN x y written second v(path_mapped _ _ _ _ M Visit)Order Live(Commit x Visit)Ev).
Qed.
Theorem Ykx1 {F}(start en t:state 64 F)written second tx ptr n r:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yrq en ->
w2n YF<=w2n written ->w2n written<=w2n second ->
FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Ya en(strlit "code")ptr ->Ya en(strlit "code_len")n ->
(forall u x tab hash,reached Yrq en YiA u ->Ya u(strlit "h")hash ->reached YiA u(Yh guestFn_jset)x ->Ya x(strlit "key")hash ->
Yj x tx 48=Word tab ->Yc4k x written second tx tab hash) ->
(forall x,reached Yrq en(Yh guestFn_get_account)x ->Ya7D(Yh guestFn_get_account)x written second) ->
(forall x,reached Yrq en(Yh guestFn_modify_state_commit)x ->Ybpr x written second) ->
Yh0 en written second ->evaluate(Yrq,en)=(r,t) ->Yaf r ->Yh0 t written second.
Proof.
intros M Base Visit Low Order Ts Code Len Pub Get Commit Pair Run Good.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof Pair as(hp & a & d & H & A & Cap & G).
destruct(YdMb en t hp n _ _ _ rv Me H Cap Len(Yabk start en M Base Visit)Run)
as(u & fin & At & Hash & Narg & Names & Ptr & Room & Keys & Dom & Byte & Mem & Rest & Back).
assert(Live:Yh0 u written second).
{ refine(Yvn en u written second hp _ Pair H Ptr(Ymq _ _)ltac:(lia)Dom Byte _ Order).
intros c L U;apply Mem;lia. }
change(Yh0(Yl t)written second);rewrite Back.
refine(YkxD u fin written second tx ptr n hp rv(path_mapped _ _ _ _ Me At)
(eq_trans(YOq _ _ _ _(Yn _ _ _ _ _ _ Visit At))Base)Order _ Hash _ Narg _ _ _ Live Rest).
+ rewrite Keys;[exact Ts|cbn;tauto].
+ unfold Ya;rewrite Names by discriminate;exact Code.
+ intros x tab V K Slot;exact(Pub u x tab hp At Hash V K Slot).
+ intros x V;exact(Get _(Yn _ _ _ _ _ _ At V)).
+ intros x V;exact(Commit _(Yn _ _ _ _ _ _ At V)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YamM(strlit "EvmErr")err(Yrq,en)t Run)as(label & ex & v & At & -> & _).
pose proof(YaT _ _(proj1 code_avoids_evm)Yrq en _ _(proj1 Me)(proj2 code_avoids_evm)At)as Bad;discriminate Bad.
Qed.
End QcLX.

Module QaXb.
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
Import words.
Import QahX Qao0 QSP QaiG Qap1 QbI QamL Q3u QDi Qbe QdP Qafy Qd9 Qax Qbi QCz QDK QX5 Qav Qaog Qauq Qzv Qcw QasU Qiu Qbx Qar Qaq Qh6 Qa4 Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qac Qbr QbL Qbw Qat7 Qqv QAV Qdk QbV QXc Qqw Qay6 Qaur QanF QEc Qcd QNi QcV Qcih QaEX Qch QaU QbU QfT Qak Qk2 Qe0 Qbh5 QlZ QlG QcT QaG Qc5 QZ QDD QyY QaR QbB QaQ Qah QiP Qai QdE QmN QY QfD QJ Qaf QG Qag QQ QN QT Qab Qft QbD Qad QaF Qae Qaj QU Qbh8 Qfc QdH QaN QaE Qce QpM Qa6W Qa9D QblR QaoD Qbcc Q5T Qb1 Qbq QQ8 Qbl Qbg Qm9 Qfn QrW Qa3 Qao QaLj Qau QvR Qdy Qa7c QvS QbeC QAf Qbdp Qdb Qf0 Qa8 QaZ QA5 Qcco QbC3 Qacp Qbly QaDz QaWR QaD Qes QbC2 Qaa Qcr QNW QaA Qas QT9 QbZf Qe6 QbJS Qao1 QKu Q6t QbGy QbOp QbGz QaRP QaTa QIP Qbct QcLX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Definition YkxZ {F}(guard:YbuR F)(query:YcwX F)root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "set_code")xs b ls rt ->
let e:=set_locals ls(dec_clock u)in
exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
(forall v x tab hash,reached b e YiA v ->Ya v(strlit "h")hash ->
reached YiA v(Yh guestFn_jset)x ->Ya x(strlit "key")hash ->
Yj x tx 48=Word tab ->guard x written(Yc4k x written second tx tab hash)) /\
(forall x,reached b e(Yh guestFn_get_account)x ->query(Yh guestFn_get_account)x written second) /\
(forall x,reached b e(Yh guestFn_modify_state_commit)x ->guard x written(Ybpr x written second)).

Definition YbNh {F}(guard:YbuR F)(lookup:Yglv F)(query:YcwX F)(en:state 64 F):=forall gate written second,
lreach Ycy en Yjc gate ->w2n written+88<=w2n second ->
Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
forall site f xs,Ya2d f=true ->Yps f=false ->YJ site f xs ->
f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code")then lookup Yjc gate site xs written second
else if bool_decide(f=strlit "htab_set")then True
else if bool_decide(f=strlit "recover_authority")then True
else if account_query f then Yd7J query Yjc gate site f xs written second
else if bool_decide(f=strlit "increment_nonce")then Ygsm guard query Yjc gate site xs written second
else YkxZ guard query Yjc gate site xs written second.

Definition YdPT {F}:=YbNh(@YeKC F)
(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True).
Definition YeXn {F}(lower:N):=YbNh(@Ylyv F lower)
(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True).
Definition YdPW {F}(lower:N)(entry:state 64 F):=Yhh0 lower entry /\YeXn lower entry /\
(forall u,reached Ycy entry(YJU false)u ->lower<=clock u ->exists bs tx msg fence first owns log,YZ u bs tx msg fence first owns /\
owns log YH /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall u,reached Ycy entry(Yh guestFn_destroy_storage)u ->lower<=clock u ->Y02 u) /\Yfek lower entry.
Definition Ybjl {F}(start:state 64 F)lower:=forall prep depth entry,
reached QG.entry_call start preparation prep ->reached preparation prep YaX depth ->
Yx depth=Yx prep ->reached YaX depth Ycy entry ->YdPW lower entry.
Lemma Ykx7 {F}(g h:YbuR F)(en:state 64 F):(forall s w c,g s w c ->h s w c) ->
YbNh g(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True)en ->YbNh h(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True)en.
Proof.
intros Map Old gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
destruct(bool_decide(f=strlit "get_code"));[exact Old|].
destruct(bool_decide(f=strlit "htab_set"));[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"));[exact Old|].
destruct(account_query f);[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce")).
- intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q & C);split;[exact Q|].
intros x X;exact(Map x written _(C x X)).
- intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx & Ts & J & Q & C).
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
+ intros v x tab hash V H X K T;exact(Map x written _(J v x tab hash V H X K T)).
+ intros x X;exact(Map x written _(C x X)).
Qed.
 
Theorem YgOl {F}(entry:state 64 F):YdPW 0 entry ->
YeW2 entry /\YdPT entry /\
(forall u,reached Ycy entry(YJU false)u ->exists bs tx msg fence first owns log,YZ u bs tx msg fence first owns /\
owns log YH /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall u,reached Ycy entry(Yh guestFn_destroy_storage)u ->Y02 u) /\YaSF entry.
Proof.
intros(R & G & J & Dt & Wm);split;[|split;[|split;[|split]]].
- intros gate g u A B C;exact(R gate g u A B(N.le_0_l _)C).
- refine(Ykx7 _ _ entry _ G);intros s w c Old;exact(Old(N.le_0_l _)).
- intros u At;exact(J u At(N.le_0_l _)).
- intros u At;exact(Dt u At(N.le_0_l _)).
- intros site u xs b ls rt At Here Enter;exact(Wm site u xs b ls rt At Here Enter(N.le_0_l _)).
Qed.
End QaXb.

Module Qc60.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Q6G QasV QagN QasM Qao1.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS.
Import QaDz.
Local Opaque arithmetic_reader arithmetic_read_only YeM bodyof Yi guestAst.

Import QVI QbOn Qagx QbGx QbOo.

Import QbSV QbSW Qagk QakU QbSX QbGw Qs1 QbK QvL Qaw.

Import QXd QLQ Qcij.

Import Qb3c Qpp QtS.
Definition prefix_accounts:=map strlit["account_exists";"get_pre_state_account"].
Example prefix_accounts_checked:forallb(fun f=>account_query f &&YeM Yk6(query_check 5)(bodyof f))prefix_accounts=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Ykdn {F}(start parent gate x z:state 64 F)written second tab q f xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->
lreach Ycy parent Yjc gate ->Ya gate(strlit "written")written ->w2n written<=w2n second ->
(tab=written \/tab=second) ->List.In f prefix_accounts ->lreach Yjc gate q x ->YJ q f xs ->
QJ.entry_call x f xs b ls rt ->Yh0 x written second ->
evaluate(b,set_locals ls(dec_clock x))=(o,z) ->Yaf o ->
(forall k,List.In k YyV ->Yhq start k) ->
(forall v,reached Ycy parent Yvd v ->Y7 v) ->YcXd gate written second ->
Yh0 z written second /\Ywy z tab=Ywy x tab.
Proof.
intros M Base Root Pre W Order Which Member At Here Ent Pair E Good Cs Arena Inputs.
pose proof(proj1(forallb_forall _ _)prefix_accounts_checked f Member)as Checks;apply andb_true_iff in Checks as(Q & Checked).
pose proof(Yac _ _ _ _ At)as P.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Pre)P))as ToX.
pose proof(entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ ToX)Ent)as Id.
pose proof(YQa _ _ _ _ _ _ _ _ _ P Here Ent _ _(reached_root _ _))as V.
pose proof(YcwY start parent gate _ written second f b M Base Root Cs Arena Pre W V Q Id(Inputs q f xs x b ls rt At Q Here Ent))as Layout.
rewrite <-Id in Checked.
exact(YeUU _(set_locals ls(dec_clock x))z written second tab 5 o(path_mapped _ _ _ _ M ToX)
(eq_trans(YOq _ _ _ _ ToX)Base)Order Which Checked Layout
(YWj x _ written second Order eq_refl eq_refl eq_refl Pair)E Good).
Qed.

Theorem Ykdz {F}(gate x z:state 64 F)written second q xs b ls rt o:
mapped gate ->lreach Yjc gate q x ->w2n written<=w2n second ->
Ycxl Yjc gate q xs written second ->Yh0 x written second ->
QJ.entry_call x(strlit "get_code")xs b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,z) ->Yaf o ->
Yh0 z written second /\Ywy z second=Ywy x second.
Proof.
intros M Path Order Catalog Pair Ent E Good.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Path))as Mx.
pose proof(entry_body _ _ _ _ _ _(proj1 Mx)Ent)as Id;rewrite YcRT in Id;subst b.
set(call:=set_locals ls(dec_clock x))in *.
destruct o as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct Pair as(hp & a & d & H & A & Cap & G).
assert(Ge:YdC call hp(Yr7 Yl3 written)[auth_row written a;auth_row second d]).
{ apply(YwA x call hp hp _ _ G ltac:(lia)eq_refl eq_refl);reflexivity. }
destruct(Yeit call z hp written second a d rv Mx Order H A Cap Ge(Catalog x _ ls rt Path Ent hp a d H G)E)
as(top & Pt & Al & Size & New);split;[exists top,a,d;auto|].
exact(YcQJ x z hp top _(proj1(proj1 G _(or_intror(or_introl eq_refl))))(proj1(proj1 New _(or_intror(or_introl eq_refl))))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct Ent as(vs & _ & L & _);rewrite(proj1 Mx)in L;exfalso.
exact(Yhw(strlit "get_code")ltac:(vm_compute;reflexivity)_ _ _ _ L call z err(proj1 Mx)E).
Qed.
End Qc60.

Module QcLY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Q6G QasV QagN QasM Qao1.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS.
Import QaDz.
Local Opaque arithmetic_reader arithmetic_read_only YeM bodyof Yi guestAst.

Import QVI QbOn Qagx QbGx QbOo.

Import QbSV QbSW Qagk QakU QbSX QbGw Qs1 QbK QvL Qaw.

Import QXd QLQ Qcij.

Import Qb3c Qajs QlG Qbh5 Q93 Ql1 Qaty.

Import Qc60.
Example valid_insert_sites:allcalls(strlit "htab_set")YiC=
[YckM(strlit "written");YckM(strlit "set_for")].
Proof. vm_compute;reflexivity. Qed.

Theorem Ykhu {F}(start parent gate chosen x t:state 64 F)ev written second key q xs b ls rt o:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach Ycy parent Yjc gate ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
lreach Yjc gate YiC chosen ->w2n written+88<=w2n second ->
Yh0 chosen written second ->Ywy chosen written<=w2n key ->Ya chosen(strlit "authority")key ->
lreach YiC chosen q x ->Ybgc(strlit "set_for")q=false ->YJ q(strlit "htab_set")xs ->
QJ.entry_call x(strlit "htab_set")xs b ls rt ->Yh0 x written second ->
evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yaf o ->
(forall k,List.In k YyV ->Yhq start k) ->
(forall v,reached Ycy parent Yvd v ->Y7 v) ->YcXd gate written second ->
Yh0 t written second /\Ywy t second=Ywy x second.
Proof.
intros M Base Root Ev EvLo EvHi Pre W S Body Order Pair Bound Kc Path Off Here Ent Rows E Good Cs Arena Inputs.
pose proof(Yfo _ _ _ _ _ _ Path Here)as In;rewrite valid_insert_sites in In.
assert(Args:xs=YckM(strlit "written")).
{ destruct In as[<-|[<-|[]]];[reflexivity|]. destruct q;try contradiction;destruct Here as[-> ->];discriminate Off. }
subst xs.
assert(Mark:Ybgc(strlit "written")q=true)by(destruct q;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(Yqt _ _ _ _ _ _ Body Path)as Full.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Pre))as Gate.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Full)))as C.
destruct(Ydi x _ _ b ls rt _ _ _ 0%nat _ _ C Ent YbfU eq_refl eq_refl)as(tab & _ & Read & Tab).
change(Ya x(strlit "written")tab)in Read.
unfold Ya in Read;rewrite(YiQ _ _ _ _ _(proj1(proj2 pair_local_scope))Full),W in Read;injection Read as <-.
destruct selection_shapes as(_ & _ & _ & _ & _ & _ & _ & Stable).
assert(Kx:Ya x(strlit "authority")key)by(unfold Ya;rewrite(YiQ _ _ _ _ _ Stable Path);exact Kc).
pose proof(proj2(Yhsy start parent gate chosen x ev written second q key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)
Pair Bound Path Mark Cs Arena(fun site args v bd loc sh At Call Enter=>Inputs site(strlit "account_exists")args v bd loc sh
(Yqt _ _ _ _ _ _ Body At)ltac:(vm_compute;reflexivity)Call Enter)))as End.
destruct(YfP3 start gate q _ written second M Base Gate Order W S Here x b ls rt o t Full Rows Ent E Good)
as(New & Keep).
- intros dst k T K;unfold Ya in T,Tab,K,Kx;rewrite Tab in T;rewrite Kx in K;injection T as <-;injection K as <-;exact End.
- split;[exact New|apply(Keep second(or_intror eq_refl));intro Bad;unfold Ya in Tab,Bad;rewrite Tab in Bad;injection Bad as Eq;rewrite Eq in Order;lia].
Qed.
End QcLY.

Module Qc61.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Q6G QasV QagN QasM Qao1.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS.
Import QaDz.
Local Opaque arithmetic_reader arithmetic_read_only YeM bodyof Yi guestAst.

Import QVI QbOn Qagx QbGx QbOo.

Import QbSV QbSW Qagk QakU QbSX QbGw Qs1 QbK QvL Qaw.
Example account_exists_end_quote:YeM Yk6(query_check 5)(Yh guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.


Import QcLY Qb3c Qc60.
Lemma Yk4z f:Ydjr f=true ->Yps f=false ->arithmetic_reader 8 f=false ->
List.In f prefix_accounts \/f=strlit "get_code" \/f=strlit "htab_set".
Proof.
intros Write Fee No;unfold Ydjr in Write;apply orb_true_iff in Write as[Left|Right].
- unfold YcIS in Left;apply existsb_exists in Left as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];first[solve[left;cbn;tauto]|solve[vm_compute in Fee,No;congruence]].
- apply existsb_exists in Right as(g & In & Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[solve[left;cbn;tauto]|solve[right;auto]|solve[vm_compute in No;congruence]].
Qed.
Theorem Yk4y {F}(start parent gate chosen u:state 64 F)ev written second site(key:word 64):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach Ycy parent Yjc gate ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
lreach Yjc gate YiC chosen ->w2n written+88<=w2n second ->
Yh0 chosen written second ->Ywy chosen written<=w2n key ->
Ywy chosen second<=w2n key ->Ya chosen(strlit "authority")key ->
lreach YiC chosen site u ->Ybgc(strlit "set_for")site=true ->
(forall k,List.In k YyV ->Yhq start k) ->
(forall v,reached Ycy parent Yvd v ->Y7 v) ->YcXd gate written second ->
(forall q xs,YJ q(strlit "get_code")xs ->Ycxl Yjc gate q xs written second) ->
Yh0 u written second /\Ywy u second<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W S Suffix Order Pair BoundW Bound Kc Site Hit Cs Arena Inputs Codes.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as Gate.
pose proof(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>Yh0 x written second /\Ywy x second<=w2n key).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte(Rows & End);split;[exact(YWj x y written second ltac:(lia)Data Dom Byte Rows)|].
assert(Keep:Ywy y second=Ywy x second).
{ apply YbT4;unfold Yj;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(YeIi YiC chosen P(Ybgc(strlit "set_for"))Yk6 Ydjr
Mc(fun x y _=>Same x y)_ _(proj2 authority_setter_prefixes)site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(Same x z(Ydf no_reads YgZ q Leaf x z o(YcV _ _ _ _(proj1 Mc)Path)E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path(Rows & End)Ent E Good.
pose proof(Yqt _ _ _ _ _ _ Suffix Path)as Full.
assert(Step:Yh0 z written second /\Ywy z second=Ywy x second).
{ destruct(Yps f)eqn:Fee.
- exact(YesS parent gate ev written second second q f xs(path_mapped _ _ _ _ M Root)Ev EvLo EvHi
Prefix ltac:(lia)(or_intror eq_refl)Fee x b ls rt o z Full Rows Ent E).
- destruct(arithmetic_reader 8 f)eqn:Read.
+ destruct Ent as(vs & _ & Look & _);pose proof(YcV _ _ _ _(proj1 Mc)Path)as C;rewrite C in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
pose proof(YbP 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z o C E)as Data.
split;[exact(YWj x z written second ltac:(lia)Data D B Rows)|].
apply YbT4;unfold Yj;now rewrite(f_equal fst Data:memory z=memory x).
+ destruct(Yk4z f Ok Fee Read)as[Account|[->| ->]].
* exact(Ykdn start parent gate x z written second second q f xs b ls rt o M Base Root Prefix W ltac:(lia)
(or_intror eq_refl)Account Full Here Ent Rows E Good Cs Arena Inputs).
* exact(Ykdz gate x z written second q xs b ls rt o(path_mapped _ _ _ _ M Gate)Full ltac:(lia)
(Codes q xs Here)Rows Ent E Good).
* exact(Ykhu start parent gate chosen x z ev written second key q xs b ls rt o M Base Root Ev EvLo EvHi
Prefix W S Suffix Order Pair BoundW Kc Path Off Here Ent Rows E Good Cs Arena Inputs). }
split;[exact(proj1 Step)|rewrite(proj2 Step);exact End].
Qed.
End Qc61.

Module QcLZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Q6G QasV QagN QasM Qao1.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS.
Import QaDz.
Local Opaque arithmetic_reader arithmetic_read_only YeM bodyof Yi guestAst.

Import QVI QbOn Qagx QbGx QbOo.

Import QbSV QbSW Qagk QakU QbSX QbGw Qs1 QbK QvL Qaw.

Import QLQ Q93.
Definition Y4W:=match Ygk with While _ body=>body|_=>Skip end.
Example before_selection_quote:
before_setter Yayo Yk6(arithmetic_reader 8)Y4W=true /\
Yayo YYI=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yk5M {F}(en before:state 64 F)written second:
mapped en ->w2n written<=w2n second ->Yh0 en written second ->
lreach Y4W en YYI before ->Yh0 before written second.
Proof.
intros M Order Init Path.
refine(YeIi Y4W en(fun v=>Yh0 v written second)
Yayo Yk6(arithmetic_reader 8)M(fun x y _=>YWj x y written second Order)
_ _(proj1 before_selection_quote)YYI before Init Path(proj2 before_selection_quote)).
- intros q Leaf x o z P Pair E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(YWj x z written second Order(Ydf no_reads YgZ q Leaf x z o
(YcV _ _ _ _(proj1 M)P)E)D B Pair).
- intros q f xs Off Read Here x b ls rt o z P Pair(vs & Args & Look & Tick)E Flow.
pose proof(YcV _ _ _ _(proj1 M)P)as C;rewrite C in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(YWj x z written second Order(YbP 8 f Read _ _ _ _ Look
(set_locals ls(dec_clock x))z o C E)D B Pair).
Qed.

Example iteration_setter_scope:
inside_mark YbsT Ybcg Y4W=true /\
List.filter YbsT(subs Y4W)=[Dec(strlit "authority")One(panLang.Const(n2w 0))YbCq].
Proof. vm_compute;split;reflexivity. Qed.

Theorem YjjJ {F}(en u:state 64 F)q args key written second:
mapped en ->w2n written<=w2n second ->Yh0 en written second ->
lreach Y4W en q u ->YJ q(strlit "htab_set")args ->Ya u(strlit "authority")key ->
exists before chosen,lreach Y4W en YYI before /\Yh0 before written second /\
Ya before(strlit "authority")(n2w 0) /\evaluate(YB0,before)=(None,chosen) /\
Ya chosen(strlit "authority")key /\key<>n2w 0 /\lreach YiC chosen q u.
Proof.
intros M Order Init Path Here K.
destruct(Yg3G Y4W en u q args key(proj1 iteration_setter_scope)(proj2 iteration_setter_scope)
Path Here K)as(before & chosen & Visit & Rest).
exists before,chosen;exact(conj Visit(conj(Yk5M en before written second M Order Init Visit)Rest)).
Qed.
End QcLZ.

Module Qc62.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Q6G QasV QagN QasM Qao1.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS.
Import QaDz.
Local Opaque arithmetic_reader arithmetic_read_only YeM bodyof Yi guestAst.

Import QVI QbOn Qagx QbGx QbOo.

Import QbSV QbSW Qagk QakU QbSX QbGw Qs1 QbK QvL Qaw.

Import QXd QLQ Qcij.

Import Qb3c Qajs QlG Qbh5 Q93 Ql1 Qaty.

Import Qc61.
Import QcLZ QcLY.
Theorem Ygdt {F}(start parent gate iter u:state 64 F)ev written second site xs b ls rt tab key:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy parent ->
FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
lreach Ycy parent Yjc gate ->YaSF parent ->Ya gate(strlit "written")written ->
Ya gate(strlit "set_for")second ->FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->
w2n written+88<=w2n second ->YJ site(strlit "htab_set")xs ->
lreach Yjc gate Y4W iter ->Yh0 iter written second ->
lreach Y4W iter site u ->(forall k,List.In k YyV ->Yhq start k) ->
(forall v,reached Ycy parent Yvd v ->Y7 v) ->YcXd gate written second ->
(forall q args,YJ q(strlit "get_code")args ->Ycxl Yjc gate q args written second) ->
QJ.entry_call u(strlit "htab_set")xs b ls rt ->Ya(set_locals ls(dec_clock u))(strlit "t")tab ->
Ya u(strlit "authority")key ->Ywy u tab<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Pre Warm W S Zero Order Here Iter Init Visit Cs Arena Queries Codes Ent Tab K.
pose proof(Yqt _ _ _ _ _ _ Iter Visit)as Path.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Iter)))as Mi.
destruct(YjjJ iter u site xs key written second Mi ltac:(lia)Init Visit Here K)
as(before & chosen & P & Seed & K0 & Test & Kc & NZ & Suffix).
destruct(YlGY _ gate before chosen key(Yqt _ _ _ _ _ _ Iter P)Test Kc NZ)as(Cond & Body).
assert(Bounds:forall local,local=written \/local=second ->
Yh0 chosen written second /\Ywy chosen local<=w2n key).
{ intros local Which;exact(YkEs start parent gate before chosen written second local key M Base Root Pre Warm W S Zero
Cond ltac:(lia)Which Seed K0 Test Kc NZ Cs Arena
(fun q args x bd loc sh V Call Enter=>Queries q(strlit "validate_authorization_checks")args x bd loc sh
(Yqt _ _ _ _ _ _ Cond V)ltac:(vm_compute;reflexivity)Call Enter)). }
destruct(Bounds written(or_introl eq_refl))as(Pair & Bw).
pose proof(Yfo _ _ _ _ _ _ Suffix Here)as Args;rewrite valid_insert_sites in Args.
destruct Args as[<-|[<-|[]]].
- assert(Dest:Ybgc(strlit "written")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Pre)(Yac _ _ _ _ Path)))as From.
destruct(Ydi u _ _ b ls rt _ _ _ 0%nat _ _(YN _ _(proj1 M)_ _ From)Ent YbfU eq_refl eq_refl)
as(dst & _ & Read & Arg).
unfold Ya in Arg,Tab;rewrite Tab in Arg;injection Arg as <-.
change(Ya u(strlit "written")tab)in Read.
unfold Ya in Read;rewrite(YiQ _ _ _ _ _(proj1(proj2 pair_local_scope))Path),W in Read;injection Read as <-.
exact(proj2(Yhsy start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)
Pair Bw Suffix Dest Cs Arena(fun q args x b ls rt Path Call Ent=>Queries q(strlit "account_exists")args x b ls rt
(Yqt _ _ _ _ _ _ Body Path)ltac:(vm_compute;reflexivity)Call Ent))).
- assert(Dest:Ybgc(strlit "set_for")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Pre)(Yac _ _ _ _ Path)))as From.
destruct(Ydi u _ _ b ls rt _ _ _ 0%nat _ _(YN _ _(proj1 M)_ _ From)Ent YbfU eq_refl eq_refl)
as(dst & _ & Read & Arg).
unfold Ya in Arg,Tab;rewrite Tab in Arg;injection Arg as <-.
change(Ya u(strlit "set_for")tab)in Read.
unfold Ya in Read;rewrite(YiQ _ _ _ _ _(proj2(proj2 pair_local_scope))Path),S in Read;injection Read as <-.
exact(proj2(Yk4y start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W S Body Order Pair
Bw(proj2(Bounds second(or_intror eq_refl)))Kc Suffix Dest Cs Arena Queries Codes)).
Qed.
End Qc62.

Module QdGv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.

Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Qdq QiM Q6G QasV QagN QasM Qao1.
Import QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS.
Import QaDz.
Local Opaque arithmetic_reader arithmetic_read_only YeM bodyof Yi guestAst.

Import QVI QbOn Qagx QbGx QbOo.

Import QbSV QbSW Qagk QakU QbSX QbGw Qs1 QbK QvL Qaw.

Import QLQ Q93.
Import Qch QcLZ.
Definition Ybtk(p:prog 64):=match p with
|Dec k _ _ _=>bool_decide(k=strlit "auth")|_=>false end.
Definition YeCn(p:prog 64):=Ybtk p ||Yk6 p.
Example iteration_traversal_checks:
YeM YeCn(fun _=>false)Yjc=true /\
forallb(fun p=>negb(YeCn p) || forallb(fun q=>negb(YbnE q))(subs p))(subs Yjc)=true /\
List.filter Ybtk(subs Yjc)=[Y4W] /\
List.filter(Yi6 Ybtk)(subs Yjc)=[Ygk] /\
inside_mark Ybtk YaP0 Yjc=true /\
YeM Ycvc Yc1f Y4W=true /\
forallb(fun p=>negb(Ycvc p) || forallb(fun q=>negb(YaP0 q))(subs p))(subs Y4W)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma YjsC {F} mark p(s:state 64 F)q u:
lchild p s q u ->mark q=true ->Yi6 mark p=true.
Proof.
intros Edge M;destruct Edge;cbn[Yi6];try exact M;
try(apply orb_true_iff;auto;fail);destruct(negb _)in M;apply orb_true_iff;auto.
Qed.

Lemma YhJ6 {F} root(start t:state 64 F)q mark parent:
mark root=false ->List.filter(Yi6 mark)(subs root)=[parent] ->
lreach root start q t ->mark q=true ->exists s,lreach root start parent s /\lchild parent s q t.
Proof.
intros Off Only At M;inversion At as[|p s x v P Edge];subst;[congruence|].
assert(In:List.In p(List.filter(Yi6 mark)(subs root)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ P)|exact(YjsC _ _ _ _ _ Edge M)]).
rewrite Only in In;destruct In as[<-|[]];eauto.
Qed.

Theorem Yjjw {F}(gate iter:state 64 F)written second:
mapped gate ->w2n written<=w2n second ->Yh0 gate written second ->
(forall x,lreach Yjc gate Y4W x ->
forall r t,Yh0 x written second ->evaluate(Y4W,x)=(r,t) ->
YaU r ->Yh0 t written second) ->
lreach Yjc gate Y4W iter ->Yh0 iter written second.
Proof.
intros M Order Init Complete Path.
destruct iteration_traversal_checks as(Check & Scope & Only & Parent & _).
assert(On:Ybtk Y4W=true)by(vm_compute;reflexivity).
destruct(YhJ6 Yjc gate iter _ Ybtk _ ltac:(vm_compute;reflexivity)Parent Path On)as(h & Visit & Edge).
pose(P:=fun x:state 64 F=>Yh0 x written second).
assert(Head:P h).
{ refine(Ygtk Yjc gate P(fun x y=>YWj x y written second Order)
YeCn YbnE(fun _=>false)Ygk h M Check Scope _ _ Init Visit ltac:(vm_compute;reflexivity)).
- intros p Leaf x r t R Live E Flow;apply orb_true_iff in Leaf as[Bind|Pure].
+ assert(In:List.In p(List.filter Ybtk(subs Yjc)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ R)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]];exact(Complete x R r t Live E Flow).
+ destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
exact(YWj x t written second Order(Ydf no_reads YgZ p Pure x t r
(YcV _ _ _ _(proj1 M)R)E)D B Live).
- intros p f args Bad;discriminate. }
assert(FromWhile:forall p(x:state 64 F)q y,lchild p x q y ->YbnE p=true ->YbnE q=false ->y=dec_clock x).
{ intros p x q y E;destruct E;cbn[YbnE];intros;congruence. }
pose proof(FromWhile _ _ _ _ Edge eq_refl eq_refl)as Step.
subst iter;exact(YWj h _ written second Order eq_refl eq_refl eq_refl Head).
Qed.
End QdGv.

Module QbDS.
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
Import words.
Import Qat8 QaS9 QaLi QaHZ QcI Qdg QaYK QaRP QaXT QaTa QIP QaGX Qh3 QdI QaD QaM Qtr Qbd QWI Qnf QLH Qdl Qam QdV Qr1 Qbc QaC Qat Qb9Z QoG Q1r QaR Qk2 QaT Qbm Qx0 QbR Qmy Qak QaI QaO QbX Qbo Qa9 QTq QbC Qht QOr QdL Qaio QaNr QcsJ Qba Qbk Qaz Qby QcF6 QcF7 Qbly QsS QbXL QbC3 Qes Qas QaA QaG QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj Qav Qaog Qauq Qzv Q6t Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4 Qavx QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw Qaur QEc Qcd QNi QY QcV Qdq QiM Q6G QasV QagN QasM Qao1 QaGb Qayy Qajc Qvc Qm7 Qj6 Qom QaV Qwt Qcu QaS QVI QbOn Qagx QbGx QbOo QbSV QbSW Qagk QakU QbSX QbGw Qs1 QbK QvL Qaw QXd QLQ Qcij Qb3c Qajs QlG Qbh5 Q93 Ql1 Qaty Qc61 QcLZ QcLY Qc62 QdGv QaAT QaDz QbGy QbGz QbOp Qbct QcLX QaXb QaW Qa3 Qc5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Opaque arithmetic_reader arithmetic_read_only YeM.
Definition YcxQ {F}:=YbNh(@YiuC F)(@Ycxl F)(@Yb8z F).
Definition YcxS {F}:=YbNh(@YeKC F) (@YglK F)(@Yc3i F).
Lemma YkxK {F}(en gate:state 64 F)written second:
YcxQ en ->lreach Ycy en Yjc gate ->w2n written+88<=w2n second ->
Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->YcXd gate written second.
Proof.
intros Inputs Pre Order W S site f xs u b ls rt Path Q Here Ent.
unfold account_query in Q;apply existsb_exists in Q as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
destruct K as[<-|[<-|[<-|[<-|[]]]]].
4:{ pose proof(Yfo _ _ _ _ _ _ Path Here)as Bad;rewrite no_loop_get_account in Bad;contradiction. }
all:lazymatch type of Here with YJ _ ?f _=>
pose proof(Inputs gate written second Pre Order W S site f xs ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity)Here ltac:(discriminate))as Source;
change(YkrF Yjc gate site f xs written second)in Source;
exact(Source u b ls rt Path Ent)end.
Qed.
Theorem Ykx4 {F}(start en:state 64 F)ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->(forall key,List.In key YyV ->Yhq start key) ->(forall v,reached Ycy en Yvd v ->Y7 v) ->YaSF en ->YcxQ en ->
forall gate written second,lreach Ycy en Yjc gate ->w2n written+88<=w2n second ->
Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
forall site f xs,Ya2d f=true ->Yps f=false ->YJ site f xs ->
f<>strlit "htab_set" ->Yha Yjc gate(fun t=>Yh0 t written second)site f xs.
Proof.
intros ActiveEv EvLo EvHi Ms Base Root Zero Constants Arena Rows Sources gate written second Prefix Order W S site f xs Writer Fee Here OtherSetter.
specialize(Sources gate written second Prefix Order W S site f xs Writer Fee Here).
destruct(classic(f=strlit "warm_address"))as[->|Other].
2: { specialize(Sources Other);destruct(bool_decide(f=strlit "get_code"))eqn:Code.
2: { destruct(bool_decide(f=strlit "htab_set"))eqn:Setter.
2: { destruct(bool_decide(f=strlit "recover_authority"))eqn:Recovery.
2:{ destruct(account_query f)eqn:Q.
2:{ destruct(bool_decide(f=strlit "increment_nonce"))eqn:N.
2:{ pose proof(Yc5k f Writer Fee Q Other Code Setter Recovery N)as ->.
intros u b ls rt r t Path Pair Ent Run Good.
pose proof(YQa _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Prefix)ToB))as Full.
destruct(Sources u b ls rt Path Ent)as(tx & Ts & Pub & Get & Commit).
destruct(YaNu en u site xs b ls rt(YN _ _(proj1 Ms)_ _ Root)
(Yn _ _ _ _ _ _(Yac _ _ _ _ Prefix)(Yac _ _ _ _ Path))Here Ent)
as(-> & ptr & n & Ptr & Len & _).
refine(Ykx1 start _ t written second tx ptr n r Ms Base Full
(YfkJ start en gate written Ms Base Root Prefix W)ltac:(lia)Ts Ptr Len Pub _ Commit
(YWj u _ written second ltac:(lia)eq_refl eq_refl eq_refl Pair)Run Good).
intros x V;exact(YcwY start en gate x written second(strlit "get_account")_ Ms Base Root Constants Arena Prefix W
(Yn _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (Get _ V)). }
apply bool_decide_spec in N;subst f;intros u b ls rt r t Path Pair Ent Run Good.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as At.
pose proof(YQa _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
pose proof(Yn _ _ _ _ _ _ At ToB)as Full.
destruct(Sources u b ls rt Path Ent)as(Get & Commit).
pose proof(entry_body _ _ _ _ _ _(YcV _ _ _ _(YN _ _(proj1 Ms)_ _ At)Path)Ent)as Id.
change(b=Yh guestFn_increment_nonce)in Id;subst b.
refine(YjNR _ t written second r(path_mapped _ _ _ _ Ms Full)(eq_trans(YOq _ _ _ _ Full)Base)
ltac:(lia) (YWj u _ written second ltac:(lia)eq_refl eq_refl eq_refl Pair)_ Commit Run Good).
intros x V;exact(YcwY start en gate x written second(strlit "get_account")_ Ms Base Root Constants Arena Prefix W
(Yn _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (Get _ V)). }
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as At.
intros u b ls rt r t Path Pair Ent Run Good.
refine(YfCs _ gate written second 5(path_mapped _ _ _ _ Ms At)
(eq_trans(YOq _ _ _ _ At)Base)ltac:(lia)
f site xs u b ls rt r t(YhZn f Q)(Yac _ _ _ _ Path)
Here Ent _ Pair Run Good).
pose proof(YQa _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
exact(YcwY start en gate _ written second f b Ms Base Root Constants Arena Prefix W ToB Q
(entry_body _ _ _ _ _ _(YcV _ _ _ _(YN _ _(proj1 Ms)_ _ At)Path)Ent)
(Sources u b ls rt Path Ent)). }
apply bool_decide_spec in Recovery;subst f.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as At.
exact(YgPJ _ gate site xs written second(path_mapped _ _ _ _ Ms At)
(eq_trans(YOq _ _ _ _ At)Base)ltac:(lia) (YeX7 start en gate site xs written second Ms Base Root Prefix W Zero Here)). }
apply bool_decide_spec in Setter;contradiction. }
apply bool_decide_spec in Code;subst f.
exact(Yh5x Yjc gate site xs written second
(path_mapped _ _ _ _ Ms(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix)))ltac:(lia)Sources). }
intros u b ls rt r t Path Pair Enter Run Good.
pose proof(path_mapped _ _ _ _ Ms Root)as M.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _(Yqt _ _ _ _ _ _ Prefix Path)))as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id.
unfold bodyof in Id;rewrite warm_address_lookup in Id;subst b.
set(e:=set_locals ls(dec_clock u))in *.
destruct Pair as(hp & a & d & H & A & Cap & Group).
destruct(Rows site u xs _ ls rt(Yac _ _ _ _(Yqt _ _ _ _ _ _ Prefix Path))Here Enter)
as(h & child & warm & Heap & Limit & Ev & Slot & Ready & AwayRows).
assert(Eq:h=hp)by(change(Yo u h)in Heap;unfold Yo in H,Heap;rewrite H in Heap;now injection Heap).
subst h.
pose proof(AwayRows gate written second a d Prefix Path W S Group)as Peers.
assert(Ge:YdC e hp(Yr7 Yl3 written)[auth_row written a;auth_row second d]).
{ apply(YwA u e hp hp _ _ Group ltac:(lia)eq_refl eq_refl);reflexivity. }
exact(warm_peer_frame e t child warm hp written second a d r Mu Ev Slot Ready H A Cap Ge Peers Run Good).
Qed.
Local Opaque bodyof.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem YkxX input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->YcxS en ->YcxQ en.
Proof.
intros D start Root Raw gate written second Prefix Order W S site f xs Writer Fee Here Other.
specialize(Raw gate written second Prefix Order W S site f xs Writer Fee Here Other).
assert(Query:forall b e,reached Yjc gate b e ->Yc3i b e written second ->Yb8z b e written second).
{ intros b e Visit(Setters & Codes);split;[exact Setters|].
intros v hp a d Code H Pair;exact(Ygay input ctxt s0 k en gate written second _ v a d D Root Prefix W
(Yn _ _ _ _ _ _ Visit Code)(Codes _ _ _ _ Code H Pair)). }
assert(Into:forall u b ls rt,lreach Yjc gate site u ->QJ.entry_call u f xs b ls rt ->
reached Yjc gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(YQa _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _)). }
assert(Journal:forall p x,reached Yjc gate p x ->YeAK x written).
{ intros p x At log J;exact(YeAN start en gate x written p log
(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ _ _ _ D))
(Qau.Yad _ _ _ D)Root Prefix W At J). }
cbv beta iota zeta delta[YcxS YcxQ YbNh]in Raw |- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
exact(Ygay input ctxt s0 k en gate written second _ _ a d D Root Prefix W(Into _ _ _ _ Path Ent)
(Raw u b ls rt Path Ent hp a d H Pair)).
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+ intros u b ls rt Path Ent;exact(Query _ _(Into _ _ _ _ Path Ent)(Raw _ _ _ _ Path Ent)).
+ destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
* apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Raw _ _ _ _ Path Ent)as(Get & Commit);split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
* pose proof(Yc5k f Writer Fee Account Other Code)as Last.
specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Raw _ _ _ _ Path Ent)as(tx & Ts & Pub & Get & Commit).
exists tx;split;[exact Ts|split].
{ intros v x tab hash V Hash X Key Slot;apply(Pub v x tab hash V Hash X Key Slot);eapply Journal.
exact(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)(Yn _ _ _ _ _ _ V X)). }
split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
Qed.
Theorem YkxL input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->Yf2Z en ->YdPT en ->YcxS en.
Proof.
intros D start Root Reads Mut gate written second Pre Order W S site f xs Writer Fee Here Other.
destruct(Reads gate written second Pre Order W S)as(Accounts & Codes).
specialize(Mut gate written second Pre Order W S site f xs Writer Fee Here Other).
assert(Into:forall u b ls rt,lreach Yjc gate site u ->QJ.entry_call u f xs b ls rt ->
reached Yjc gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(YQa _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _)). }
assert(Query:forall name e,account_query name=true ->reached Yjc gate(bodyof name)e ->
Yc3i(bodyof name)e written second).
{ intros name e Ok At;apply(YkwR input ctxt s0 k en gate written second name e D Root Pre W ltac:(lia)At Ok);split.
- intros g u I Path;exact(Accounts g u I(Yn _ _ _ _ _ _ At Path)).
- intros u hp a d Path;exact(Codes u hp a d(Yn _ _ _ _ _ _ At Path)). }
assert(C:code gate=Yi)by exact(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _
(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Pre))).
cbv beta iota zeta delta[YdPT YcxS YbNh]in Mut |- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
pose proof(entry_body _ _ _ _ _ _(YcV _ _ _ _ C Path)Ent)as Id;change(b=getcode)in Id;subst b.
apply(Codes _ hp a d(Into _ _ _ _ Path Ent)H).
apply(YwA u _ hp hp _ _ Pair(N.le_refl _)eq_refl eq_refl);reflexivity.
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+ intros u b ls rt Path Ent;pose proof(entry_body _ _ _ _ _ _(YcV _ _ _ _ C Path)Ent)as ->.
exact(Query f _ Account(Into _ _ _ _ Path Ent)).
+ destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
* apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Mut _ _ _ _ Path Ent)as(_ & Commit);split;[|exact Commit].
intros x At;exact(Query(strlit "get_account")x eq_refl(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)At)).
* pose proof(Yc5k f Writer Fee Account Other Code)as Last;specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Mut _ _ _ _ Path Ent)as(tx & Ts & Pub & _ & Commit).
exists tx;split;[exact Ts|split;[exact Pub|split;[|exact Commit]]].
intros x At;exact(Query(strlit "get_account")x eq_refl(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)At)).
Qed.
Theorem YkxS {F}(start en:state 64 F)ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->
FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->
(forall k,List.In k YyV ->Yhq start k) ->
(forall v,reached Ycy en Yvd v ->Y7 v) ->
YaSF en ->YcxQ en ->
forall gate written second site s xs,
lreach Ycy en Yjc gate ->lreach Yjc gate site s ->
YaP0 site=true ->YJ site(strlit "htab_set")xs ->
w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->
Yh0 gate written second ->Yh0 s written second /\
forall b ls rt tab key,QJ.entry_call s(strlit "htab_set")xs b ls rt ->
Ya(set_locals ls(dec_clock s))(strlit "t")tab ->Ya s(strlit "authority")key ->
Ywy s tab<=w2n key.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose(P:=fun x:state 64 F=>Yh0 x written second).
assert(Codes:forall q args,YJ q(strlit "get_code")args ->Ycxl Yjc gate q args written second).
{ intros q args Call;exact(Inputs gate written second Prefix Order W S q(strlit "get_code")args
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Call ltac:(discriminate)). }
pose proof(YkxK en gate written second Inputs Prefix Order W S)as Queries.
assert(Rules:forall iter,lreach Yjc gate Y4W iter ->P iter ->
(forall p,Ycvc p=true ->ProofBatch0063.Qis.YvX Y4W iter P p) /\
(forall p f args,Yc1f f=true ->YJ p f args ->Yha Y4W iter P p f args)).
{ intros iter Iter Initial.
refine(Yj5j start iter Y4W written second M
(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Iter))ltac:(lia)_).
intros q f args Write Call u b ls rt r t LocalPath Pair Ent Run Good.
pose proof(Yqt _ _ _ _ _ _ Iter LocalPath)as Full.
destruct(classic(f=strlit "htab_set"))as[->|Other].
- exact(proj1(YfP3 start gate q args written second M Base Gate Order W S Call
u b ls rt r t Full Pair Ent Run Good(fun tab key=>Ygdt start en gate iter u ev written second q args b ls rt tab key
M Base Root Ev Low Room Prefix Warm W S Zero Order Call Iter Initial LocalPath Cs Arena Queries Codes Ent))).
- destruct(Yps f)eqn:Fee.
+ exact(proj1(YesS en gate ev written second written q f args(path_mapped _ _ _ _ M Root)Ev Low Room Prefix
ltac:(lia)(or_introl eq_refl)Fee u b ls rt r t Full Pair Ent Run)).
+ exact(Ykx4 start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second Prefix Order W S
q f args Write Fee Call Other u b ls rt r t Full Pair Ent Run Good). }
destruct iteration_traversal_checks as(_ & _ & Only & _ & Inside & Check & Scope).
assert(Each:forall iter,lreach Yjc gate Y4W iter ->P iter).
{ intros iter Visit;apply(Yjjw gate iter written second Mg ltac:(lia)Init);[|exact Visit].
intros x At r t Initial Run Flow;destruct(Rules x At Initial)as(Leaves & Calls).
exact(YEG Y4W x P Ycvc Yc1f
(path_mapped _ _ _ _ Mg(Yac _ _ _ _ At))
(fun x y _=>YWj x y written second ltac:(lia))Leaves Calls Check r t Initial Run Flow). }
destruct(YZI Ybtk YaP0 Yjc gate s site Inside Path Mark)
as(body & iter & Bind & Visit & LocalPath).
assert(In:List.In body(List.filter Ybtk(subs Yjc)))by
(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]].
pose proof(Each iter Visit)as Initial;destruct(Rules iter Visit Initial)as(Leaves & Calls).
split.
2:{ intros b ls rt tab key Ent T K;exact(Ygdt start en gate iter s ev written second site xs b ls rt tab key
M Base Root Ev Low Room Prefix Warm W S Zero Order Here Visit Initial LocalPath Cs Arena Queries Codes Ent T K). }
exact(Ygtk Y4W iter P(fun x y=>YWj x y written second ltac:(lia))
Ycvc YaP0 Yc1f site s(path_mapped _ _ _ _ Mg(Yac _ _ _ _ Visit))
Check Scope Leaves Calls Initial LocalPath Mark).
Qed.
Theorem YkxR {F}(start en:state 64 F)ev:
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->
FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->
(forall k,List.In k YyV ->Yhq start k) ->
(forall v,reached Ycy en Yvd v ->Y7 v) ->
YaSF en ->YcxQ en ->Ygkx en.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
exact(proj1(YkxS start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs
gate written second site s xs Prefix Path Mark Here Order W S Init)).
Qed.
Lemma Ykx6 {F} root(start:state 64 F)lower:
lower<=clock(snd(evaluate(root,start))) ->
forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(YaN _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
Lemma YgOm {F}(en:state 64 F)lower:
lower<=clock(snd(evaluate(Ycy,en))) ->
YdPW lower en ->YdPW 0 en.
Proof.
intros End(R & Old & J0 & Dt & Wm).
pose proof(Ykx6 _ _ _ End)as Time.
split;[|split;[|split;[|split]]].
- intros gate g u A B _ C.
exact(R gate g u A B(Time _ _(Yn _ _ _ _ _ _(Yac _ _ _ _ A)B))C).
- unfold YeXn in *.
intros gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
pose proof(Yac _ _ _ _ Gate)as G.
destruct(bool_decide(f=strlit "get_code"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "htab_set"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:?;[exact Old|].
destruct(account_query f)eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nc.
+ intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q & C);split;[exact Q|].
pose proof(Yn _ _ _ _ _ _ G(Yac _ _ _ _ At))as Site.
assert(Fun:f=strlit "increment_nonce")by(apply bool_decide_spec in Nc;exact Nc).
rewrite Fun in Here.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
intros x X _;exact(C x X(Time _ _(Yn _ _ _ _ _ _ Run X))).
+ intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx & Ts & J & Q & C).
pose proof(Yn _ _ _ _ _ _ G(Yac _ _ _ _ At))as Site.
assert(Fun:f=strlit "set_code")by(eapply Yc5k;eassumption).
rewrite Fun in Here.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
* intros v x tab hash V H X K T _;exact(J v x tab hash V H X K T
(Time _ _(Yn _ _ _ _ _ _ Run(Yn _ _ _ _ _ _ V X)))).
* intros x X _;exact(C x X(Time _ _(Yn _ _ _ _ _ _ Run X))).
- intros u At _;exact(J0 u At(Time _ _ At)).
- intros u At _;exact(Dt u At(Time _ _ At)).
- intros site u xs b ls rt At Here Enter e _.
exact(Wm site u xs b ls rt At Here Enter(Time _ _(YbQ _ _ _ _ _ _ _ _ _ At Here Enter))).
Qed.
End QbDS.

Module QQi.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qd1 Qbv Qdf Qh2 QJ Qaf Qao Qbr Qag QN Qa3 Qf2 QaV QCx.


Open Scope N_scope.
Import Qis QQ Qab Qaa Qbg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.

Import Qqw Q7V Qa3 Qd1 Qac Qag.
Local Opaque evaluate Yi guestAst.
 
Section Site.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)(cut:N)(phrase:prog 64->bool)(callee:funname->bool).
Hypothesis M:mapped en.
Hypothesis Same:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Atom:forall a s o t,phrase a=true ->lreach root en a s ->evaluate(a,s)=(o,t) ->YaU o ->cut<=clock t ->P s ->P t.
Hypothesis Calls:forall a f xs u b ls rt o t,callee f=true ->lreach root en a u ->YJ a f xs ->QJ.entry_call u f xs b ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yaf o ->cut<=clock t ->P call ->P t.

Lemma lexical_done p s o t:YeM phrase callee p=true ->lreach root en p s ->evaluate(p,s)=(o,t) ->YaU o ->cut<=clock t ->P s ->P t.
Proof.
intros Ok At Run Flow Cut Ps.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Ms.
refine(YEG p s P phrase callee Ms Same _ _ Ok o t Ps Run Flow).
- intros a Hit u r z Lex Pu E Fl;pose proof(YaN _ _ _ _(Yac _ _ _ _ Lex))as Time.
rewrite Run,E in Time;cbn[snd]in Time;exact(Atom a u r z Hit(Yqt _ _ _ _ _ _ At Lex)E Fl ltac:(lia)Pu).
- intros a f xs Ok1 Here u b ls rt r z Lex Pu Enter E Fl.
pose proof(YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here Enter)as Inside.
pose proof(YaN _ _ _ _ Inside)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Calls a f xs u b ls rt r z Ok1(Yqt _ _ _ _ _ _ At Lex)Here Enter E Fl ltac:(lia)
(Same u(set_locals ls(dec_clock u))(path_mapped _ _ _ _ Ms(Yac _ _ _ _ Lex))eq_refl eq_refl eq_refl Pu)).
Qed.
Lemma child_clock p(s:state 64 F)q u:child_run p s q u ->clock u<=clock s.
Proof.
destruct 1;cbn[set_var set_locals dec_clock set_clock clock];try lia;
repeat match goal with E:evaluate _=_|-_=>apply evaluate_clock in E;cbn[set_var set_locals dec_clock set_clock clock]in E end;lia.
Qed.
Definition Yf8I q u:=exists a v,phrase a=true /\lreach root en a v /\cut<=clock v /\P v /\reached a v q u.
Definition Yf8D q u:=exists a v f xs b ls rt,callee f=true /\lreach root en a v /\YJ a f xs /\
QJ.entry_call v f xs b ls rt /\let call:=set_locals ls(dec_clock v)in cut<=clock call /\P call /\reached b call q u.
Theorem Yb2y q u:YeM phrase callee root=true ->P en ->reached root en q u ->cut<=clock u ->
(lreach root en q u /\YeM phrase callee q=true /\P u) \/Yf8I q u \/Yf8D q u.
Proof.
intros Check Init At;induction At as[|p s q u At IH Edge];intro Cut;[left;split;[apply lr0|auto]|].
pose proof(child_clock _ _ _ _ Edge)as Le.
destruct(IH ltac:(lia))as[(Lex & Ok & Ps)|[(a & v & Hit & Lex & Cv & Pv & In)|(a & v & f & xs & b & ls & rt & Hit & Lex & Here & Enter & Cv & Pv & In)]].
2:{ right;left;exists a,v;split;[exact Hit|split;[exact Lex|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]. }
2:{ right;right;exists a,v,f,xs,b,ls,rt;split;[exact Hit|split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]]]. }
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(phrase p)eqn:Hit.
{ right;left;exists p,s;split;[exact Hit|split;[exact Lex|split;[lia|split;[exact Ps|exact(reached_child _ _ _ _ _ _(reached_root _ _)Edge)]]]]. }
destruct(YaGf _ _ _ _ Edge)as[Step|(f & xs & ls & rt & Here & Enter & ->)].
2:{ right;right;exists p,s,f,xs,q,ls,rt;split.
- destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[YeM]in Ok;rewrite Hit in Ok.
+ lazymatch type of Ok with(match ?k with _=>_ end)=true=>destruct k as[[dst[h|]]|]end;try discriminate;apply andb_true_iff in Ok;exact(proj2 Ok).
+ apply andb_true_iff in Ok;exact(proj1 Ok).
- split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cut|split;[exact(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)|apply reached_root]]]]]. }
left;split;[exact(lrs _ _ _ _ _ _ Lex Step)|].
pose proof Step as Step0;destruct Step;cbn[YeM]in Ok;rewrite Hit in Ok;repeat rewrite andb_true_iff in Ok.
- exact(conj Ok(Same s(set_var x val s)Ms eq_refl eq_refl eq_refl Ps)).
- exact(conj(proj1 Ok)Ps).
- exact(conj(proj2 Ok)(lexical_done _ _ _ _(proj1 Ok)(lrs _ _ _ _ _ _ Lex(l_seql _ _ _))H I Cut Ps)).
- destruct Ok as[A B];destruct(negb _);auto.
- exact(conj(proj2 Ok)(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- destruct Ok as[Ord Body];split;[cbn[YeM];now rewrite Hit,Ord,Body|].
destruct H3 as[->|Next];[|subst r;pose proof(YfQ p Ord _ _ _ H2)as Exit;contradiction].
exact(lexical_done _ _ _ _ Body(lrs _ _ _ _ _ _ Lex(l_wbody _ _ _ _ H H0 H1))H2 I Cut(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- discriminate.
- destruct Ok as[K B];split;[exact B|].
pose proof(YbQ _ _ _ _ f args _ _ _ At(conj eq_refl eq_refl)H)as Inside.
refine(Same u(set_var key val(set_locals(locals s)u))(YP _ _ _ _ H0(path_mapped _ _ _ _ M Inside))eq_refl eq_refl eq_refl _).
exact(Calls _ f args s body ls rt _ u K Lex(conj eq_refl eq_refl)H H0 I Cut(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)).
Qed.
End Site.
End QQi.

Module Qbsb.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qd1 Qbv Qdf Qh2 QJ Qaf Qao Qbr Qag QN Qa3 Qf2 QaV QCx.


Open Scope N_scope.
Import Qis QQ Qab Qaa Qbg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.

Import Qqw Q7V Qa3 Qd1 Qac Qag.
Local Opaque evaluate Yi guestAst.
Import QQi.
Local Opaque evaluate Yi guestAst.
Import Q79.
Local Opaque evaluate Yi guestAst.
 
Lemma YajW {F} p q(s:state 64 F)r u:reached(Seq p q)s r u ->
r=Seq p q \/reached p s r u \/exists m,evaluate(p,s)=(None,m) /\reached q m r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;[right;left;exact In|right;right;eexists;split;eassumption].
Qed.
Lemma Yb1D {F} g p q(s:state 64 F)r u:reached(If g p q)s r u ->
r=If g p q \/exists w,eval s g=Some(ValWord w) /\((w<>n2w 0 /\reached p s r u) \/(w=n2w 0 /\reached q s r u)).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in In;[apply bool_decide_spec in Z;right;auto|].
left;split;[intro E;subst w;vm_compute in Z;discriminate Z|exact In].
Qed.
Lemma YdBd {F} x sh e p(s:state 64 F)r u:reached(Dec x sh e p)s r u ->
r=Dec x sh e p \/exists val,eval s e=Some val /\sh=shape_of val /\reached p(set_var x val s)r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|auto].
Qed.
Lemma Ya5n {F} key sh f args tail(s:state 64 F)r u:reached(DecCall key sh f args tail)s r u ->
r=DecCall key sh f args tail \/exists b ls rt,QJ.entry_call s f args b ls rt /\
(reached b(set_locals ls(dec_clock s))r u \/exists val z,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\shape_of val=rt /\reached tail(set_var key val(set_locals(locals s)z))r u).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;do 3 eexists;(split;[eassumption|]);[left;exact In|right;do 2 eexists;repeat split;try eassumption].
Qed.
Lemma Ybs8 {F} dst f args(s:state 64 F)r u:reached(Call(Some(dst,None))f args)s r u ->
r=Call(Some(dst,None))f args \/exists b ls rt,QJ.entry_call s f args b ls rt /\reached b(set_locals ls(dec_clock s))r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & In)];[auto|].
inversion Edge;subst;right;do 3 eexists;split;eassumption.
Qed.
Lemma Ygb4 {F} k x e(s:state 64 F)r u:reached(Assign k x e)s r u ->r=Assign k x e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & _)];[reflexivity|inversion Edge]. Qed.
Lemma Yb1E {F} (s:state 64 F)r u:reached Skip s r u ->r=Skip.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & _)];[reflexivity|inversion Edge]. Qed.
Lemma YdBf {F} e(s:state 64 F)r u:reached(panLang.Return e)s r u ->r=panLang.Return e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> & _)|(a & v & Edge & _)];[reflexivity|inversion Edge]. Qed.
End Qbsb.

Module QdGw.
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
Import SourceSemantics Parameters.
Import Qak QaI QcD QWF QaX Qat QZ Qag Qbe QfI QFe Qbd QU QY Qbzq Qbey QbSS QamL Qaog QrW Ql1 SiteEm Qa3 Qcr QJ Qao Qaf QG QQ QT QN Qab QlZ QdP Qbsb QT9 QbXN QlG Qc5 Qax QaWR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Definition YbXO(q:prog 64):bool:=Yclg q ||
(bool_decide(List.length(ep_subs q)=List.length(ep_subs(YJU true))) &&bool_decide(ep_callees q=ep_callees(YJU true))).
Definition YdrN:=match destroy with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YcOf:=match YdrN with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition destroy_guard:=match YcOf with Seq p _=>p|_=>panLang.Skip end.
Definition destroy_rest:=match YcOf with Seq _ p=>p|_=>panLang.Skip end.
Definition YjyN:=Eval vm_compute in Nat.iter 14(fun l=>List.nodup mlstring_eq_dec(l++List.flat_map(fun f=>ep_callees(Ym9 f))l))[strlit "htab_get"].
Definition in_lookup(f:funname):bool:=existsb(fun g=>bool_decide(f=g))YjyN.
Lemma Yglw:forallb(YaE YbXO in_lookup)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example destroy_shape:destroy=Dec(strlit "outer")One(panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]))YdrN.
Proof. reflexivity. Qed.
Example lookup_shape:YdrN=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]YcOf.
Proof. reflexivity. Qed.
Example Ycff:YcOf=Seq destroy_guard destroy_rest.
Proof. reflexivity. Qed.
Example guard_shape:destroy_guard=If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Proof. reflexivity. Qed.
Example destroy_plain:forallb(fun q=>negb(YbXO q))[destroy;YdrN;YcOf;destroy_guard;panLang.Return(panLang.Const(n2w 0));panLang.Skip]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma guard_returns {F}(s m:state 64 F):FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]) ->evaluate(destroy_guard,s)=(None,m) ->False.
Proof.
intros Miss Run;rewrite guard_shape in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run;rewrite Miss in Run.

change((Some(panSem.Return(ValWord(n2w 0:word 64))),empty_locals s)=(@None(panSem.result 64),m))in Run;discriminate Run.
Qed.
Theorem YfSZ {F}(s:state 64 F)q u:mapped s ->Y02 s ->reached destroy s q u ->YbXO q=true ->False.
Proof.
intros M(ts & tab & Ts & (Dom & Stored) & Empty)At Want.
pose proof destroy_plain as Plain;cbn[forallb]in Plain;repeat rewrite andb_true_iff in Plain;destruct Plain as(P1 & P2 & P3 & P4 & P5 & P6 & _).
rewrite destroy_shape in At;destruct(YdBd _ _ _ _ _ _ _ At)as[Eq|(v & LoadedValue & _ & In)].
{ rewrite<-destroy_shape in Eq;rewrite Eq in Want;rewrite Want in P1;discriminate P1. }
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Ts in LoadedValue.
change(mem_load One(ts+(n2w 32+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v)in LoadedValue.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue];unfold Yj in Stored;rewrite Stored in LoadedValue;injection LoadedValue as <-.
set(entry:=set_var(strlit "outer")(ValWord tab)s)in *.
rewrite lookup_shape in In;destruct(Ya5n _ _ _ _ _ _ _ _ In)as[Eq|(pc & ls & rt & Enter & In1)].
{ rewrite<-lookup_shape in Eq;rewrite Eq in Want;rewrite Want in P2;discriminate P2. }
assert(C:panSem.code entry=Yi)by exact(proj1 M).
destruct In1 as[In1|(old & z & Get & _ & _ & In1)].
{ pose proof(YaT YbXO in_lookup Yglw pc(set_locals ls(dec_clock entry))q u C
(Yeh YbXO in_lookup Yglw entry(strlit "htab_get")_ pc ls rt C Enter ltac:(vm_compute;reflexivity))In1)as Y;rewrite Want in Y;discriminate Y. }
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
destruct(Ydi entry(strlit "htab_get")_ pc ls rt _ _ _ 0%nat(strlit "t")(Var Local(strlit "outer"))C Enter Fn eq_refl eq_refl)as(w0 & -> & V0 & K0).
destruct(Ydi entry(strlit "htab_get")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))C Enter Fn eq_refl eq_refl)as(w1 & _ & _ & K1).
assert(T:eval entry(Var Local(strlit "outer"))=Some(ValWord tab))by(apply YaS).
rewrite T in V0;injection V0 as <-.
pose proof(YfS3(set_locals ls(dec_clock entry))z tab(ValWord w1)old C K1 K0 Empty Get)as ->.
set(cont:=set_var(strlit "m")(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])(set_locals(locals entry)z))in *.
assert(Miss:FLOOKUP(locals cont)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Ycff in In1;destruct(YajW _ _ _ _ _ In1)as[Eq|[In2|(m & Run & _)]].
- rewrite<-Ycff in Eq;rewrite Eq in Want;rewrite Want in P3;discriminate P3.
- rewrite guard_shape in In2;destruct(Yb1D _ _ _ _ _ _ In2)as[Eq|(w & _ & [(_ & In3)|(_ & In3)])].
+ rewrite<-guard_shape in Eq;rewrite Eq in Want;rewrite Want in P4;discriminate P4.
+ rewrite(YdBf _ _ _ _ In3)in Want;rewrite Want in P5;discriminate P5.
+ rewrite(Yb1E _ _ _ In3)in Want;rewrite Want in P6;discriminate P6.
- exact(guard_returns _ _ Miss Run).
Qed.
Example delete_is_a_write:YbXO(YJU true)=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem YiAk {F}(s u:state 64 F):mapped s ->Y02 s ->reached destroy s(YJU true)u ->False.
Proof. intros M E At;exact(YfSZ s _ u M E At delete_is_a_write). Qed.
Theorem YiAl {F}(s u:state 64 F)site:mapped s ->Y02 s ->reached destroy s site u ->Yclg site=true ->False.
Proof. intros M E At K;refine(YfSZ s site u M E At _);unfold YbXO;rewrite K;reflexivity. Qed.
End QdGw.

Module QbDT.
Import QaXb QbDS.
Import QT9 QdGw.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbGz Qao1 QbGy Qaur Qat7 Qbcc Qaty QaoD QbXN Qak QbJS QbOq QJn Qbwt QasU Qbnk Qbt3 QamL Qaog QrW QaWR QJ Qao Qaf QG QaR QaD QQ QT QN Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import QbOu.
Import Qbzt.
Definition Ydtl {F}(en:state 64 F):=
(forall u,reached Ycy en(YJU false)u ->
exists bs tx msg fence first owns log,YZ u bs tx msg fence first owns /\
owns log YH /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall writer,reached Ycy en(Yh guestFn_destroy_storage)writer ->Y02 writer) /\
YaSF en /\YcxS en /\
(YcP1 en(fun _=>True) \/
YcLD en /\YcP1 en(fun x=>x<>Ya7(strlit "ts")40)).

Import SourceSemantics Parameters.
Import QiM Qau Qaj Qs1 QvL Qaw.
Theorem YfSW input ctxt s0 k en ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
(forall v,reached Ycy en Yvd v ->Y7 v) ->Yebs en ->Ydtl en ->Yfr4 en.
Proof.
intros D start Root Active Low Room Arena Seed(Journal & Destroy & Warm & Nonfee & Insert);assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D));pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(Yga2 input ctxt s0 k en D Root Seed)as Keys.
pose proof(YkxR start en ev Active Low Room M(Yad _ _ _ D)Root
(YGk _ _ D)(Qs1.YZB _ _ _ _ D)Arena Warm(YkxX input ctxt s0 k en D Root Nonfee))as Carry;split.
- intros del u At;destruct del.
+ destruct(Yioz en u(proj1 Me)At)as(writer & Prior & Path).
exfalso;exact(YiAk writer u(path_mapped _ _ _ _ Me Prior)(Destroy writer Prior)Path).
+ destruct(Journal u At)as(bs & tx & msg & fence & first & owns & log & Rows & Own & G).
exact(YioB en u bs tx msg fence first owns log(proj1 Me)At Rows Own G).
- intros site s xs b ls rt Visit H Fw S R Enter.
destruct(classic(exists k v,xs=[Ya7(strlit "ev")168;k;v]))as[(k1 & v & ->)|Cold].
{ exact(YkEY start en s site k1 v b ls rt M Root Warm Visit H Enter). }
destruct(classic(exists key value,xs=[Ya7(strlit "ts")40;key;value]))as[CodeMark|NoCode].
{ destruct CodeMark as(key & value & ->);destruct Insert as[Legacy|(Rows & _)].
- apply(YgSj en s site _ b ls rt Me Visit H Fw S R Enter).
intros x key' value' [= <- <- <-];apply(Legacy site s _ key value b ls rt Visit H Fw S R Enter).
+ destruct site;try contradiction;destruct H as[-> ->];reflexivity.
+ discriminate.
+ discriminate.
+ exact Logic.I.
- exact(YkCV input ctxt s0 k en site s key value b ls rt D Root Rows Visit H Enter). }
apply(YgSj en s site xs b ls rt Me Visit H Fw S R Enter).
intros x key value ->;destruct(classic(x=Ya7(strlit "ts")24))as[->|Other].
+ assert(Mark:Yclg site=true)by(destruct site;try contradiction;destruct H as[-> ->];reflexivity).
destruct(YfNd Yclg en s site(proj1 destruction_mark_scope)(proj2 destruction_mark_scope) (proj1 Me)Visit Mark)as(w & Hit & Path).
exfalso;exact(YiAl w s site(path_mapped _ _ _ _ Me Hit)(Destroy w Hit) (Qa3.Yac _ _ _ _ Path)Mark).
+ destruct(YaP0 site)eqn:Pair.
2:{ assert(ColdRow:x<>Ya7(strlit "ev")168)by(intros ->;apply Cold;eauto).
destruct Insert as[Legacy|(_ & Rows)].
- exact(Legacy site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow Logic.I).
- apply(Rows site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow);intros ->;apply NoCode;eauto. }
pose proof(Yj5o site x key value H Pair)as LocalArg.
destruct LocalArg as(name & -> & N);exact(Yjwg input ctxt s0 k en site s name key value _ D Root Keys Carry Visit H S R N).
Qed.

Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbGz Qao1 QbGy Qaur Qat7 Qbcc Qaty QaoD QbXN Qak QbJS QbOq QJn Qbwt QasU Qbnk Qbt3 QamL Qaog QrW QaWR QJ Qaf QG QaR QaD QQ QT QN Qaa Qab.
Import QbOu.
Import Qbly Qbzt Qb28 QsS Qad Qao Qa3 Qcr QlG QdP.
Import Qb3e.
Theorem YiAh {F}(en:state 64 F):
code en=Yi ->
(forall u,reached Ycy en(YJU false)u ->
exists bs tx msg fence first owns log,YZ u bs tx msg fence first owns /\
owns log YH /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) ->
(forall writer,reached Ycy en(Yh guestFn_destroy_storage)writer ->Y02 writer) ->
YaSF en ->YcxS en ->YcLD en ->Yd7C en ->Ydtl en.
Proof.
intros C Journal Destroy Warm Physical Code Account.
exact(conj Journal(conj Destroy(conj Warm(conj Physical(or_intror(conj Code(Yhuq en C Account))))))).
Qed.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbC2 QbOp QbC3 Qacp QKu Qb3e QbOu Q6t QrW Qbly QaDz QbXL QaA Qf8 Qas QaR QG Qaf QJ Qa3 Qcr QT QN QU QdP Qaz Qao.
Import Qbzt QbXN QbJS Qao1 QaWR QaD Qes Qbt3 Qb28 Qaur Qaj QQ Qaa.
Import finite_map.
Import QbZf.
Theorem YfSY input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->YeW2 en ->YdPT en ->
(forall u,reached Ycy en(YJU false)u ->
exists bs tx msg fence first owns log,YZ u bs tx msg fence first owns /\
owns log YH /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) ->
(forall writer,reached Ycy en(Yh guestFn_destroy_storage)writer ->Y02 writer) ->
YaSF en ->Ydtl en.
Proof.
intros D start Root Cats Mut Journal Destroy Warm.
pose proof(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
destruct(YkwN en C Cats)as(Reads & Accounts & Codes).
exact(YiAh en C Journal Destroy Warm
(YkxL input ctxt s0 k en D Root Reads Mut)Codes Accounts).
Qed.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QXq QpM Qah Qce QaE Qag Qap Qbzt Qbwt Qbey QaaB QamL Qaog QrW QaWR Qaa QJ Qao Qaf QG Qc5 QaGX Qblv QQ QN QT Qays Qab Qau Qaj QA3 Qam QdH QY QJh Qad6 QCz.
Import QaOZ Qaw QvL Q7b QbU QYb QW2 QaLj Qdd Qb1 QWv QMk QMC Q5T.
Import QaQ QfD Qai QdE Qa9D Qa6W QvS.
Import Qe6.
Definition YbYi {F}(en:state 64 F):=forall ev msg te count,
YD en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yj en msg 8=panSem.Word te ->
Yj en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,
reached YaX en Ycy entry ->YaUM en msg /\Ydtl entry.

Theorem YbF5 input ctxt s0 k en entry ev msg addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YbYi en ->reached QG.entry_call start YaX en ->
reached YaX en Ycy entry ->Y7 en ->YD en ev ->scratchStart<=w2n ev ->YdJ ev ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->YdS(w2n addr)(globals en) ->
(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->YeI Ycy entry addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order Away.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(Yn _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(YbFs en entry ev msg Me Ev Cells Message Deleg)as(te & count & Te & Count & Pos).
destruct(Raw ev msg te count Ev Low(proj1 Cells)Message Ext Te Count Pos entry Deleg)as(Recipient & Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yen2 en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(Yfr5 input ctxt s0 k entry D At
(YfSW input ctxt s0 k entry ev D At Active Low(proj1 Cells)
(fun v V=>YbFB start en v Yvd M(Yad _ _ _ D)Depth Arena
(Yn _ _ _ _ _ _ Deleg V)eq_refl)Seed Inputs))as Tables.
apply(YfNx input ctxt s0 k entry ev addr D At Active High Away).
intros q u f xs b ls rt Visit Here Class Diff Enter;destruct(YcNN f Class)as[->|[->|Other]].
- exact(YcST start u q xs b ls rt addr M(Yad _ _ _ D)(Yn _ _ _ _ _ _ At Visit)Here Enter High).
- exact(YckO input ctxt s0 k entry q u xs b ls rt addr D At Visit Here Enter High).
- exact(Yfr7 input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order
(Ygg7 entry(YN _ _(proj1 M)_ _ At)Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.
End QbDT.

Module QcL0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.

Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.
Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qay6 Qaur QanF QEc Qcd QNi QY QcV.
Import Qcih QaEX QbB Qch QaU QbU QfT Qak Qk2 Qe0 Qbh5 QlZ QlG QcT QaG Qc5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QZ QDD QaLj QyY QaR QbB QaQ Qah QiP Qai QdE QmN QY QfD QJ Qaf QG Qag QQ QN QT Qab Qft QbD Qad QaF Qae Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qbh8 Qfc QdH QaN QaE Qce QpM.

Import Qa6W.
Import Qa9D QblR QaoD Qbcc Q5T Qb1 Qbq QQ8 Qbl Qbg Qm9 Qfn QrW Qa3 Qao QaLj.

Import Qau QvR Qdy Qa7c QvS QbeC QAf Qbdp Qdb Qf0 Qa8 QaZ QA5.
Import Qcco QbC3 Qacp Qbly QaDz QaWR QaD Qes QbC2 Qaa Qcr QNW QaA Qas.

Import QbZf Qe6 QbGy QbGz QbOp QbJS Qao1 QKu Q6t.
Local Opaque evaluate Yi guestAst.

Import Qbct QaW Qa3 Qc5.
Import panProps.
Import Lia.

 
Lemma writer_clock {F} root(start:state 64 F)lower:
lower<=clock(snd(evaluate(root,start))) ->
forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(YaN _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
End QcL0.

Module QaY9.
Import QaXb QbDS.
Import QbDT.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QaLj QXq QpM Qah Qce QaE Qag Qap Qb1 Qbzt Qbwt Qbey QaaB QamL Qaog QrW QaWR Qaa QJ Qao Qaf QG QWv Qc5 QaGX Qblv QQ QN QT Qays Qab Qau Qaj QA3 Qam QdH QY QJh Qad6 QCz.
Open Scope N_scope.
Local Opaque evaluate.

Import QaOZ Qaw QvL Q7b QbU QYb QW2 QaLj Qdd Qb1 QWv QMk QMC Q5T.
Import QaQ QfD Qai QdE Qa9D Qa6W QvS.
Import Qe6 QcL0 Qbct QaW QbZf.
Open Scope N_scope.
Definition Y3j {F}(start:state 64 F)lower:=forall prep en,
reached QG.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep YaX en ->Yx en=Yx prep ->
lower+1<=clock(snd(evaluate(preparation,prep))) ->YbYi en.

Theorem YhWj input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YbIG start(lower+1) ->Y7x start(lower+1) ->
Ybjl start(lower+1) ->Y3j start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same ClockEnd ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
split.
2:{ pose proof(Yn _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(YaN _ _ _ _ ToEntry)as Bound.
destruct(YgOl entry(YgOm entry(lower+1) (N.le_trans _ _ _ ClockEnd Bound)
(Writers prep en entry At Step Same Visit)))as(Cat & Gate & J & Dt & W).
exact(YfSY input ctxt s0 k entry D(Yn _ _ _ _ _ _ At ToEntry)Cat Gate J Dt W). }
exact(YeSK input ctxt s0 k prep en lower ev msg te count D U P
(Ydma start(lower+1)M(Yad _ _ _ D)U P Catalog Create)
At Time Same Active Msg Te Cnt Pos).
Qed.
End QaY9.

Module QjQ.
Import Lia.
Import Base.
Import string.
Import mlstring.
Import panSem panProps.
Import QG QJ Qaf QfU Qao Qag QbRN QZc QcT Qer Qeo QaV QaW Qc5 QQ Qai.
Local Open Scope N_scope.
Local Opaque evaluate.

 
Definition setter_tables_from {F}(start:state 64 F)(c:N):Prop:=
forall en r fin,reached QG.entry_call start YaF en ->
evaluate(YaF,en)=(r,fin) ->Yaf r ->c<=clock fin+1 ->
forall site s xs b ls rt,reached YaF en site s ->YJ site(strlit "htab_set")xs ->
QJ.entry_call s(strlit "htab_set")xs b ls rt ->c<=clock s ->
forall field h tab key,YDl(set_locals ls(dec_clock s))field h tab key ->
Ya2y(set_locals ls(dec_clock s))tab \/YaZt(set_locals ls(dec_clock s))tab.

 
Definition Yc9i {F}(start:state 64 F):Prop:=
forall lower,YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1).

Lemma setter_tables_up {F}(start:state 64 F)c d:
c<=d ->setter_tables_from start c ->setter_tables_from start d.
Proof.
intros Le H en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter Time.
exact(H en r fin At Run Flow ltac:(lia)site s xs b ls rt Hit Here Enter ltac:(lia)).
Qed.

Lemma YiU {F}(start:state 64 F)c:setter_tables_from start c ->setter_tables_from start(c+1).
Proof. exact(setter_tables_up start c(c+1)ltac:(lia)). Qed.

Lemma setter_tables_untimed {F}(start:state 64 F)c:
YdO1 start ->setter_tables_from start c.
Proof.
intros H en r fin At _ _ _ site s xs b ls rt Hit Here Enter _.
exact(H en site s xs b ls rt At Hit Here Enter).
Qed.
 
Coercion setter_tables_untimed:YdO1 >-> setter_tables_from.

Lemma YbY7 {F} root(en fin s z:state 64 F)r q p:
evaluate(root,en)=(r,fin) ->reached root en p s ->evaluate(p,s)=(q,z) ->clock fin<=clock z.
Proof. intros Run Hit Inner;pose proof(YaN _ _ _ _ Hit)as T;rewrite Run,Inner in T;exact T. Qed.

Lemma YeDO {F} root(en s z:state 64 F)q p:
reached root en p s ->evaluate(p,s)=(q,z) ->clock(snd(evaluate(root,en)))<=clock z.
Proof. intros Hit Inner;pose proof(YaN _ _ _ _ Hit)as T;rewrite Inner in T;exact T. Qed.

Lemma YerR {F} root(en fin s:state 64 F)r p:
evaluate(root,en)=(r,fin) ->reached root en p s ->clock fin<=clock(snd(evaluate(p,s))).
Proof. intros Run Hit;pose proof(YaN _ _ _ _ Hit)as T;rewrite Run in T;exact T. Qed.

 
Lemma call_above_exit {F} root(en fin s:state 64 F)r site f xs b ls rt:
evaluate(root,en)=(r,fin) ->reached root en site s ->YJ site f xs ->
QJ.entry_call s f xs b ls rt ->clock fin+1<=clock s.
Proof.
intros Run Hit Here Enter.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[q z]eqn:E.
pose proof(YbY7 _ _ _ _ _ _ _ _ Run(YbQ _ _ _ _ _ _ _ _ _ Hit Here Enter)E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Z;change(clock z<=clock s-1)in Z.
destruct Enter as(vs & _ & _ & Tick);lia.
Qed.

Lemma timed_setter_frames {F}(start en fin:state 64 F)r c addr:
setter_tables_from start c ->reached QG.entry_call start YaF en ->
evaluate(YaF,en)=(r,fin) ->Yaf r ->c<=clock fin+1 ->
Yc6L en addr.
Proof.
intros Sites At Run Flow Exit site s xs b ls rt Hit Here Enter field h tab key Fields;left.
pose proof(call_above_exit _ _ _ _ _ _ _ _ _ _ _ Run Hit Here Enter)as T.
exact(Sites en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter ltac:(lia)field h tab key Fields).
Qed.
End QjQ.

Module Qc63.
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
Import Qun QBa QbV QfD QvX.
Import Qab QZ Qc5 QaaB QYb.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QWv QaMH QacV QatU Qaop.
Import QN5 QabH Qmc QVl QaOZ Qdd Qaw.
Import Qajz Qag6 Qj6 QtS Qpp.
Import QiN QaaB QYb QA3 Qeo QZc.
Import Qe6.
Definition YkTV {F}(start en:state 64 F):=forall ev rec msg,
reached QG.entry_call start YaX en ->Ypc en ev rec ->
w2n rec+104<=w2n ev ->YdJ ev ->scratchStart<=w2n rec ->
w2n msg+176<=scratchStart ->Yj en ev 112=panSem.Word msg ->Y7 en ->YdrB en ev rec.
End Qc63.

Module QtY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qfm Qqu QdA Qk7 Qa1 Qbj QbQ QbE Qa5 QaQ Qcy Qai QaH Qq5 Qe6 Qfg Qeo QJ Qlc Qcx QN QpU QG Qay.
Import QiS.
Import QaFU QV4 QaR QcY.
Import Qan.
Import Qxg Qmz QqV QGU.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.


Lemma Yj1D {F}(P:state 64 F->Prop)head x:
live_history P head x ->live_history(fun u=>P u /\live_history P head u)head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run(conj La H)_).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.

Definition payment_packet {F}(start:state 64 F)bs tx msg fence first x:=
Yt4 start x /\YrE x msg /\Yrv x bs tx msg fence first /\YtQ x.

 
End QtY.

Module Qje.
Import Qkc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfm Qku Q8w Qas Qgw Qk7 Qia Qfq QeJ QaK Qdi Qa1 Qbj Qca Qak Qcc QaE Qaj Qc6 QaD QbE Qa5 QQ QaQ QbS Qcy Qab Qkv Qxg Qai QaH QcO Qzr Qsl Qq5 Qe6 Qfg Qeo Qor QJ Qac Qag Qv0 Q3O Qs3 QV4 QqV Qmz QGU Qi0 QB7 QcY Qaa QN QpU QG Qay Qbh.
Import QiS.
Import QtY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Protected.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Definition Yhu(x:state 64 F) :=
forall ev rec tail,YaK x ev rec tail ->
Yfm bs pl rows n bo arr tx log buf msg fence first x((ev,rec)::tail).
Definition YqW(x:state 64 F) :=
Yt4 start x /\YrE x msg /\Yrv x bs tx msg fence first /\YtQ x /\
Yhu x.
End Protected.

 
Lemma Ybll(start x a u y:S)root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first:
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
nested_frames root stack((ev,rec)::tail) ->spill_chain x ev rec((ev,rec)::tail) ->
launch_chain start x root rec stack ->xinv ev rec tail l u ->YdV a u ev rec ->
Yfm bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) ->
Yhu bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Entry End Time Nest Spill Launch Xu Obs Su.
pose proof(Yhz u y root stack ev rec tail l Nest(f_equal(@Yx _)End)(f_equal(@memaddrs 64 _)End)Xu)as Xy.
assert(O:YdV x y ev rec).
{ intros addr A;rewrite(f_equal(@memory 64 _)End:memory y=memory u),<- (f_equal(@memory 64 _)Entry:memory a=memory x);exact(Obs addr A). }
pose proof(proj1(proj1 Xy))as(Ey & Cy & _).
destruct(YTB start x y root stack ev rec tail Nest Spill Launch Time O)as(Sp & _).
intros e r rest(E' & R' & C').
unfold YD in Ey;rewrite Ey in E';injection E' as <-;rewrite Cy in R';injection R' as <-.
pose proof(Ylb y ev rec _ Sp _ C')as Eq;injection Eq as <-.
exact(YiB bs pl rows n bo arr tx log buf msg fence first u y _ End Su).
Qed.

Theorem YgHz input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
Yer a op ->eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,u) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YqW start bs pl rows n bo arr tx log buf msg fence first x ->
Yhu bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Price Fetch Call Before After(Full & Old & Owned & Order & Store).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Full as((ev & rec & tail & root & stack & Exec & Nest & Spill & Launch & _) & Pack).
pose proof(proj1 Exec)as(E & Cur & _).
assert(Cx:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(Pack ev rec tail Cx)as((l & X) & _).
assert(Ca:YaK a ev rec tail).
{ pose proof(f_equal(@globals 64 _)Entry:globals a=globals x)as G.
unfold YaK;rewrite G;exact(conj E(conj Cur(Yim x a ev rec _(f_equal(@memory 64 _)Entry)Spill))). }
pose proof(Yhz x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj2(proj1(Yir start x bs tx msg fence first Full Old Owned))ev rec tail Cx)as R.
pose proof(Yk0 x a bs tx msg fence first _(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)R)as Ra.
pose proof(Ylm9 input ctxt s0 k a u root stack ev rec tail op l bs pl rows n bo arr tx log buf msg fence first
D Site Price Fetch Ma Nest Xa Call Before After Ra Ca(YD6 x a Entry Order)
(YiB bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx)))as Su.
destruct(Yz0 x a bs tx msg fence first Entry Owned)as(owns & Rt & _).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Hi & _).
pose proof(YD6 x a Entry Order)as Ord.
pose proof(fun Q=>YcuJ input ctxt s0 k a u root stack ev rec tail op hp l Q D Site Price Fetch Ma Nest Xa Hp Hi Ca Call)as Step.
destruct(Step(Yaup msg)(conj(YxI x a msg Entry Old)Ord))as(Xu & Obs & _).
exact(Ybll start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Time Nest Spill Launch Xu Obs Su).
Qed.

Section Prefix.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=YqW start bs pl rows n bo arr tx log buf msg fence first.
Definition Y8v(Live:S->Prop):=
forall x,live_history Live head x ->Yal Yap x=true ->
lower+1<=clock x ->payment_packet start bs tx msg fence first x.
Definition Yah3(Live:S->Prop):=
forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<=clock y ->source_work YI YU(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->
(YbM(dec_clock x)y j ->Yhu bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u(op:word 8),let a:=Ybj(Ya2(dec_clock x))pc in
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->
~Yer a op ->Yhu bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.

Theorem YWo input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(lower<=clock head ->YqW start bs pl rows n bo arr tx log buf msg fence first(YcY head)) ->
Y8v start head lower bs tx msg fence first Live ->
Yah3 start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
forall z,live_history Live head z ->Yal Yap z=true ->lower<=clock z ->
Yhu bs pl rows n bo arr tx log buf msg fence first z.
Proof.
intros D start At Before After Seed Packets Steps z History On Time.
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(proj2(proj2(proj2(proj2(Seed Time))))).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Qcy.YeF x Enabled)as(w & Guard & NZ & Cl).
destruct(Packets x Previous Enabled ltac:(lia))as(Full & Stack & Owner & Order).
assert(Old:YqW start bs pl rows n bo arr tx log buf msg fence first x)
by exact(conj Full(conj Stack(conj Owner(conj Order(IH Enabled ltac:(lia)))))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YaQ YI YU(dec_clock x))as(j & W).
destruct(Steps x y j Past Enabled Run On Time W Lx Previous(Ly On)Old)as(Clean & Other).
destruct(classic(YbM(dec_clock x)y j))as[Finish|NC];[exact(Clean Finish)|].
destruct(Ynt _ _ _(proj1 Mi)Run W)as[Finish|(pc & u & op & cost & Pc & Fetch & Call & _ & End & _)];[contradiction|].
pose proof(YlC _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=Ybj(Ya2(dec_clock x))pc)in *.
destruct(classic(Yer a op))as[Price|Rest].
+ exact(YgHz input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op D Site eq_refl End ltac:(lia)Price Fetch Call Before After Old).
+ exact(Other pc u op NC Pc Site Fetch Call End Rest).
Qed.

Theorem Yc2O input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(lower<=clock head ->YqW start bs pl rows n bo arr tx log buf msg fence first(YcY head)) ->
Y8v start head lower bs tx msg fence first Live ->
Yah3 start head lower bs pl rows n bo arr tx log buf msg fence first Live ->
YaxM start head lower bs tx msg fence first Live pl rows n bo arr log buf /\
YaQN start head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At Before After Seed Packets Steps.
apply(Yll0 start head lower bs pl rows n bo arr tx log buf msg fence first Live);[lia|].
intros z _ On Time _ History.
exact(YWo input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D At Before After Seed Packets Steps z History On Time).
Qed.

Theorem YeRC input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->
cut<=clock head+1 ->YmQ head ->Y15 head ->YHx head ->
(YmQ(YcY head) ->YHx head ->
forall ev rec tail,YaK(YcY head)ev rec tail ->
Yfm bs pl rows n bo arr tx log buf msg fence first(YcY head) ((ev,rec)::tail)) ->
YqW start bs pl rows n bo arr tx log buf msg fence first(YcY head).
Proof.
intros D start At U P Low Root RootPlace Seed Head.
pose proof(Ye8g start(YcY head)Root
(YbTM input ctxt s0 k cut head D U P At ltac:(lia)Root RootPlace))as Bank.
specialize(Head Root Seed).
split;[|split;[exact(YbNq head msg Root Seed)|]].
2:{ split;[|exact(conj(YgOF head Root Seed)Head)].
destruct Bank as(ev & rec & tail & root & stack & Exec & _ & Spill & _).
pose proof(proj1 Exec)as(E & Cur & _).
destruct(Head ev rec tail(conj E(conj Cur Spill)))as((ws & item & _ & _ & _ & Tables) & _).
exact(YgyU head bs tx msg fence first _ Root Seed Tables). }
refine(Ye2T start(YcY head)Root Bank _).
intros ev rec Ev Cur.
destruct Bank as(e & r & tail & root & stack & Exec & _).
pose proof(proj1 Exec)as(A & C & _).
unfold YD in Ev,A;rewrite Ev in A;injection A as <-;rewrite Cur in C;injection C as <-.
destruct(Seed ev rec Ev Cur)as(l & Packet & Place & Slot & _).
exists l;split;[exact Exec|split;[split;[exact Packet|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Place|exact Slot]]].
Qed.
End Qje.

Module Qvb.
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
Import Qig QlV QcH Qht Qas QY Qah QR6 Qbj Qcc QaU Qba Qnz Qbk Qaf QJ Qcn Qmz Qje QB7 Qiv Q6C QN Qaq QG Qaz QajU.
Open Scope N_scope.
Local Opaque evaluate.

Local Example loop_after_setup:
Ye0 Yd6 Ya5v YbUp Ycc=false.
Proof. vm_compute;reflexivity. Qed.

Lemma Yjy1 input ctxt s0 k sys ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycc sys ->
FLOOKUP(globals sys)(strlit "ws")=Some(ValWord ws) ->
Yba start ws /\exists kb,
FLOOKUP(globals sys)Yd2=Some(ValWord kb) /\w2n kb+128<=w2n ws.
Proof.
intros D start Root Ws.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe loop_after_setup Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _ C _ _ Visit)as Cs.
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)_ st _ sys Cs(proj2 ws_pointer_after_init)From))in Ws.
split.
2:{ destruct(YdCu input ctxt s0 k st D Visit)as(key & world & Named & Other & Room).
exists key;split;[|rewrite Other in Ws;injection Ws as <-;exact Room].
rewrite(proj2(Yam _ _(proj1(proj2(proj2 evm_startup_checks)))Yec st _ sys Cs eq_refl From));exact Named. }
destruct(Y3A input ctxt s0 k st D Visit)
as(hp & other & bs & item & _ & _ & _ & _ & _ & Work & (Name & _) & _).
rewrite Ws in Name;injection Name as <-;exact Work.
Qed.

Local Opaque guestAst Yi.

Theorem YdME input ctxt s0 k x child rec frames bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start Ycc x ->
YaK x child rec frames ->w2n bs<=w2n log ->
YqW start bs pl rows n bo arr tx log buf msg fence first x ->
exists ws kb,Yba start ws /\
FLOOKUP(globals x)Yd2=Some(ValWord kb) /\
YiP x bs pl rows n bo arr tx log buf msg fence first ws kb(YnT x((child,rec)::frames)).
Proof.
intros D start builder Site C Before(Full & Floor & Own & Order & Store).
pose proof(Store child rec frames C)as Entry.
destruct(proj1 Entry)as(ws & item & Loc & Placed & Cache & Group).
pose proof Group as(hp & o & f & w & H & Al & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof Cache as(top & _ & _ & _ & _ & Name & (_ & Tab) & _ & Room & Ready).
destruct(Yjy1 input ctxt s0 k x ws D Site Name)as(Work & kb & Key & PW).
pose proof(YlI bs ltac:(lia))as KeyLo.
assert(WS:w2n ws+40<=w2n bs).
{ pose proof Placed as(lo & hi & _ & tab & bound & kinds & live & child0 & Slot & End & _).
unfold Yj in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
lia. }
assert(Band:forall b len,YnD ws item b len ->
w2n ws<=w2n b /\(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b)).
{ intros b len[(-> & ->)|Seg];[lia|].
pose proof(YQV x top item Ready b len Seg).
split;[lia|exact(proj1(Loc b len Seg))]. }
exists ws,kb;split;[exact Work|split;[exact Key|]].
refine(YKY x bs pl rows n bo arr tx log buf msg fence first _ ws item kb Entry _
(proj2(proj1(Yir start x bs tx msg fence first Full Floor Own))child rec frames C)Before _).
- destruct Own as(owns & Rt & All).
exists owns;split;[exact Rt|].
intros p r J b len A;exact(conj(All child rec frames C p r J b len A)(Floor child rec frames C p r J b len A)).
- refine(YNO x ws item kb bs pl rows n bo arr tx log builder msg fence first Cache _ _ Group).
+ intros b len R;specialize(Band b len R);unfold YS;lia.
+ intros b len R;specialize(Band b len R);unfold YS;lia.
Qed.
End Qvb.

Module QuD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qgj Qmp Qkm BBCopy QvT QtF QsN QdA Qau Qb8 Qaj QuX QQ Qai QvQ Qgd Qwo QN Qk8 QG Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Lemma Yj7W input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->Yp0 start lower ->
YbME start lower ->Ybhg start lower ->Yeb9 start lower.
Proof.
intros D start U P Warm LightSites Launch Memory head x y j At Past On Step Next Cut Bx W pc u op a
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena.
destruct(classic(YMw a(w2n op)))as[Light|Heavy].
{ apply(YaNB _ _ _ _ _ Bx Step Ey P2).
intros ev rec Ex Pb Fr Gap.
exact(YgCy input ctxt s0 k lower D U P Warm LightSites head x y j At Past On Step Next Cut Bx W
pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Light ev rec Ex Pb Fr Gap Arena). }
assert(Other:~List.In(w2n op)[84;93;59;63;49;71]).
{ intro I;apply Heavy;unfold YMw.
repeat destruct I as[E|I];try contradiction;symmetry in E;tauto. }
pose proof(Yhud(dec_clock x)y j pc op AS NC Pc Fetch N1 N2 NK Other)as Cases.
unfold Yhly in Cases;rewrite !List.in_app_iff in Cases.
assert(NCp:~(List.In(w2n op)[60;55;57;62;94;82;83] /\YdU(dec_clock x))).
{ intros([E|I] & C);[apply Heavy;unfold YMw;assert(Ca:YdU a)by exact C;symmetry in E;tauto|exact(Skip(conj I C))]. }
destruct Cases as[I|[I|[I|I]]].
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+ apply in_or_app;left;exact I.
+ intro C;exact(NCp(conj I C)).
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+ apply in_or_app;right;exact I.
+ intro C;apply Heavy;assert(Ca:YdU a)by exact C;unfold YMw;tauto.
- exfalso;apply Heavy;unfold YMw;destruct I as[E|[E|[]]];symmetry in E;tauto.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(classic(YbL start y))as[Done|Missing];[exact Done|].
refine(Ykky _ x a y lower M(Qau.Yad _ _ _ D)U P Cut Site eq_refl _ _ Bx _).
+ rewrite Body,Ey;exact(N.le_refl _).
+ pose proof(evaluate_clock _ _ _ _ Step)as T0;change(clock(dec_clock x))with(clock x-1)in T0;lia.
+ intros ev rec tail root stack Chain Current Nest Buf.
destruct(Launch head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I
ev rec tail root stack Chain(Yei x a ev rec eq_refl Current)Nest Buf)as[Keep|(Pub & _)].
* exfalso;apply Missing;apply(YaNB _ _ _ _ _ Bx Step Ey P2).
intros e r Ex _ _ _.
pose proof Current as((V0 & R0 & _) & _);pose proof Ex as((V & R & _) & _).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym R)R0)as Q;injection Q as ->;exact Keep.
* rewrite Ey;exact Pub.
Qed.

Import QtC.
Lemma Ybig input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ymi start lower ->Yp0 start lower ->
YAs start lower ->YzN start lower ->Ybhg start lower ->
YbCG start lower /\payment_rejected start lower.
Proof.
intros D start U P Warm Sites Paid Cr Memory.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2 Sites))))))as Core.
pose proof(YbvW input ctxt s0 k lower D U P Warm Core Paid Cr)as Launch.
pose proof(Yj7W input ctxt s0 k lower D U P Warm Sites Launch Memory)as DR.
pose proof(Yk5n input ctxt s0 k lower D M U P Warm(YjN5 _ _ Cr))as Fields.
pose proof(Yk5N _ _ M(Yk5O input ctxt s0 k lower D M U P
(Yk5f _ _ M Fields)))as W4.
pose proof(YaWT _ _(YanS _ _ _ Core))as B1.
pose proof(Yg3C _ _ Paid)as G2.
split.
{ exact(YkgE input ctxt s0 k lower D U P(YdNk _ _(Ydoy _ _ B1))Warm
(Yk5h input ctxt s0 k lower D U P B1 Warm G2
(selected_call input ctxt s0 k lower D U P B1 Warm G2
(Yiii input ctxt s0 k lower D U P Warm W4 DR)))). }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena I Missing.
assert(Cases:(w2n op=244 \/w2n op=250) \/w2n op=242 \/w2n op=241 \/(w2n op=240 \/w2n op=245)).
{ unfold Ynv in I;cbn[List.In]in I;intuition congruence. }
destruct Cases as[E|[E|[E|E]]].
- refine(YgGB input ctxt s0 k lower D U P(YdNk _ _(Ydoy _ _ B1))Warm
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(Yg3q input ctxt s0 k lower D U P B1 Warm G2
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(Yg3p input ctxt s0 k lower D U P B1 Warm G2
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(YfKP input ctxt s0 k lower D U P Warm W4
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
Qed.
End QuD.

Module Qmm.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.
Import QpE.
Import Qvs Qk6.
Import QoW.
Import QU.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaQ QJ Qbj.
Import Qa1.
Import Parameters.
Import SourceSemantics.
Import Qbp.

Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai Qqu QdA BBCopy.
Import Qk6 QpE QoW QhR QiF.
Import SourceSemantics Parameters.
Import QkB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YbM1(start:state 64 HostMemory.HostMemory)lower:=
forall head x y,reached QG.entry_call start driver head ->
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
lower<clock y ->Yq7 head(clock y) ->YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
YbHo(dec_clock x)y j ->YAz y base /\YDJ x y credit.




Definition YeVv(start:state 64 HostMemory.HostMemory)lower:=
forall head x,reached QG.entry_call start driver head ->QbE.driver_prefix head x ->
Yal Yap x=true ->lower<clock x ->Yagv x.

 



Lemma YdLi(head:state 64 HostMemory.HostMemory)low high:
low<=high ->Yq7 head low ->Yq7 head high.
Proof. intros Le P x Past On Time;exact(P x Past On ltac:(lia)). Qed.

Theorem YgKJ input ctxt s0 k lower cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=cut ->YbM1 start lower ->YeVv start lower ->
forall head,reached QG.entry_call start driver head ->
Yln(Qcy.YcY head) ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->YbL start x) ->
Yq7 head cut.
Proof.
intros D start U P Low Debits Blocks head Root Seed Banks.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Go:forall n c,clock head<=c+n ->cut<=c ->meter_steps head c).
{ induction n as[|n IH]using N.peano_ind;intros c Span Le.
- intros x y Past On Run Next Time.
pose proof(YaH _ _ _ _(Ycf head y
(QbE.prefix_next head x y Past On Run)));lia.
- pose proof(Ybhm head(c+1)Seed(IH(c+1)ltac:(lia)ltac:(lia)))as Prev.
refine(Ygku start head lower c M(Yad _ _ _ D)Root U P ltac:(lia)
(fun x Past On Time=>Banks x Past On ltac:(lia))_).
refine(YdfF input ctxt s0 k head c D M Root
(fun x Past On Time=>Blocks head x Root Past On ltac:(lia))_).
intros x y Past On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
exact(Debits head x y Root Past On Run Next ltac:(lia)
(YdLi head(c+1) (clock y)ltac:(lia)Prev)Bank Arena base credit Meter Cap j Work Pending). }
exact(Ybhm head cut Seed(Go(clock head)cut ltac:(lia) (N.le_refl _))).
Qed.

 
End Qmm.

Module QyQ.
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
Import Qig QlV QcH Qht Qas QY Qah QR6 Qbj Qcc QaU Qba Qnz Qbk Qaf QJ Qcn Qmz Qje QB7 Qiv Q6C QN Qaq QG Qaz QajU.
Import QcF Qk6 QaQ QbE Qa5 Qcy Qc8 Qae Qvb QQ Qaa Qdo Qgt Qqu.
Import SourceSemantics Parameters.
Open Scope N_scope.
Local Opaque evaluate.

Local Example loop_after_block_setup:
Ye0 Yd6 Ya5v YbUp Ycc=false.
Proof. vm_compute;reflexivity. Qed.

 
Theorem YdAO input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycc s ->Yagv s.
Proof.
intros D start Root.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe loop_after_block_setup Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _ C _ _ Visit)as Cs.
destruct(YaBQ input ctxt s0 k st D Visit)as(hp & _ & Hi & bs & tab & B & _ & _ & Gap & End & _).
exists bs;split.
- rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B.
- change(w2n Yy)with scratchStart in Hi;lia.
Qed.
End QyQ.

Module QyR.
Import QY.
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
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Import Qp2 Qji QcY Qa5 QbE QKR.
Import Qk7 QM3 QlO Qpf Qcf QcL Qaw Qu9 Qmc Qdd Qc6 QAf QhJ QKw QhG QhL QdX Qam QZ Qak QQ QbF Qbq QQ8 Qab QbB QaF QaJ.
Import QZg Qeo QbQ Qapq Qet Qah8 QMG Qdz QbZ Qao Qns QcbG QdC ProtectedGlobal Qa2 QaZ Qay QaH QdH.
Import lemmas.
Import QBa QbV QvX.
Import Qeq Qrd QwK QY QN QT Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qap QaF.
Import QEw QeG Q9k ProtectedGlobal Qah QkT Qa6F QU Qab Qae Qad QzA QaA Qak QQ.
Import Parameters.
Import QbA Qa7V Qa3Y QaK QaUY Qbtx.
Import QLP QdH Qay QaH Qb1 Qm3 QhH QaV Qs9 Qag QeG Qav QKw QdW QcW QbZ.
Import QmS Qv5 Qd1 Qbr Qbe Qcv QaN Qao Qbv QiU.
Import QZg Qeo QbQ QmT Q41 QjD Qel.
Import QapF Qtz Qga Qet.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YaGU {F}(s:state 64 F)ev:=Yj s ev 32=panSem.Word(n2w 0).
Lemma YcPf {F}(s t:state 64 F)ev:Yx t=Yx s ->YaGU s ev ->YaGU t ev.
Proof. intros E L;unfold YaGU,Yj in *;rewrite(f_equal fst E:memory t=memory s);exact L. Qed.
Lemma Yequ {F}(s t:state 64 F)ev:(forall i,Ymm i ->Yj t ev i=Yj s ev i) ->
YaGU s ev ->YaGU t ev.
Proof. intros K L;unfold YaGU;rewrite K by(unfold Ymm;auto);exact L. Qed.



Lemma Ykm3 {F}(s t:state 64 F)child rec ret:
mapped s ->Ybd s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG child ->w2n rec+104<=w2n child ->YjC s child ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YaGU s child ->YaGU t child.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run P;destruct(Yag8 s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_ & Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold YaGU,Yj in *;rewrite Fields by auto;exact P.
Qed.

 
End QyR.

Module QbT5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QQ QN QJ QchF Qy7 QfU QRT QND QaMd QrV QZ Qce QkV QaJ QaF Qbr Qbv QaE Qak Qbq Qap ProtectedGlobal Qah QY QU Qab QaGt QbF QbU Qac.
Open Scope N_scope.
Local Opaque evaluate Yi YaF.
Lemma Yc2l {F}(en:state 64 F)ev rec a:
Yi9 ev rec[] ->scratchStart<=w2n rec ->
List.In a(Ybx9 ev rec) ->
scratchStart<=w2n a /\forall i,List.In i[48;56;80] ->a<>(ev+n2w i)%w.
Proof.
intros((Floor & Roof & Align) & Gap & Tail)Low InA.
change(w2n ev+280<=2965299200)in Roof.
destruct InA as[<-|[<-|[<-|[]]]];split.
all:try(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
all:intros i[<-|[<-|[<-|[]]]]E;apply(f_equal w2n)in E;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YivP {F}(en:state 64 F)ev rec msg cap:
mapped en ->Yi9 ev rec[] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->
w2n msg+176<=scratchStart ->
forall q,YeoG q=true ->YdX YaF en(fun s=>root_credit s ev rec cap)q.
Proof.
intros M Geo Low Ev Link Ext q Mark;pose proof(proj1 M)as C.
destruct q;cbn[YeoG]in Mark;try discriminate Mark.
intros s r t At Live Run Flow;pose proof(YKN _ _ _ _ _ Run Flow)as ->.
destruct(Yhdf _ _ s t Run)as(dst & v & m & Dest & V & _).
pose proof(proj2(Ybi s t _ _ Run))as Gl.
apply(YbOO s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct(Yc2l en ev rec a Geo Low InA)as(Floor & Apart).
unfold Yavh in Mark;apply orb_true_iff in Mark as[Msg|Frm].
- destruct(YKT YVO YnV dispatch_writer_exclusion YaF
FEMPTY dispatch_message_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as(w & ->).
apply(proj2(proj2(YbE s t _ _ dst w Dest V Run))).
exact(proj1(Yepm en s ev msg a _ _ dst(ValWord w)C Ev
(Yca en ev 112 M(proj1 Geo)ltac:(lia)eq_refl)Link Ext Floor At Msg Dest V)).
- destruct(YKT Y3e YnV dispatch_frame_nested YaF
FEMPTY dispatch_frame_shapes en s _ _ C ltac:(intros k sh Bad;discriminate Bad)At Frm v V)as(w & ->).
apply(proj2(proj2(YbE s t _ _ dst w Dest V Run))).
destruct(YaqU _ _ Frm)as(i & Inside & Da);rewrite Da in Dest.
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _ C dispatch_keeps_ev At))as Same.
change(eval s(Yfl(strlit "ev")i)=Some(ValWord dst))in Dest.
rewrite(Ydy s _ ev i(eq_trans Same Ev))in Dest;injection Dest as <-.
apply Apart;cbn in Inside|-*;tauto.
Qed.
End QbT5.

Module QdGx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qah Qdd QVl QdH Qmc QhJ Qaf QabH Qao QJ QN QG.

Open Scope N_scope.
Local Definition YcNi:=strlit "cur_cont".
Local Definition Yen3:=enabled(YEu YcNi).

Local Example depth_record_frame_checked:
forallb(entry_ok YcNi Yen3)(functions guestAst)=true /\
keeps_key YcNi Yen3 YaX=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem Yirt {F}(start entry caller:state 64 F)site args:
code start=Yi ->
reached QG.entry_call start YaX entry ->
reached YaX entry site caller ->YJ site(strlit "compute_jumpdests")args ->
Yasg(globals caller).
Proof.
intros Code At LocalVisit Here.
pose proof(YN _ _ Code _ _ At)as EntryCode.
destruct(YFU start entry Code At)as(_ & rec & Current & Cap).
destruct depth_record_frame_checked as(Table & Body).
pose proof(proj2(Yam YcNi Yen3 Table YaX entry _ _
EntryCode Body LocalVisit))as Same.
assert(Observe:Ya3K site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
unfold YcNi in Same.
exists rec;split;[now rewrite Same|].
exact(YaGC entry caller(w2n rec)site EntryCode Cap LocalVisit Observe).
Qed.
End QdGx.

Module QclL.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem panProps.
Import QdGx Qag6 QacV Qajz Qj6 QtS Qpp QZ Qap Qc7 Qcc QaMd QrV QQ Qbq QJ QN Qac Qab QG QdH QfU Qaa Qao Qbv Qmc Qdd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YfOq {F}(start depth en:state 64 F)ev rec cap:
mapped start ->reached QG.entry_call start YaX depth ->
reached YaX depth YaF en ->Yi9 ev rec[] ->
forall site args,YJ site(strlit "compute_jumpdests")args ->
YcC YaF en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args.
Proof.
intros M Depth Inside Geo site args Here s b ls rt r t At Live Enter Run Flow.
pose proof(Yn _ _ _ _ _ _ Inside At)as Visit.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Depth Visit))as Ms.
destruct(Yirt start depth s site args(proj1 M)Depth Visit Here)as(actual & Cur & fp & sp & Fp & Sp & Range).
rewrite(proj1(proj2(proj1 Live)))in Cur;injection Cur as <-.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs & _ & Look & _);rewrite(proj1 Ms)in Look.
exfalso;exact(YmM 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock s))t ex(proj1 Ms)Run). }
destruct(Yaqc s t args b ls rt v Ms Enter Run)as(len & -> & Len & Fit).
destruct(Y2X(set_locals ls(dec_clock s))t len fp sp v(proj1 Ms)Len Fit Fp Sp(proj1 Range)Run)
as(bm & _ & _ & End & Globals & Keep).
apply(YbOO s t ev rec cap Live).
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- rewrite Globals,FLOOKUP_UPDATE;reflexivity.
- intros a Cases;apply Keep;right.
destruct Geo as((_ & Roof & _) & Gap & _);change(w2n ev+280<=2965299200)in Roof.
destruct Range as[Order Limit];destruct Cases as[<-|[<-|[<-|[]]]];
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QclL.

Module Qccp.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QcL QdC QcB Qai Qaw QdH QG QJ QN QQ Qax.
Open Scope N_scope.
Definition Yirr(p:prog 64):=match p with
|Seq panLang.Skip(Dec m One _(Dec t One _ _))=>bool_decide(m=strlit "msg") &&bool_decide(t=strlit "te")
|_=>false end.
Theorem YhhQ {F}(start en:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaX en ->lower<=clock en ->Y7 en.
Proof.
intros M B U P At Cut.
refine(YkX Yirr start en YaX lower _ _ _ _ _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- reflexivity.
- reflexivity.
- vm_compute;reflexivity.
- intros[];reflexivity.
- intros[]tail;reflexivity.
Qed.
End Qccp.

Module QdGy.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QbT5 QchF Qy7 QfU Qns Qagd Q9j QrV QaMd Qabr Qab Qbq Qce QJ Qac Qaa QT QN Qcr4 Qbv QQ QG Qbr QY QbU Qaf Qao Qax.
Open Scope N_scope.
Definition YgFE f:=Yme f && (Ybrx f ||Yajs f ||Ydst f).




Local Opaque evaluate Yi YaF.
End QdGy.

Module Qb4M.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QbT5 QchF Qy7 QfU Qns Qagd Q9j QrV QaMd Qabr Qab Qbq Qce QJ Qac Qaa QT QN Qcr4 Qbv QQ QG Qbr QY QbU Qao Qaf Qax.
Open Scope N_scope.
Import QdGy Qqv QHN QsF QhN Qyb Qd1 Qbe Qcv QcR Qao Qaf.
Definition YcRH(p:prog 64):=Yk6 p||YeoG p.
Definition Yf2w(p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>YivE p f|_=>true end.
Example funding_dispatch_plan:YeM YcRH YgFE YaF=true /\
List.forallb Yf2w(invariant_sites YcRH YaF)=true.
Proof. vm_compute;split;reflexivity. Qed.


Local Opaque evaluate Yi YaF.


Definition YgFy {F}(en:state 64 F)ev rec cap:=forall site f args,
List.In site(invariant_sites YcRH YaF) ->YJ site f args ->Yclq f=true ->
f<>strlit "compute_jumpdests" ->Yme f=true ->YcC YaF en(fun s=>root_credit s ev rec cap)site f args.
Theorem YgFD {F}(start en:state 64 F)ev rec msg cap:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaF en ->
Yi9 ev rec[] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->
w2n msg+176<=scratchStart ->YgFy en ev rec cap ->
(forall site args,List.In site(invariant_sites YcRH YaF) ->YJ site(strlit "compute_jumpdests")args ->
YcC YaF en(fun s=>root_credit s ev rec cap)site(strlit "compute_jumpdests")args) ->
YdX YaF en(fun s=>root_credit s ev rec cap)YaF.
Proof.
intros M Base Root Geo Low Ev Link Ext Writes Bitmap.
pose proof(path_mapped _ _ _ _ M Root)as Me.
apply(Ych0 YaF en _(fun x y=>YF2 x y ev rec cap)
YcRH YgFE YaF(proj1 funding_dispatch_plan)).
- intros site I Q;apply orb_true_iff in Q as[Pure|Store].
+ exact(Yc20 YaF en site ev rec cap(proj1 Me)Pure).
+ exact(YivP en ev rec msg cap Me Geo Low Ev Link Ext site Store).
- intros site f args I Allow Here;apply Bool.andb_true_iff in Allow as(Active & Cases).
destruct(Ybrx f)eqn:Fee.
+ unfold Ybrx in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f.
* exact(YgYs YaF en site args ev rec cap Me Geo).
* exact(YgYF YaF en site args ev rec cap Me Geo).
+ destruct(decide(f=strlit "compute_jumpdests"))as[->|NonBitmap];[exact(Bitmap site args I Here)|].
destruct(Yclq f)eqn:Remaining;[exact(Writes site f args I Here Remaining NonBitmap Active)|].
apply(YeTX YaF en site f args ev rec cap(proj1 Me)Active).
intros s b ls rt At Enter a InA;destruct(Yajs f)eqn:Read.
* pose proof(YN _ _(proj1 Me)_ _ At)as C.
pose proof(Yeh YY2 Yajs dispatch_readers_closed s f args b ls rt C Enter Read)as No.
split;intros e v st dst;[intros value R|intro R];
pose proof(YaT YY2 Yajs dispatch_readers_closed _(set_locals ls(dec_clock s))_ st C No R)as Bad;discriminate Bad.
* destruct(decide(f=strlit "memcpy"))as[->|Different].
-- assert(Check:Yf2w site=true)by(exact(proj1(forallb_forall _ _) (proj2 funding_dispatch_plan)site I)).
assert(Copy:YbXY site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];exact Check. }
apply Yepb in Copy;subst site;destruct Here as(_ & Eq);change(YbXW=args)in Eq;subst args.
exact(Yepc start s b ls rt a M Base(Yn _ _ _ _ _ _ Root At)Enter
(proj1(Yc2l en ev rec a Geo Low InA))).
-- destruct(Ya3Q f Cases)as[Fee'|Data].
++ change(Ybrx f=true)in Fee';congruence.
++ pose proof(YiwF f Data Different);congruence.
Qed.
End Qb4M.

Module Qccq.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QbT5 Qccp Qb4M QZc Qas6 QiN QabH QVl QaOZ Qmc Qdd QHN QO2 QdH QfU Qbq QaMd QrV QcB QdC Qab QZ Qac QQ QG QN QJ Qbv Qao Qaa Qaf Qaj Qau Qce Qah.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst YaF.
Lemma YkeC f:Yclq f=true ->f<>strlit "compute_jumpdests" ->List.In f YbBI.
Proof.
unfold Yclq;rewrite existsb_exists;intros(g & In & E)Other;apply bool_decide_spec in E;subst g.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto.
Qed.
Theorem YfqS input ctxt s0 k depth en ev rec cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Y7 depth ->reached QG.entry_call start YaX depth ->
reached YaX depth YaF en ->FLOOKUP(globals depth)(strlit "cur_cont")=Some(ValWord rec) ->
Yi9 ev rec[] ->scratchStart<=w2n rec ->
(forall a,List.In a(Ybx9 ev rec) ->Yc6L en a) ->YgFy en ev rec cap.
Proof.
intros D start Arena Depth Body Ptr Geo Low Tables.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Qau.Yad _ _ _ D)as Base.
pose proof(YN _ _(proj1 M)_ _ Depth)as C.
pose proof(Yn _ _ _ _ _ _ Depth Body)as Root.
destruct(YFU start depth(proj1 M)Depth)as(_ & actual & Current & Init).
rewrite Ptr in Current;injection Current as <-.
intros site f args I Here Class NotBitmap Active s b ls rt r t At Live Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root At))as Cs.
assert(G:forall key,List.forallb(entry_ok key Yme)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Keys;exact(Yao _ _ Keys(b,set_locals ls(dec_clock s))Cs
(Yzm _ _ Keys _ _ _ _ _ _ Cs Enter Active)r t Run). }
apply(YbOO s t ev rec cap Live(G _(proj1 active_writer_table)) (G _(proj2 active_writer_table))).
intros a InA;assert(Above:w2n rec<=w2n a).
{ destruct Geo as((_ & Roof & _) & Gap & _);change(w2n ev+280<=2965299200)in Roof;
destruct InA as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Order:Yf0 en a).
{ intros p u Seen Mark;pose proof(Yn _ _ _ _ _ _ Body Seen)as Hit.
destruct(YaGC depth u(w2n rec)p C Init Hit Mark)as(fp & sp & Fp & Sp & Bound).
split;[exists fp,sp;repeat split;try assumption;lia|exact(YbFB start depth u p M Base Depth Arena Hit Mark)]. }
exact(YbOE input ctxt s0 k en a(memory s a)D Root ltac:(lia)Order(Tables a InA)
site f args(YkeC f Class NotBitmap)Here s b ls rt r t At eq_refl Enter Run Flow).
Qed.
End Qccq.

Module QclM.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qccq Qb4M QZc QcT Qad QG QT QN QJ Qao QdH QfU QrV QQ QcB QKw Qaj Qau QpF QaMd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YgFH {F}(en:state 64 F) (ev rec:word 64):Prop:=
forall a,List.In a(Ybx9 ev rec) ->Yc6L en a.
End QclM.

Module QclN.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbT5 QND Q9j Qbq QaMd QrV Qbv Qag QQ QT Qd1 Qns Qabr QhN QdH QN QJ Qac Qab QZ Qak QaF QaJ Qc7 QcZ Q6n Qaf Qam QY QU Qbe Qcv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiTZ {F}(en:state 64 F)ev rec msg cap:
mapped en ->Yi9 ev rec[] ->scratchStart<=w2n rec ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
(forall site f args,YDU f=true ->Qao.YJ site f args ->
YcC YaX en(fun s=>root_credit s ev rec cap)site f args) ->
YdX YaX en(fun s=>root_credit s ev rec cap)YaX.
Proof.
intros M Geo Low Ev Link Ext Helpers.
refine(YxF YaX en _(fun s t=>YF2 s t ev rec cap)
YXo YaYj _ _ YaX direct_prepare_plan).
- intros p H;apply orb_true_iff in H as[Pure|Store];[exact(Yc20 _ _ _ _ _ _(proj1 M)Pure)|].
destruct(YaC4 _ Store)as[->|[->| ->]].
+ intros s r t At Live Run Flow;pose proof(YKN _ _ _ _ _ Run Flow)as ->.
pose proof(proj2(Ybi s t _ _ Run))as Gl.
apply(YbOO s t ev rec cap Live);try(now rewrite Gl).
intros a InA;destruct Geo as((_ & Roof & _) & Gap & _);change(w2n ev+280<=2965299200)in Roof.
refine(Ysh s t _ _ _(w2n ev+200) (path_mapped _ _ _ _ M At)
(Ydy s _ ev 200(proj1(proj1 Live)))_ Run a _).
* rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* destruct InA as[<-|[<-|[<-|[]]]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ exact(Yh4d YaX en ev rec cap Geo).
+ intros s r t At Live Run Flow;pose proof(YKN _ _ _ _ _ Run Flow)as ->.
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(YaQ9 en s ev msg(proj1 M)Ev(Yca en ev 112 M(proj1 Geo)ltac:(lia)eq_refl)Link At)as LocalMsg.
destruct(Yj s ev 72)as[w]eqn:Read.
pose proof(YeC s ev 72 w(proj1(proj1 Live)) (Yca s ev 72 Ms(proj1 Geo)ltac:(lia)eq_refl)Read)as Value.
destruct(YbE s t _ _ _ _(Ybc s _ msg(n2w 48)LocalMsg)Value Run)as(_ & _ & Keep).
pose proof(proj2(Ybi s t _ _ Run))as Gl;apply(YbOO s t ev rec cap Live);try(now rewrite Gl).
intros a InA;apply Keep;intro Eq;pose proof(proj1(Yc2l en ev rec a Geo Low InA))as Floor.
subst a;rewrite Yq in Floor by(unfold scratchStart in Ext;change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args H Here;apply orb_true_iff in H as[Help|Read];[exact(Helpers site f args Help Here)|].
apply bool_decide_spec in Read;subst f;intros s b ls rt r z At Fund(vs & _ & Lookup & _)Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as Cs.
assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
exact(YF2 s z ev rec cap(Ydf _(@YgZ F)
(Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z r Cs Run)Fund).
Qed.
End QclN.

Module Qcwy.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qns Qagd Q9j QrV QaMd Qbq Qce QJ Qac Qaa Qaf QN QT Qbv QQ Qao Qabr QhN Qd1 QHM Qam.
Open Scope N_scope.
Section Calls.
Variable spatial:funname->bool.
Variable writer_depth:nat.
Fixpoint funding_call_check(n:nat)(f:funname):bool:=
if Ybrx f then true else if Yme f && bounded_writers spatial writer_depth f then true else
match n with O=>false|S k=>match FLOOKUP Yi f with
|Some(_,(body,_))=>YeM Yk6(funding_call_check k)body|None=>false end end.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64)(cap:N).
Hypothesis M:mapped start.
Hypothesis Geo:Yi9 ev rec[].
Hypothesis Writers:forall site s f args b ls rt,reached root start site s ->YJ site f args ->spatial f=true ->
QJ.entry_call s f args b ls rt ->Yf2z b(set_locals ls(dec_clock s))ev rec.
Local Opaque evaluate Yi guestAst.


End Calls.
End Qcwy.

Module Qccr.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbT5 QND Q9j Qbq QaMd QrV Qbv Qag QQ QT Qd1 Qns Qabr QhN QdH QN QJ Qac Qab QZ Qak QaF QaJ Qc7 QcZ Q6n Qaf Qam QY QU Qbe Qcv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QclL Qccq QclM Qb4M QclN QaMd QbU QpF Qb1L QpM QJh QfU QaE QQ QG Qac Qab Qaa Qaj Qau Qb1 Qao QcB QdC.
Import Qcwy QAV QrW Qtg QXc Qbw Qce Qah QCx.
Definition YckP f:=YckL f ||bool_decide(f=strlit "acct_new") ||bool_decide(f=strlit "sk_make").
Definition YioU(p:prog 64):=match p with StoreByte a e=>YbHN a e|_=>false end.
Definition Yene p:=Yk6 p||YioU p||copy_mark p.
End Qccr.

Module Qa8J.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr Qi3 QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2 Qbl QLm.
Import QKQ Qakx Qsi QZ.
Definition YaZz {F}(s:state 64 F)msg:=Ybh s msg 40<=16777216 \/Yj s msg 40=panSem.Word(n2w 30000000).


Import QvR QAf Qai Qvm.
Lemma YkVt {F}(start last:state 64 F)msg:mapped start ->(forall s,clock last<=clock s ->reached QG.entry_call start Yjo s ->Ya s(strlit "msg")msg ->YapZ s msg /\YaZz s msg) ->
reached QG.entry_call start(YtD(strlit "process_message"))last ->Ya last(strlit "msg")msg ->
YaZz last msg.
Proof.
intros M Source At Msg;destruct(Ye9 _ _ _ _ _ _ ordinary_route_checked(proj1 M)At)as(entry & R & Steps).
pose proof(YaaC _ _ _ _ _ Steps)as Earlier.
change(follows_route(YqV++[seq_first;conditional_no])Yjo entry(YtD(strlit "process_message"))last)in Steps.
destruct(YQt _ _ _ _ _ _ Steps)as(p & u & Prefix & Suffix).
pose proof(YN _ _(proj1 M)_ _ R)as C.
destruct(Yaog entry u p C Prefix)as(Slot & ->);apply YeNo in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite <-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp & fp & sp & Ptr & Ord & End & _) & Gas).
assert(Reg:Yra entry msg)by(exists hp,fp,sp;auto).
pose proof(YdJK entry u _ msg C Reg Prefix(msg+n2w 40)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold YaZz,Ybh,Yj in *;now rewrite Keep.
Qed.
End Qa8J.

Module QbuL.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QhY QWu Qayg QaF Qajm QaMd QbD Qeq.
Import list.
Import Parameters.
Import QiX QpQ QZK Qaw Qdw QG QbK Qft Qap.
Theorem YgYA {F}(s t:state 64 F)parent prev msg ret:
mapped s ->Y7 s ->w2n msg+176<=scratchStart ->Ybd s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->
Ya s(strlit "kind")(n2w 0) ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\Yi9 child rec[] /\root_credit t child rec(Ybh s msg 40) /\spendable t child=Ybh s msg 40.
Proof.
intros M Arena Range Empty Ev Cur K Msg E.
pose proof Arena as Arr;destruct Arr as(hp & fp & sp & (Hp & Fp & Sp) & Lo & High & Floor & Order & Top & Align).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Fit:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
destruct(Yj s msg 120)as[len]eqn:L;destruct(Yj s msg 40)as[reg]eqn:R;destruct(Yj s msg 48)as[bank]eqn:B.
pose proof(YFz s t parent msg fp sp len ret M Ev Msg Fp Sp Order(or_introl Gap)Fit L E)as Length.
destruct(Yi3v s t parent prev msg len reg bank ret M Arena Range Ev Cur K Msg L Length R B E)
as(child & rec & -> & Ct & Kind & Et & Sep & Room & Reg & Reserve & _).
destruct(YcRc s t parent(n2w 0)msg fp sp len reg bank(ValWord child)M Empty Ev(ex_intro _ prev Cur)
K Msg Fp Sp Order(or_introl Gap)Fit L Length R B E)as(c & Eq & _ & _ & _ & Spill);injection Eq as <-.
destruct(YaPM s t _(proj1 M)ltac:(exists fp,sp;repeat split;assumption)E)as(c & Eq & Record);injection Eq as <-.
exists child,rec;split;[reflexivity|split;[split;[exact Record|split;[exact Sep|intros f[]]]|]].
assert(Same:spendable t child=Ybh s msg 40)by(unfold spendable,Ybh;rewrite Reg,Spill,R;cbn;lia).
split;[split;[exact(conj Et(conj Ct(spill_root t child rec Kind)))|lia]|exact Same].
Qed.
End QbuL.

Module Qbj6.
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
Import QBa QbV QvX.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QhY QWu Qayg QaF Qajm QaMd QbD Qeq.
Import list.
Import Parameters.
Import QiX QpQ QZK Qaw Qdw QG QbK Qft Qap.
Import QbB QaQ QdH Qay QaH.
Import QmU.

Import QhG QhL QcR QaJ QaF Qa0.
Import Qbe QrV Qd1 Qbv QaV Qbr Qao.
Import Qv5 QaMd Qabr QhN Qce QbU Qbw Qaa.
Import QpF QKw QvR QAf QboG Qwj QKQ Qdb QLB QbH.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import Qau QAf Qdy QdH QbB Qa8J QbuL Qai Qab QrV QkO Qlg QbhK Qbh QgS QpF Qvm.
Definition YaVg {F}(s:state 64 F)child rec gas:=
Ypc s child rec /\spendable s child=gas /\exists n,Yys 1 s=Some n /\gas+1<=n<=gas+2.
Lemma YgP5 {F}(s:state 64 F)ev rec gas:QrV.root_credit s ev rec gas ->spendable s ev=gas ->YaVg s ev rec gas.
Proof.
intros((E & C & Chain) & Bound)Value.
assert(Tag:Yj s rec 16=panSem.Word(n2w 0))by(inversion Chain;subst;try assumption;match goal with H:spill_chain _ _ _[] |- _=>inversion H end).
assert(Single:Ypc s ev rec)by(exact(conj E(conj C Tag))).
split;[exact Single|split;[exact Value|]];rewrite(YdXx s ev rec Single);eexists;split;[reflexivity|].
unfold spendable in Value;unfold YgO;destruct(_ && _)%bool;lia.
Qed.
Theorem Yke3 input ctxt s0 k s lower(fallback:Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall proc msg,lower<=clock proc ->reached QG.entry_call start Ycl proc ->Ya proc(strlit "msg")msg ->
(Ya6o proc msg /\YaZz proc msg) \/fallback) ->lower<=clock s ->reached QG.entry_call start prepared s ->
fallback \/
exists u child rec gas work,reached QG.entry_call start after_open_site u /\evaluate(preparation,u)=(None,s) /\
source_work YI preparation u=Some work /\Yi9 child rec[] /\(gas<=16777216 \/gas=30000000) /\YaVg u child rec gas /\
((YaVg s child rec gas /\work=Yc9T) \/exists en fin ret j,
reached preparation u YaX en /\YaVg en child rec gas /\evaluate(YaX,en)=(Some(panSem.Return ret),fin) /\
source_work YI YaX en=Some j /\Yx s=Yx fin /\work=Yc2k+j).
Proof.
intros D start Fund Time Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
destruct(Yauc start s C Site)as(x & u & en & z & ret & T & Open & Enter & Body & Kind & (msg & Msg & Arg) & Same & Back & At & Prep).
destruct(YbAb start x msg C Open Arg)as(proc & Earlier & Process & Name & Frame).
destruct(Fund proc msg ltac:(lia)Process Name)as[(Operand & Amount)|Other].
{ right;pose proof(eq_trans Same Frame)as From.
destruct(YdGG proc en msg From Operand)as(Arena & Range & Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=Ybh en msg 40).
assert(Bound:gas<=16777216 \/gas=30000000).
{ unfold gas,Ybh,Yj;rewrite Memory;destruct Amount as[Low|Fixed];[now left|right;unfold Yj in Fixed;now rewrite Fixed]. }
pose proof(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D Enter ltac:(cbn;auto))as Empty.
destruct(YeD input ctxt s0 k _ _ en(strlit "cur_cont")D Enter ltac:(cbn;auto))as(prev & Cur).
destruct(YeD input ctxt s0 k _ _ en(strlit "ev")D Enter ltac:(cbn;auto))as(parent & Ev).
destruct(YgYA en z parent prev msg ret(path_mapped _ _ _ _ M Enter)Arena Range Empty Ev Cur Kind Msg Body)as(child & rec & _ & Geo & Credit & Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,Yx v=Yx z ->YaVg v child rec gas).
{ intros v Eq;apply(YgP5 v child rec gas(YF2 z v _ _ _ Eq Credit)).
unfold spendable,Ybh,Yj;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(YaQ YI preparation u)as(work & W).
exists u,child,rec,gas,work;split;[exact At|split;[exact Prep|split;[exact W|split;[exact Geo|split;[exact Bound|split;[exact(Copy u Back)|]]]]]].
destruct(YCh u s work(YN _ _ C _ _ At)Prep W)as[(Eq & Price)|(e & f & v & j & _ & Eq & Eval & Grade & Final & Price & _ & R)].
- left;exact(conj(Copy s(eq_trans Eq Back))Price).
- right;exists e,f,v,j;exact(conj R(conj(Copy e(eq_trans Eq Back))(conj Eval(conj Grade(conj Final Price))))). }
now left.
Qed.
End Qbj6.

Module Qbxv.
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
Import QBa QbV QvX.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QhY QWu Qayg QaF Qajm QaMd QbD Qeq.
Import list.
Import Parameters.
Import QiX QpQ QZK Qaw Qdw QG QbK Qft Qap.
Import QbB QaQ QdH Qay QaH.
Import QmU.

Import QhG QhL QcR QaJ QaF Qa0.
Import Qbe QrV Qd1 Qbv QaV Qbr Qao.
Import Qv5 QaMd Qabr QhN Qce QbU Qbw Qaa.
Import QpF QKw QvR QAf QboG Qwj QKQ Qdb QLB QbH.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import Qau QAf Qdy QdH QbB Qa8J QbuL Qai Qab QrV QkO Qlg QbhK Qbh QgS QpF Qvm.
Import Qbj6.
Import QeG QhH Qbt QA3.






Definition YdM3 {F}(cap:N)(start post:state 64 F):=
exists u child rec gas work,reached QG.entry_call start after_open_site u /\evaluate(preparation,u)=(None,post) /\
source_work YI preparation u=Some work /\Yi9 child rec[] /\(gas<=cap) /\YaVg u child rec gas /\
((YaVg post child rec gas /\work=Yc9T) \/exists en fin ret j,
reached preparation u YaX en /\YaVg en child rec gas /\evaluate(YaX,en)=(Some(panSem.Return ret),fin) /\
source_work YI YaX en=Some j /\Yx post=Yx fin /\work=Yc2k+j).
End Qbxv.

Module QcL1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbT5 QND Q9j Qbq QaMd QrV Qbv Qag QQ QT Qd1 Qns Qabr QhN QdH QN QJ Qac Qab QZ Qak QaF QaJ Qc7 QcZ Q6n Qaf Qam QY QU Qbe Qcv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import Qaw Qccp QclL Qccq QclM Qb4M QclN QaMd QbU QpF Qb1L QpM QJh QfU QaE QQ QG Qac Qab Qaa Qaj Qau Qb1 Qao QcB QdC.
Definition YfNq {F}(en:state 64 F)ev rec cap:=
(forall site args,YJ site(strlit "set_delegation")args ->
YcC YaX en(fun s=>root_credit s ev rec cap)site(strlit "set_delegation")args) /\
(forall site s args b ls rt,reached YaX en site s ->YJ site(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->YeI b(set_locals ls(dec_clock s))(ev+n2w 112)%w).
End QcL1.

Module Qb4N.
Import Base.
Import extra.

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qk7 Qce Qj7 QZ QmT Qko QaE QbQ Qaj Qph Qtu QjD Qqp QtT QbK QaV QQ QbZ QaQ Qo6 QdH QlO Qab Qai QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QJ Qac QiU Qcl Qn1 QcY Qaa QN QG Qay Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import HostMemory.
Import Qgj Qmp Qkm BBCopy QvT QtF QsN QdA Qau Qb8 Qaj QuX QQ Qai QvQ Qgd Qwo QN Qk8 QG Qys Qxs Qsc Qju QkB Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import Parameters SourceSemantics.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.
Import Qas.

Import Qa1.
Import Qbp.

Import Qbj.
Import QoI QbQ QcL Qc6.
Import QnJ Qqx QiD Ql3 QdN Qb8 Qk5 Qel QaK QZ Qac.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QXq QpM QaE Qag Qap Qbzt Qbwt Qbey QaaB QamL Qaog QaWR Qaa QJ Qao Qaf QG QaGX Qblv QQ QN QT Qays Qab Qau Qaj QA3 Qam QdH QY QJh Qad6 QCz.
Import QaOZ Qaw QvL Q7b QbU QYb QaLj Qdd Qb1 Q5T.
Import QaQ QfD Qai QdE Qa9D Qa6W QvS.
Import QXa Q9V.
Import QW2 QMC QMk Qc5.
Import Qccr QWv QkO.
Import Qcwy QAV QrW Qtg QXc Qbw Qce Qah QCx.
Import panSem.
Import QaMd Qbq Qce QJ Qac Qaa Qaf QN QT Qbv QQ Qao QHM Qam.
Import QrW Qtg.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import QfU QXc QRT.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QMk QMC QrW.
Import QWv QAV Qccr.
Import ffi.
Import lemmas.
Import QBa QbV QvX.
Import Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QhY QWu Qayg QaF Qajm QaMd QbD Qeq.
Import list.
Import QiX QpQ QZK Qaw Qdw QG QbK Qft Qap.
Import QaQ Qay QaH.
Import QmU.

Import QhG QhL QcR QaJ QaF Qa0.
Import Qbe Qd1 Qbv QaV Qbr Qao.
Import Qv5 QaMd Qabr QhN Qce QbU Qbw Qaa.
Import QKw QvR QboG Qwj QKQ Qdb QLB QbH.
Import QAf Qdy QdH QbB Qa8J QbuL Qab QrV QkO Qlg QbhK Qbh QgS QpF Qvm.
Import Qbj6.
Import QeG QhH Qbt QA3.
Import QQ8 QbtG QdC QcB Qai Qbxv Qau.
Import QfO.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbT5 QND Q9j Qbq QaMd QrV Qbv Qag QQ QT Qd1 Qns Qabr QhN QdH QN QJ Qac Qab QZ Qak QaF QaJ Qc7 QcZ Q6n Qaf Qam QY QU Qbe Qcv.
Import SourceSemantics.
Import QclL Qccq QclM Qb4M QclN QaMd QbU QpF Qb1L QpM QJh QfU QaE QQ QG Qac Qab Qaa Qaj Qau Qb1 Qao QcB QdC.
Import QcL1.
Import Qccp Qeo Qwd Qjn Qai Qaw.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 



Lemma YkmW input ctxt s0 k en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->scratchStart<=w2n addr ->
forall p u g xs q loc sh,reached Ycy en p u ->YJ p g xs ->YckP g=true ->YbdN g=false ->
QJ.entry_call u g xs q loc sh ->YeI q(set_locals loc(dec_clock u))addr.
Proof.
intros D start Root Floor p u g xs q loc sh Visit Call Class Un Entry.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
pose proof(Yn _ _ _ _ _ _ Root Visit)as All.
unfold YckP in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[More|Acct]|Sk].
- destruct(YcNN g More)as[Eq|[Eq|Other]];[subst g|subst g|rewrite Un in Other;discriminate Other].
+ exact(YcST start u p xs q loc sh addr M Base All Call Entry Floor).
+ exact(YckO input ctxt s0 k en p u xs q loc sh addr D Root Visit Call Entry Floor).
- apply bool_decide_spec in Acct;subst g.
assert(G:Yhq start(strlit "empty_trie_root")).
{ change(Yhq s0(strlit "empty_trie_root"));eapply(YZA _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(YbBB start u p xs q loc sh addr M Base G All Call Entry Floor).
- apply bool_decide_spec in Sk;subst g.
destruct(Yc3S start M Base(YcUi _ _ D)p u All)as(buf & Buf & End).
destruct Entry as(vs & A & L & Tick);pose proof(YN _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(Yda9(set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).

Qed.

Definition YeIG {F} root(start:state 64 F)ev rec:=forall site s f args b ls rt,
reached root start site s ->YJ site f args ->YckP f=true ->QYb.hash_site site f=true ->
QJ.entry_call s f args b ls rt ->Yf2z b(set_locals ls(dec_clock s))ev rec.
Definition YdFN f:=checked_writer_sites YckP QYb.hash_site 12 panLang.Skip f.
Fixpoint marked_funding(n:nat)(f:funname):bool:=
if Ybrx f then true else if Yme f && YdFN f then true else
match n with O=>false|S k=>match FLOOKUP Yi f with
|Some(_,(body,_))=>YeM Yk6(marked_funding k)body|None=>false end end.
Example marked_delegation_checked:YeM Yene(marked_funding 10)Ycy=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YjDe {F} root(start:state 64 F)ev rec:code start=Yi ->YeIG root start ev rec ->
forall site s f args b ls rt a,reached root start site s ->YJ site f args ->YdFN f=true ->
QJ.entry_call s f args b ls rt ->List.In a(Ybx9 ev rec) ->YeI b(set_locals ls(dec_clock s))a.
Proof.
intros C Writers site s f args b ls rt a At Here Good Enter InA.
refine(YaMV YckP QYb.hash_site root start a C
(fun q u g xs p loc sh V H K Mk E=>Writers q u g xs p loc sh V H K Mk E a InA)12 site s f args b ls rt At Here _ Enter).
unfold YdFN in Good;cbn[checked_writer_sites]in Good|-*;destruct(YckP f);[|exact Good].
unfold QYb.hash_site in Good|-*;destruct(bool_decide(f=strlit "keccak256"));[discriminate Good|reflexivity].
Qed.

Theorem YjCR {F} root(start:state 64 F)ev rec cap:mapped start ->Yi9 ev rec[] ->YeIG root start ev rec ->forall fuel,forall site f args,marked_funding fuel f=true ->YJ site f args ->
YcC root start(fun s=>root_credit s ev rec cap)site f args.
Proof.
intros M Geo Writers;induction fuel as[|fuel IH];intros site f args Good Here;cbn[marked_funding]in Good.
all:destruct(Ybrx f)eqn:Fee.
1,3:unfold Ybrx in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f;
first[exact(YgYs root start site args ev rec cap M Geo)|exact(YgYF root start site args ev rec cap M Geo)].
all:destruct(Yme f &&YdFN f)eqn:Space.
2:discriminate Good.
1,2:apply Bool.andb_true_iff in Space as[Active W];apply(YeTX root start site f args ev rec cap(proj1 M)Active);
intros s b ls rt At Enter a InA;exact(YjDe root start ev rec(proj1 M)Writers site s f args b ls rt a At Here W Enter InA).
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Good;[|discriminate Good].
intros s b ls rt r t At Prior Enter E Flow;pose proof(YN _ _(proj1 M)_ _ At)as Cs.
pose proof Enter as(vs & A & L & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(YxF root start _(fun x y=>YF2 x y ev rec cap)Yk6
(marked_funding fuel) (fun p Pure=>Yc20 root start p ev rec cap(proj1 M)Pure)IH body Good)as Keep.
apply(Keep _ _ _ Inside(YF2 s(set_locals ls(dec_clock s))ev rec cap eq_refl Prior)E).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.

Theorem YjCX {F}(start en:state 64 F)ev rec cap:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ycy en ->
Yi9 ev rec[] ->scratchStart<=w2n rec ->
YeIG Ycy en ev rec ->
YdX Ycy en(fun s=>root_credit s ev rec cap)Ycy.
Proof.
intros M B Root Geo Low Writers;pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(YxF Ycy en _(fun s t=>YF2 s t ev rec cap)Yene
(marked_funding 10)_(YjCR Ycy en ev rec cap Me Geo Writers 10)
Ycy marked_delegation_checked).
intros p Q;unfold Yene in Q;repeat rewrite Bool.orb_true_iff in Q;destruct Q as[[Pure|Header]|Copy].
- exact(Yc20 _ _ _ _ _ _(proj1 Me)Pure).
- destruct p;try discriminate Header;intros s r t At Live Run Flow.
pose proof(YN _ _(proj1 Me)_ _ At)as C.
apply(YbOO s t ev rec cap Live).
+ exact(Yao _ _(proj1 active_writer_table) (StoreByte e e0,s)C eq_refl r t Run).
+ exact(Yao _ _(proj2 active_writer_table) (StoreByte e e0,s)C eq_refl r t Run).
+ intros a InA;assert(Floor:=proj1(Yc2l en ev rec a Geo Low InA)).
refine(YgH(StoreByte e e0)s a C _(StoreByte e e0,s)(reached_root _ _)eq_refl r t Run).
refine(YbXT(fun _ _=>false)YbHN(fun _=>false) (StoreByte e e0)s a Header _ _ _).
* intros site u f args b ls rt Visit Here Bad;discriminate Bad.
* intros ad va u dst val Visit Bad;discriminate Bad.
* intros ad va u dst Visit Mark Dest;exact(YeV6 start u ad va dst a M B Floor
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ At Visit))Mark Dest).
- intros s r t At Live Run Flow.
destruct header_parents as(_ & _ & _ & _ & _ & _ & _ & Parent).
pose proof(Y5Z _ _ _ _ _ _ Parent eq_refl(proj1 M)
(Yn _ _ _ _ _ _ Root At)Copy)as ->.
refine(YaYm Ycy en _(fun x y=>YF2 x y ev rec cap)None _ _ eq_refl _ s r t At Live Run Flow).
apply(YeTX Ycy en YaT1(strlit "memcpy")copy_args ev rec cap(proj1 Me)eq_refl).
intros u b ls rt Hit Enter a InA;exact(YeVV start u YaT1 copy_args b ls rt a M B
(proj1(Yc2l en ev rec a Geo Low InA)) (Yn _ _ _ _ _ _ Root Hit)eq_refl(conj eq_refl eq_refl)Enter).
Qed.




 
End Qb4N.

Module Qb4O.
Import QbDT.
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
Import QBa QbV QvX.
Import Qab Qc5 QaaB QYb.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QAV QMk QMC QrW.
Import QWv QaMH QacV QatU Qaop.
Import QN5 QabH Qmc QVl QaOZ Qdd Qaw.
Import Qajz Qag6 Qj6 QtS Qpp.
Import QiN QaaB QYb QA3 Qeo QjQ QZc.
Import Qe6.
Import Qc63.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YiAy input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(YaX,en))) ->YbYi en ->YkTV start en.
Proof.
intros D start Setters Last Sites ev rec msg Depth Root Gap Cells Floor Ext Value EntryArena.
destruct(YFU start en(evaluate_decls_functions _ guestAst s0 D)Depth)as(Cursor & actual & Ptr & Init).
rewrite(proj1(proj2 Root))in Ptr;injection Ptr as <-.
assert(Raw:forall entry,reached YaX en Ycy entry ->forall site s f args b ls rt,
reached Ycy entry site s ->YJ site f args ->YbdN f=true ->
QJ.entry_call s f args b ls rt ->forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->
YeI b(set_locals ls(dec_clock s))addr).
{ intros entry Deleg site s f args b ls rt Visit Here _ Enter addr Field.
apply(Yck8 Ycy entry b _ addr(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)).
refine(YbF5 input ctxt s0 k en entry ev msg addr D Sites Depth Deleg EntryArena(proj1 Root)
ltac:(lia)Cells Value Ext _ _ _).
- destruct Field as[->| ->];rewrite Yq by(pose proof(proj1 Cells);lia);lia.
- apply(YbFb start en rec _(evaluate_decls_functions _ guestAst s0 D)Depth(proj1(proj2 Root))).
destruct Field as[->| ->];rewrite Yq by(pose proof(proj1 Cells);lia);lia.
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Field as[Eq|Eq];rewrite Eq in Bad;
destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Bad by(pose proof(proj1 Cells);lia);lia. }
pose proof(YjcF input ctxt s0 k en ev rec msg D Depth Root Gap Cells Floor Ext Value Raw)as Delegate.
assert(C:code en=Yi)by exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Depth).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
intros site f args Helper Here;unfold YDU in Helper;apply orb_true_iff in Helper as[H|H];apply bool_decide_spec in H;subst f.
- apply(Ykjq _ _ _ _ _ _ _ C);[vm_compute;reflexivity|].
intros s b ls rt At Enter Local;exact(proj2(Delegate _ _ _ _ _ _ At Here Enter)Local).
- intros s b ls rt r t At Credit Enter Run Flow;apply YaEf in Credit.
pose proof(YN _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaF,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & L & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Body:reached YaX en YaF entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(V:Yj s ev 112=panSem.Word msg).
{ apply(Ybvp en s ev msg site args C Value);try assumption.
apply(YbnH en ev msg Me(proj1 Root)Cells Value Ext ltac:(lia)).
intros q u xs p loc sh Visit Call E;exact(proj1(Delegate _ _ _ _ _ _ Visit Call E)). }
assert(Offset:w2n(rec+n2w 16)%w=w2n rec+16)by(apply Yq;pose proof(proj1 Cells);lia).
assert(Ord:Yf0 entry(rec+n2w 16)%w).
{ intros q u Seen Mark;split.
2:{ exact(YbFB start en u q M(Yad _ _ _ D)Depth EntryArena(Yn _ _ _ _ _ _ Body Seen)Mark). }
destruct(YaGC en u(w2n rec)q C Init(Yn _ _ _ _ _ _ Body Seen)Mark)as(fp & sp & Fp & Sp & Bound).
exists fp,sp;repeat split;try assumption;lia. }
assert(End:lower+1<=clock t+1)by(pose proof(YeDO _ _ _ _ _ _ Body Run)as T;lia).
pose proof(Yiv2 input ctxt s0 k entry ev msg(rec+n2w 16)%w r t D
(Yn _ _ _ _ _ _ Depth Body)(proj1 Credit)Cells V Ext ltac:(lia)ltac:(lia)
(YbbK entry _ _(path_mapped _ _ _ _ Me Body)Ord) (YbOE input ctxt s0 k entry(rec+n2w 16)%w(memory entry(rec+n2w 16)%w)D(Yn _ _ _ _ _ _ Depth Body)ltac:(lia)Ord
(timed_setter_frames start entry t r(lower+1)_ Setters(Yn _ _ _ _ _ _ Depth Body)Run Flow End))Run Flow)as Mem.
assert(Allowed:Yme(strlit "prepare_dispatch")=true)by(vm_compute;reflexivity).
assert(G:forall key,List.forallb(entry_ok key Yme)(functions guestAst)=true ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(Yao _ _ Table(YaF,entry)Cs(Yzm _ _ Table _ _ _ _ _ _ Cs Enter Allowed)r t Run). }
apply YaEf;destruct Credit as(E & Cur & K);unfold Ypc;rewrite(G _(proj1 active_writer_table)),(G _(proj2 active_writer_table)).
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
Import QkD QaoX Qko Qj7 QdH Qns QJh QpM Qy7 QfU QAV Qqv QHN QsF QWv QMC QrW QMk Qb1 Qap Qeq QY QbU Qce Qah QQ Qaj Qau Qam Qaa QG QJ Qaf Qao QN QT.
Import QaMH QiN Qas6 Qdd QaOZ QVl Qaw Qbw QaV.
Import Qab QZ Qc5 QaaB.
Import QaaS QA3 QYb Qeo QjQ QZc.
Import Qe6.
Import QbgG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Local Example empty_dispatch_decl:
FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaF,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YclV input ctxt initial k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(YaX,en))) ->YbYi en ->Yjxt start en.
Proof.
intros D start Setters Last Sites ev msg a Depth Active Message Extent Record Cells Above Fresh
Arena Order cell Later Region p f args s body ls rt result z Helper Here Visit Entry Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Depth)as Me;pose proof(proj1 Me)as Code.
pose proof(YN _ _ Code _ _ Visit)as Cs.
assert(Delegated:forall q v xs bd loc sh,reached YaX en q v ->YJ q(strlit "set_delegation")xs ->
QJ.entry_call v(strlit "set_delegation")xs bd loc sh ->forall c,c=(ev+n2w 112)%w \/
(w2n a<w2n c /\YbZx ev c) ->YeI bd(set_locals loc(dec_clock v))c).
{ intros q v xs bd loc sh At Call Enter cell' Choice.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
assert(Id:bd=Ycy).
{ destruct Enter as(vs & _ & L & _);exact(Yai _ _ _ _ _ _ _ _ _(YN _ _ Code _ _ At)Fn L). }
subst bd;pose proof(YbQ _ _ _ _ _ _ _ _ _ At Call Enter)as Deleg.
refine(YbF5 input ctxt initial k en _ ev msg cell' D Sites Depth Deleg Arena Active
(proj1 Record)Cells Message Extent _ _ _).
- destruct Choice as[->|[Later' _]];[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Record);lia|lia].
- destruct Order as(fp & sp & Fp & Sp & R);exists fp,sp;split;[exact Fp|split;[exact Sp|]].
destruct Choice as[->|[Later' _]];[rewrite Yq by(pose proof(proj1 Cells);lia);
destruct Fresh as(l & data & Below & Buffer & Header & _);lia|lia].
- intros i In Bad;apply(f_equal w2n)in Bad.
destruct Choice as[Eq|[Later' [Below|Eq]]];try rewrite Eq in Bad;
destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Bad by(pose proof(proj1 Cells);lia);lia. }
unfold YDU in Helper;apply orb_true_iff in Helper as[Name|Name];apply bool_decide_spec in Name;subst f.
- exact(YgH body(set_locals ls(dec_clock s))cell Cs
(Delegated p s args body ls rt Visit Here Entry cell(or_intror(conj Later Region)))
(_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs Entry)result z Run).
- pose proof Entry as(vs & Operands & Lookup & Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cs empty_dispatch_decl Lookup)as ->.
set(inner:=set_locals ls(dec_clock s))in *.
assert(Entered:reached YaX en YaF inner).
{ eapply reached_child;[exact Visit|].
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(Yn _ _ _ _ _ _ Depth Entered)as Root.
assert(Value:Yj s ev 112=panSem.Word msg).
{ apply(Ybvp en s ev msg p args Code Message);try assumption.
assert(Ace:w2n a<w2n ev)by(destruct Fresh as(l & data & Space & Buffer & Header & _);lia).
apply(YbnH en ev msg Me Active Cells Message Extent ltac:(lia)).
intros q u xs bd loc sh At Called Enter;exact(Delegated q u xs bd loc sh At Called Enter
(ev+n2w 112)%w(or_introl eq_refl)). }
pose proof(proj2(Yam _ _(proj1 active_writer_table)
YaX en _ _ Code depth_keeps_active Visit))as Current.
assert(Cur:FLOOKUP(globals inner)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Current Active).
assert(Ord:Yf0 inner cell).
{ intros q u At Mark.
pose proof(Yn _ _ _ _ _ _ Entered At)as Within.
split;[|exact(YbFB start en u q Map(Qau.Yad _ _ _ D)Depth Arena Within Mark)].
destruct(YaGC en u(w2n a)q Code Order Within Mark)
as(fp & sp & Fp & Sp & Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Watched:scratchStart<=w2n cell)by lia.
assert(Away:forall i,i<=192 ->i<>88 ->cell<>(ev+n2w i)%w).
{ destruct Region as[Below|AtLog];[exact(YfuK ev cell Cells Below)|].
intros i Small Diff Eq;apply(f_equal w2n)in Eq;rewrite AtLog in Eq.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
rewrite !YvO in Eq by lia;lia. }
assert(End:lower+1<=clock z+1)by(pose proof(YeDO _ _ _ _ _ _ Entered Run)as T;lia).
exact(Yg4w input ctxt initial k inner ev msg cell result z
D Root Cur Cells Value Extent Watched Away
(YbbK inner cell _(path_mapped _ _ _ _ Me Entered)Ord)
(YbOE input ctxt initial k inner cell _ D Root Watched Ord(timed_setter_frames start inner z result(lower+1)cell Setters Root Run Flow End))Run Flow).
Qed.

Import Base.
Import extra.
Import HostMemory.
Import Parameters SourceSemantics.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QqP Qvh.

Import Qvs.

Import QU.
Import Qas.

Import Qa1.
Import Qbp.

Import Qbj.
Import QoI QbQ QcL Qc6.
Import QnJ Qqx QiD Ql3 QdN Qb8 Qk5 Qel QaK QZ Qac.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QXq QpM QaE Qag Qap Qbzt Qbwt Qbey QaaB QamL Qaog QaWR Qaa QJ Qao Qaf QG QaGX Qblv QQ QN QT Qays Qab Qau Qaj QA3 Qam QdH QY QJh Qad6 QCz.
Import QaOZ Qaw QvL Q7b QbU QYb QaLj Qdd Qb1 Q5T.
Import QaQ QfD Qai QdE Qa9D Qa6W QvS.
Import QXa Q9V.
Import QW2 QMC QMk Qc5.
Import Qccr QWv QkO.
Import Qcwy QAV QrW Qtg QXc Qbw Qce Qah QCx.
Import panSem.
Import QaMd Qbq Qce QJ Qac Qaa Qaf QN QT Qbv QQ Qao QHM Qam.
Import QrW Qtg.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import QfU QXc QRT.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh QpM.
Import QMk QMC QrW.
Import QWv QAV Qccr.
Import ffi.
Import lemmas.
Import QBa QbV QvX.
Import Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QhY QWu Qayg QaF Qajm QaMd QbD Qeq.
Import list.
Import QiX QpQ QZK Qaw Qdw QG QbK Qft Qap.
Import QaQ Qay QaH.
Import QmU.

Import QhG QhL QcR QaJ QaF Qa0.
Import Qbe Qd1 Qbv QaV Qbr Qao.
Import Qv5 QaMd Qabr QhN Qce QbU Qbw Qaa.
Import QKw QvR QboG Qwj QKQ Qdb QLB QbH.
Import QAf Qdy QdH QbB Qa8J QbuL Qab QrV QkO Qlg QbhK Qbh QgS QpF Qvm.
Import Qbj6.
Import QeG QhH Qbt QA3.
Import QQ8 QbtG QdC QcB Qai Qbxv Qau.
Import QfO.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbT5 QND Q9j Qbq QaMd QrV Qbv Qag QQ QT Qd1 Qns Qabr QhN QdH QN QJ Qac Qab QZ Qak QaF QaJ Qc7 QcZ Q6n Qaf Qam QY QU Qbe Qcv.
Import SourceSemantics.
Import QclL Qccq QclM Qb4M QclN QaMd QbU QpF Qb1L QpM QJh QfU QaE QQ QG Qac Qab Qaa Qaj Qau Qb1 Qao QcB QdC.
Import QcL1.
Import Qccp Qeo QjQ Qwd Qjn Qai Qaw.
Import Qb4N.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YiAg input ctxt s0 k en entry ev msg addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YbYi en ->reached QG.entry_call start YaX en ->
reached YaX en Ycy entry ->Y7 en ->YD en ev ->scratchStart<=w2n ev ->YdJ ev ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
scratchStart<=w2n addr ->YdS(w2n addr)(globals en) ->
forall q u f xs b ls rt,reached Ycy entry q u ->YJ q f xs ->YbdN f=true ->QYb.hash_site q f=true ->
QJ.entry_call u f xs b ls rt ->YeI b(set_locals ls(dec_clock u))addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(Yn _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(YbFs en entry ev msg Me Ev Cells Message Deleg)as(te & count & Te & Count & Pos).
destruct(Raw ev msg te count Ev Low(proj1 Cells)Message Ext Te Count Pos entry Deleg)as(Recipient & Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yen2 en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(Yfr5 input ctxt s0 k entry D At
(YfSW input ctxt s0 k entry ev D At Active Low(proj1 Cells)
(fun v V=>YbFB start en v Yvd M(Yad _ _ _ D)Depth Arena
(Yn _ _ _ _ _ _ Deleg V)eq_refl)Seed Inputs))as Tables.
intros q u f xs b ls rt Visit Here Other Mark Enter.
destruct(decide(f=strlit "keccak256"))as[->|Diff].
- pose proof(Yn _ _ _ _ _ _ At Visit)as All.
assert(Matched:YcW4 q=true)by exact Mark.
pose proof(Y5Z _ Ybul Q9V.hash_tail start u q(proj1 Q9V.hash_parents)eq_refl(proj1 M)All Matched)as ->.
destruct Here as[_ EqArgs];subst xs;exact(YeHn input ctxt s0 k u b ls rt addr D All Enter High).
- exact(Yfr7 input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order
(Ygg7 entry(YN _ _(proj1 M)_ _ At)Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.

Theorem YiAG input ctxt s0 k lower en ev rec msg gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YbYi en ->reached QG.entry_call start YaX en ->lower<=clock en ->
Yi9 ev rec[] ->scratchStart<=w2n rec ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
root_credit en ev rec gas ->YfNq en ev rec gas.
Proof.
intros D start U P Raw Root Cut Geo Low Link Ext Credit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
pose proof Geo as(Fr & Gap & _);pose proof Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
pose proof Credit as((Ev & Cur & _) & _).
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Cells:YdJ ev).
{ apply YkS;rewrite <-(proj2 Me);apply(Yca en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]. }
pose proof(YhhQ start en lower M(Qau.Yad _ _ _ D)U P Root Cut)as Arena.
assert(Up:forall a,List.In a(Ybx9 ev rec) \/a=(ev+n2w 112)%w ->w2n rec<=w2n a).
{ intros a[[<-|[<-|[<-|[]]]]| ->];rewrite Yq by lia;lia. }
assert(Body:forall site s args b ls rt,reached YaX en site s ->YJ site(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->
b=Ycy /\reached YaX en Ycy(set_locals ls(dec_clock s))).
{ intros site s args b ls rt At Here Enter;pose proof(YN _ _ C _ _ At)as Cs.
pose proof Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->;split;[reflexivity|].
eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
split.
- intros site args Here s b ls rt r z At Live Enter Run Flow.
destruct(Body site s args b ls rt At Here Enter)as(-> & Inside).
set(st:=set_locals ls(dec_clock s))in *.
pose proof(Yn _ _ _ _ _ _ Root Inside)as Top.
refine(YjCX start st ev rec gas M(Qau.Yad _ _ _ D)Top Geo Low _
st r z(reached_root _ _) (YF2 s st ev rec gas eq_refl Live)Run _).
+ intros p u f xs q loc sh Hit Call Class Mark Entry a InA.
pose proof(Up a(or_introl InA))as Ua.
destruct(YbdN f)eqn:Un.
* exact(YiAg input ctxt s0 k en st ev msg a D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia)
(YbFb start en rec _(proj1 M)Root Cur Ua)p u f xs q loc sh Hit Call Un Mark Entry).
* assert(More:f<>strlit "keccak256")by(intros ->;discriminate Un).
refine(YkmW input ctxt s0 k st a D Top ltac:(lia)p u f xs q loc sh Hit Call Class Un Entry).
+ destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
- intros site s args b ls rt At Here Enter.
destruct(Body site s args b ls rt At Here Enter)as(-> & Inside).
pose proof(Up _(or_intror eq_refl))as Ua.
refine(YbF5 input ctxt s0 k en _ ev msg(ev+n2w 112)%w D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia)
(YbFb start en rec _(proj1 M)Root Cur Ua)_).
intros i Li Eq;apply(f_equal w2n)in Eq;cbn[List.In]in Li.
repeat(destruct Li as[<-|Li];[rewrite !Yq in Eq by lia;lia|]);exact Li.
Qed.

 
End Qb4O.

Module QbT6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qak Qaf QU.
Import QhG QaU QfD QbD Qc2 QaM Qag.
Import QcQ QcN Qa8.
Import Qdy QbB QmU QaN.
Local Opaque Yi guestAst evaluate.
Import Lia.
Import QAf.
Open Scope N_scope.
Lemma Ye9n {F}(v z:state 64 F):
child_run Yaec v YaK7 z ->clock z+1<=clock v.
Proof.
intros E;unfold Yaec in E;inversion E;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? & Tick)end.
change(clock v-1+1<=clock v);lia.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? & Tick)end.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),?u)|-_=>pose proof(evaluate_clock _ _ _ _ H)as Le;
change(clock u<=clock v-1)in Le;change(clock u+1<=clock v);lia end.
Qed.
Theorem Yd16 {F}(start x:state 64 F):code start=Yi ->
reached QG.entry_call start Ycq x ->exists s z,clock x+1<=clock s /\
reached QG.entry_call start prepared s /\evaluate(Ytn,z)=(None,x) /\Yx z=Yx s /\exists w,Ya z(strlit "snapshot")w.
Proof.
intros Code X;destruct snapshot_origins as((D & P) & (D1 & P1) & (D2 & P2)).
destruct(Ygb _ _ _ D P QG.entry_call start x Ycq Code eq_refl eq_refl X eq_refl)
as(p & z & At & Edge & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(YA8 _ _ _ _ Edge)as T1.
apply YbUx in Mark;subst p;unfold YaK7 in Edge;inversion Edge;subst.
destruct(Ygb _ _ _ D1 P1 QG.entry_call start z YaK7 Code eq_refl eq_refl At eq_refl)
as(p & v & R & Step & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(YA8 _ _ _ _ Step)as T2.
apply Ycbe in Mark;subst p;pose proof(Ye9n _ _ Step)as Tick.
assert(Mem:Yx z=Yx v /\exists w,Ya z(strlit "snapshot")w).
{ unfold Yaec in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(args & _ & L & _);
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One |- _=>destruct(Ye4 a H)as[w ->];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YN _ _ Code _ _ R)B)end. }
destruct(Ygb _ _ _ D2 P2 QG.entry_call start v Yaec Code eq_refl eq_refl R eq_refl)
as(p & s & Prep & Before & [Mark|(f & a & ls & sh & Bad & _)]);[|discriminate Bad].
pose proof(YA8 _ _ _ _ Before)as T3.
apply YdM8 in Mark;subst p;rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
exists s,z;split;[lia|auto].
Qed.
End QbT6.

Module Qa7i.
Import Qb4O.
Import QaY9 QbT6.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import Qmn Qb1 QLG.
Import QND QdH QaJ QaF QaH.
Import Parameters.
Import Qaa Q2J Qvm QatK QawI Q6n QAf QdC Qai QcL Qau Qaw QcB.
Import QatU Qj4.
Import Qft Qap.
Import Qe6 Qeo QjQ Qc63.
Theorem YaQp input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
setter_tables_from start(lower+1) ->Y3j start lower ->lower<=clock x ->reached QG.entry_call start Ycq x ->
exists ev rec,Ypc x ev rec /\w2n rec+104<=w2n ev /\YdJ ev /\
YG ev /\scratchStart<=w2n rec.
Proof.
intros D start Prior Saved Setters Rows Low At;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
destruct(Yd16 start x C At)as(s & z & Clock & Site & Store & Same & w & V).
destruct(Yauc start s C Site)as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & (msg & Msg & Op) & InData & OutData & Path & Prep).
destruct(YbAb start opening msg C Open Op)as(proc & Time & Process & Ptr & _).
pose proof(YbMu start proc msg lower Map(YQQ start lower Map Base Prior Saved)ltac:(lia)Process Ptr)as Extent.
pose proof(Ycve start opening YnZ lower Map Base Prior Saved eq_refl Open ltac:(lia))as Arenas.
assert(A:Y7 frame)by(unfold Y7,YaL in *;rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(YeD input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent & Parent).
pose proof(YeD input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Cur.
destruct(Ybst frame done_ parent(n2w 0)msg ret(path_mapped _ _ _ _ Map Enter)A Extent Parent Cur Kind Msg Run)
as(ev & rec & Returned & Active & Record & Gap & Cells & Value & Floor & Away).
assert(FA:YaHh frame).
{ destruct A as(h & fp & sp & (_ & Fp & Sp) & _ & _ & Lo & Order & Hi & _).
exists fp,sp;auto 8. }
destruct(YaPM frame done_ ret(YN _ _ C _ _ Enter)FA Run)
as(allocated & Exact & Layout).
rewrite Returned in Exact;injection Exact as <-.
destruct(Yarc frame done_ parent(n2w 0)msg ret Parent Cur Kind Msg Run)as(c & r & prev & _ & Ec & Rc & _ & _ & Tag & _).
rewrite Active in Ec;injection Ec as <-;rewrite Record in Rc;injection Rc as <-.
assert(Pub:Ypc u ev rec)by(exact(YaK1 done_ u ev rec OutData(conj Active(conj Record Tag)))).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ Map Path).
assert(Foot:forall en,reached preparation u YaX en ->Yx en=Yx u ->
Yc5S en ev rec /\YdrB en ev rec).
{ intros en Edge Eq;pose proof(YaK1 u en ev rec Eq Pub)as Root;split.
- apply(YkkG en ev rec msg(path_mapped _ _ _ _ Mu Edge)Root Cells);[|exact Away].
unfold Yj;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value.
- assert(AtOpen:Y7 done_)by exact(YFR frame done_ _(path_mapped _ _ _ _ Map Enter)A Run Logic.I).
assert(Entry:Y7 en).
{ unfold Y7,YaL in *;rewrite(f_equal snd Eq:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact AtOpen. }
assert(Pu:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
apply(YiAy input ctxt s0 k en lower D Setters ltac:(pose proof(YerR _ _ _ _ _ _ Prep Edge);lia) (Rows u en Pu Tu Edge Eq ltac:(rewrite Prep;cbn[snd];lia))ev rec msg);try assumption.
2:{ unfold Yj;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
eapply Yn;[eapply reached_child;[exact Path|apply seq_left_run]|exact Edge]. }
pose proof(YaK1 s z ev rec Same(YjO4 u s ev rec Mu Pub Gap Cells Foot Prep))as(E & R & K).
destruct(YbE z x _ _ _ _(Ydy z _ rec 24 R) (V:eval z(Var Local(strlit "snapshot"))=_)Store)as(_ & _ & Keep).
destruct(Ybi _ _ _ _ Store)as(_ & G);exists ev,rec;split;[|exact(conj Gap(conj Cells(conj Layout Floor)))];unfold Ypc;rewrite G;split;[exact E|split;[exact R|]].
unfold Yj;rewrite Keep;[exact K|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End Qa7i.

Module QbgP.
Import Qb4O.
Import QaY9 QbT6.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import Qmn Qb1 QLG.
Import QND QdH QaJ QaF QaH.
Import Parameters.
Import Qaa Q2J Qvm QatK QawI Q6n QAf QdC Qai QcL Qau Qaw QcB.
Import QatU Qj4 Qft.
Import Qmc Qdd QiZ QLw QSA Qj7 Qko QaxR QaoX QY Qap Qeq.
Import QkD Qe6 Qeo QjQ QbgG.
Theorem YeSI input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
setter_tables_from start(lower+1) ->Y3j start lower ->
lower<=clock x ->reached QG.entry_call start Ycq x ->
exists ev rec,
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
YG ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\YgE x ev(rec+n2w 103)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
destruct(Yd16 start x C At)as(s & z & Clock & Site & Store & Same & w & Snapshot).
destruct(Yauc start s C Site)
as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & (msg & Msg & Op) & InData & OutData & Path & Prep).
destruct(YbAb start opening msg C Open Op)as(proc & Time & Process & Ptr & _).
pose proof(YbMu start proc msg lower Map
(YQQ start lower Map Base Prior Saved)ltac:(lia)Process Ptr)as Extent.
pose proof(Ycve start opening YnZ lower Map Base Prior Saved eq_refl Open ltac:(lia))as Arenas.
assert(A:Y7 frame)by(unfold Y7,YaL in *;
rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(YeD input ctxt s0 k QG.entry_call
(Yh guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent & Parent).
pose proof(YeD input ctxt s0 k QG.entry_call
(Yh guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Cur.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(Ybst frame done_ parent(n2w 0)msg ret Mf A Extent Parent Cur Kind Msg Run)
as(ev & rec & Returned & Active & Current & Gap & Cells & Value & Floor & Away).
assert(FA:YaHh frame).
{ destruct A as(h & fp & sp & (_ & Fp & Sp) & _ & _ & Lo & Order & Hi & _).
exists fp,sp;auto 8. }
destruct(YaPM frame done_ ret(proj1 Mf)FA Run)as(allocated & Exact & Layout).
rewrite Returned in Exact;injection Exact as <-.
destruct(YbeZ frame done_ parent(n2w 0)msg ret Mf Parent Cur Kind Msg Run)
as(other & linked & Other & _ & Linked & _ & _ & Logs & AddressOrder).
rewrite Returned in Other;injection Other as <-;rewrite Current in Linked;injection Linked as <-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply YvO;lia).
assert(Above:scratchStart<=w2n a)by lia.
pose proof(YFR frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(YamZ frame done_ ret(proj1 Mf)Run)as(_ & cursor & Key & Order).
rewrite Current in Key;injection Key as <-.
assert(OpenedOrder:YdS(w2n a)(globals done_)).
{ destruct Order as(fp & sp & Fp & Sp & Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(StartLogs:YgE done_ ev a).
{ apply(YcnB done_ ev a Logs);intros l data L Data;
pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:YgE u ev a).
{ apply(YtZ done_ u ev a Layout StartLogs);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
assert(PrepLogs:YgE s ev a).
{ refine(YkQL u s ev a(proj1 Mu)Layout FromOpen _ Prep).
intros en result value Depth In Call.
assert(Dp:reached QG.entry_call start YaX en).
{ eapply Yn;[eapply reached_child;[exact Path|apply seq_left_run]|exact Depth]. }
assert(Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd In:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact Active. }
assert(Message:Yj en ev 112=panSem.Word msg).
{ unfold Yj;rewrite(f_equal fst In:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
assert(EnLogs:YgE en ev a).
{ apply(YtZ u en ev a Layout FromOpen);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
assert(EnArena:Y7 en)by(unfold Y7,YaL in *;rewrite G;exact DoneArena).
assert(EnOrder:YdS(w2n a)(globals en))by(rewrite G;exact OpenedOrder).
intros cell Later Region.
pose proof(path_mapped _ _ _ _ Map Dp)as Men.
assert(Pu:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
refine(YcOa en result ev msg value cell Men Ev Message Cells Extent _ _
(YclV input ctxt s0 k en lower D Setters ltac:(pose proof(YerR _ _ _ _ _ _ Prep Depth);lia) (Rows u en Pu Tu Depth In ltac:(rewrite Prep;cbn[snd];lia))ev msg a Dp Ev Message Extent Layout Cells Above EnLogs EnArena EnOrder cell Later Region)Call).
- lia.
- destruct Region as[Below| ->];[lia|rewrite YvO by lia;lia].
}
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.QkD.Ybwf u s(strlit "cur_cont")(proj1 Mu)
(proj2 active_writer_table)(proj2 ProofBatch0066.QkD.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.QkD.Ybwf u s(strlit "ev")(proj1 Mu)
(proj1 active_writer_table)(proj1 ProofBatch0066.QkD.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Active. }
destruct(YbE z x(Yfl(strlit "cur_cont")24)(Var Local(strlit "snapshot"))
(rec+n2w 24)%w w(Ydy z _ rec 24 Curz)Snapshot Store)as(_ & _ & Keep).
destruct(Ybi _ _ _ _ Store)as(_ & Globals).
exists ev,rec;rewrite Globals;split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|]]]]].
assert(After:YgE x ev a).
{ apply(YtZ s x ev a Layout PrepLogs);intros addr Later.
rewrite Keep.
- exact(f_equal(fun m=>m addr)(f_equal fst Same)).
- intro Eq;apply(f_equal w2n)in Eq;rewrite YvO in Eq by lia;lia. }
exact After.
Qed.

Theorem YbMl input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
setter_tables_from start(lower+1) ->Y3j start lower ->
lower<=clock x ->reached QG.entry_call start Ycq x ->
exists ev rec,
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
YgE x ev(rec+n2w 16)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
destruct(YeSI input ctxt s0 k x lower D Prior Saved Setters Rows Low At)
as(ev & rec & E & C & Fr & Floor & Gap & l & data & Older & Rest).
exists ev,rec;split;[exact E|split;[exact C|exists l,data;split;[|exact Rest]]].
destruct Fr as(_ & Room & _);change scratchEnd with 2965299200 in Room.
rewrite YvO in Older by(change(dimword 64)with 18446744073709551616;lia).
rewrite YvO by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbgP.

Module Qc64.
Import Qbd.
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
Import Qun QBa QbV QfD QvX.
Open Scope N_scope.
Import Qeq Qrd QwK Qak QY QN QT QU Qca Qbp Qay QaC.
Import QH6 Qun Qa1 Qek QfD.
Import QcW Qs4 QcZ.
Import Qa7 Qbh QBM.
Import QBN.
Import Qbj QFP QHl QkS Qyd QJ QiV.
Import Qa2 ProtectedGlobal Qdu QHd QGL QgS.
Import QfF Qel Qjp QjL.
Import Qcc Qbq QQ QHG Qmo QbF QZ.
Import QJ5 QAA QwQ QdW QeO QaK Qag Qac QbK.
Import Qs9 Qq1.
Local Opaque evaluate.
Import QcR QrV QaQ Qcl Qav Qeh Qbl Qaf QG.
Import SourceSemantics.
Import Qaj Qam.
Import Qah Qce Qbw QbU Qbv Qao QaV.
Import QcY Qv5 QrV QbK QcR QDt Qok.
Import QkO QbB QhG QKw QcW Qab.
Import QLG.
Import QWu Qc7 Q9j QhN Qabr Qd1 Qyb Qbe Qcv Qagd Qbr Qap QaF QaJ Qns QdH Qb1.
Import Qhz QND Q8m Qjb Qax Qbi QaP Qbz.
Import QZ Qmn QacA.
Import asm.
Import panLang.
Import QfU QXc QRT.
Import Parameters.
Import QnH.
Import Qy7 Qqv QsF Qaa.
Import QHM QHN.
Import QO2 Qby Qt4 Qxf QbK QiM Qaj Qau.
Import SourceSemantics Parameters.
Import Qae1.
Import Qss.
Import QJh.
Import QpM Qiy QaE.
Import QPi QdB QaNg.

Import Qgh Qyc Q6n.
Import QaK8 Qjn QFs.

Import QrW Q5T Qbk Qcw QaW Qav QbWP.
Import Lia.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yiw1 {F}(en t:state 64 F)rv:
evaluate(Ycln,en)=(Some(panSem.Return rv),t) ->
clock t+1<=clock en.
Proof.
change(evaluate(Seq Skip(Seq Ybd2 Ybqp),en)=(Some(panSem.Return rv),t) ->clock t+1<=clock en).
rewrite Y4u;intro Run.
pose proof(Ye1L _ _ _ _ _ _ Run)as NZ.
destruct(Ydl _ _ _ _ _(fun s z w E=>no_return_sound(Ybd2,s)eq_refl _ _ E w eq_refl)Run)as(mid & Call & Rest).
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & rt & v & u & _ & _ & Body & _ & ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock u<=clock en-1)in T.
pose proof(evaluate_clock _ _ _ _ Rest)as L;change(clock t<=clock u)in L;lia.
Qed.

Lemma YhFb:no_return depth_authorizations=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YioY {F}(en fin entry:state 64 F)rv:
code en=Yi ->evaluate(YaX,en)=(Some(panSem.Return rv),fin) ->
reached YaX en Ycy entry ->
clock fin+1<=clock(snd(evaluate(Ycy,entry))).
Proof.
intros C Run At.
destruct delegation_body_cut as(Closed & Init & End).
destruct(Yft _ _ _ Closed _ _ _ _ C Init End At)as(site & x & Call & R & Sub).
rewrite depth_message_origin in R,Run;rewrite Y4u in Run.
destruct(Ya5 _ _ _ _ R)as[(<- & _)|(a & u & Edge & Tail)];[discriminate Call|];inversion Edge;subst.
- rewrite(YaT _ _ nested_delegation_excluded Skip _ _ _ C eq_refl Tail)in Call;discriminate.
- match goal with E:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as <- end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & v & E & Path)];[discriminate Call|].
unfold YbdS in E,Run;inversion E;subst.
destruct(Yara false _ _ _ _ _ _ _ Run)as(val1 & z1 & Read1 & Body1 & ->).
match goal with H:eval en _=Some _ |- _=>rewrite H in Read1;injection Read1 as <- end.
rewrite depth_environment_shape in Path,Body1.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & v & Step & More)];[discriminate Call|];inversion Step;subst.
destruct(Yara false _ _ _ _ _ _ _ Body1)as(val2 & z2 & Read2 & Body2 & ->).
match goal with H:eval(set_var _ _ _)_=Some _ |- _=>rewrite H in Read2;injection Read2 as <- end.
destruct(Ya5 _ _ _ _ More)as[(<- & _)|(q & v & Step' & Rest)];[discriminate Call|];inversion Step';subst.
+ destruct(Ydl _ _ _ _ _(fun s z w E=>no_return_sound(depth_authorizations,s)YhFb _ _ E w eq_refl)Body2)as(after & Auth & Suffix).
pose proof(Yiw1 _ _ _ Suffix)as Tick.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ Rest Sub))as B.
rewrite Auth in B;exact(N.le_trans _ _ _ Tick B).
+ assert(Code:code v=Yi)by(match goal with H:evaluate(depth_authorizations,_)=(None,_) |- _=>exact(eq_trans(evaluate_code_invariant _ _ _ _ H)C)end).
pose proof(YaT _ _ nested_delegation_excluded _ _ _ _ Code dispatch_suffix_excludes Rest)as No;rewrite No in Call;discriminate Call.
Qed.
End Qc64.

Module QbHA.
Import QaXb QbDS.
Import QbDT.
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
Import QaLj QXq QpM Qah Qce QaE Qag Qap Qb1 Qbzt Qbwt Qbey QaaB QamL Qaog QrW QaWR Qaa QJ Qao Qaf QG QWv Qc5 QaGX Qblv QQ QN QT Qays Qab Qau Qaj QA3 Qam QdH QY QJh Qad6 QCz.
Open Scope N_scope.
Local Opaque evaluate.

Import QaOZ Qaw QvL Q7b QbU QYb QW2 QaLj Qdd Qb1 QWv QMk QMC Q5T.
Import QaQ QfD Qai QdE Qa9D Qa6W QvS.
Import Qe6 QcL0 Qc64 Qbct QaW QbZf.
Open Scope N_scope.
Definition YaKk {F}(start:state 64 F)lower:=forall prep en,
reached QG.entry_call start preparation prep ->lower<=clock prep ->
reached preparation prep YaX en ->Yx en=Yx prep ->
(exists rv fin,evaluate(YaX,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
YbYi en.

Theorem YhWW input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YbIG start(lower+1) ->Y7x start(lower+1) ->
Ybjl start(lower+1) ->YaKk start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same(rv & fin & Result & Cut)ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
split.
2:{ pose proof(Yn _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(YioY en fin entry rv
(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ At Step))Result Visit)as Bound.
assert(ClockEnd:lower+1<=clock fin+1)by lia.
destruct(YgOl entry(YgOm entry(lower+1) (N.le_trans _ _ _ ClockEnd Bound)
(Writers prep en entry At Step Same Visit)))as(Cat & Gate & J & Dt & W).
exact(YfSY input ctxt s0 k entry D(Yn _ _ _ _ _ _ At ToEntry)Cat Gate J Dt W). }
exact(YeSK input ctxt s0 k prep en lower ev msg te count D U P
(Ydma start(lower+1)M(Yad _ _ _ D)U P Catalog Create)
At Time Same Active Msg Te Cnt Pos).
Qed.
End QbHA.

Module QmW.
Import QaXb QbDS.
Import QaN.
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
Import QaLj QXq QpM Qah Qce QaE Qag Qap Qb1 Qbzt Qbwt Qbey QaaB QamL Qaog QrW QaWR Qaa QJ Qao Qaf QG QWv Qc5 QaGX Qblv QQ QN QT Qays Qab Qau Qaj QA3 Qam QdH QY QJh Qad6 QCz.
Open Scope N_scope.
Local Opaque evaluate.

Import QaOZ Qaw QvL Q7b QbU QYb QW2 QaLj Qdd Qb1 QWv QMk QMC Q5T.
Import QaQ QfD Qai QdE Qa9D Qa6W QvS.
Import Qe6 QcL0 Qc64 Qbct QaW QbZf.
Open Scope N_scope.
Import QbHA QaY9.
 
Definition Yh6 {F}(start:state 64 F)lower:=
Y3j start lower /\YaKk start lower.

Lemma Yn2 {F}(start:state 64 F)low high:
low<=high ->Yh6 start low ->Yh6 start high.
Proof.
intros Le(Exit & Ret);split.
- intros prep en At Time Step Same E;exact(Exit prep en At ltac:(lia)Step Same ltac:(lia)).
- intros prep en At Time Step Same(rv & fin & Done & Last).
exact(Ret prep en At ltac:(lia)Step Same(ex_intro _ rv(ex_intro _ fin(conj Done(N.le_trans _ _ _ Le Last))))).
Qed.
Theorem YhV9 input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YbIG start(lower+1) ->Y7x start(lower+1) ->
Ybjl start(lower+1) ->Yh6 start lower.
Proof.
intros D start U P Cat Create Sites.
exact(conj(YhWj input ctxt s0 k lower D U P Cat Create Sites)
(YhWW input ctxt s0 k lower D U P Cat Create Sites)).
Qed.

 
Theorem YewS input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YbIG start(lower+1) ->Y7x start(lower+1) ->
(lower<=clock start ->Ybjl start(lower+1)) ->Yh6 start lower.
Proof.
intros D start U P Cat Create Sites.
destruct(N.le_gt_cases lower(clock start))as[InRange|Past].
- exact(YhV9 input ctxt s0 k lower D U P Cat Create(Sites InRange)).
- split;intros prep en At Time;pose proof(YaH _ _ _ _ At);lia.
Qed.
End QmW.

Module QaGC.
Import QbDT.
Import Qe6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QND QaV Q6n QpM QhN Qbe Qag Qcv QdH Qns Qd1 Qbv QN5 Qbr Qb1 Qap Qeq QaF QaJ Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque Yi guestAst.

Import QaoX QaE QaTH QdS Q9j Qbq Qaj Qaa QaN Qai Qaw QbZ.

Import QaQ QfU QZg QLP QlO Qn1 Qa01 QW2 QaXK Qfc Qeo QjQ QZc QiN QpM QJh QrW Qae1 QabH Qb1 QQ8 QJ Qao Qns QZ Qau QaHp Qbr Qag.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYb Qfc QW2 QZg QWv Qc5 Qeo QjQ Qap Qy9 QG QQ QT QN QJ QZ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QaQ QdH QbU Qag Qaf QpM QMk QMC Qah Qce QUc QBw.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfc QW2 QZg QWv Qeo QjQ Qap Qy9 QG QQ QT QN QJ Qau Qaj QU QY Qaa Qac QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM Qao QO2 Qmn Qn1 QTM Qxx QCr Qai QaQ QdH QbU Qag Qaf QpM QMk QMC Qah Qce QUc QBw.
Import Qab QZ Qc5 QaaB QYb.
Open Scope N_scope.
Import QpU QaaB.
Import QacA QbP QQ8 QaE QA5 QDD Qfc QaOZ Qaw Qaz Qap QXq QiN QbF Qb1 QkD QdE.
Example opening_arena_check:arena_check(Yp4 YbKP(strlit "frame_new"))YfI=true.
Proof. vm_compute;reflexivity. Qed.


Import QpU Qq5 QbHA.
Definition YaZl {F}(field:word 64->word 64->Prop)(start:state 64 F)lower:=forall prep en ev rec msg,
reached QG.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
reached preparation prep YaX en ->Yx en=Yx prep ->
(exists rv fin,evaluate(YaX,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
(forall a,a=(ev+n2w 112)%w \/field ev a ->Ydiv en msg a).

Definition YgVw {F}:=@YaZl F YaaX.
Definition Yczm {F}:=@YaZl F YdkO.

Theorem Ye1f input ctxt s0 k lower(field:word 64->word 64->Prop):
(forall ev a,field ev a ->YbMm ev a) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YaZl field start lower ->
forall s en fin ev rec v,
reached QG.entry_call start preparation s ->YD s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YG ev ->w2n rec+104<=w2n ev ->
reached preparation s YaX en ->Yx en=Yx s ->
evaluate(YaX,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
forall a,field ev a ->memory fin a=memory en a.
Proof.
intros Class D start U P Setters Sites prep en fin ev rec v Site Ev Cur Fr Gap Inside Same Run Cut a Field.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
assert(Time:lower<=clock prep)by(pose proof(YaH _ _ _ _ Inside);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Ya5i input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg & Value & Ext).
assert(A:YD en ev)by(unfold YD in *;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yj en ev 112=panSem.Word msg)by(unfold Yj in *;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:YdJ ev)by(apply YkS;rewrite <-(proj2 Me);apply(Yca en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Cut)))V Ext)as Auth.
assert(Init:QaHp.word_locals start).
{ change(QaHp.word_locals s0);eapply YdqO;[exact D|apply YaSM]. }
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(High:w2n ev<=w2n a).
{ destruct(Yb6O _ _(Class ev a Field))as(i & Fits & ->);rewrite Yq by(cbn in Fits;intuition lia);lia. }
assert(Away:forall i,List.In i[48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ destruct(Yb6O _ _(Class ev a Field))as(i & Fits & ->);intros j J Eq;apply(f_equal w2n)in Eq.
rewrite !Yq in Eq by(cbn in Fits,J;intuition lia);cbn in Fits,J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached YaX en p s ->YJ p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/ cell=a ->
YeI b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(YcUe input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite Yq by lia|];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
apply(YirB en fin ev msg v a Me A V Cells Fr Ext(Class ev a Field));[| |exact Run].
- intros p x At;exact(proj1(YdPd QG.entry_call start p x(proj1 M)eq_refl Init(Yn _ _ _ _ _ _ Hit At))).
- intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold YDU in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
+ exact(YgH body(set_locals ls(dec_clock x))a(YN _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qbw.checked_callee _ _ _ _ _ _(YN _ _ C _ _ At)Enter)r z Body).
+ pose proof Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaF,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ C _ _ At)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in *.
assert(R:reached YaX en YaF entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:Yj x ev 112=panSem.Word msg).
{ apply(Ybvp en x ev msg site args C V);try assumption.
apply(YbnH en ev msg Me A Cells V Ext(proj1 Fr)).
intros;eapply Delegate;try eassumption;now left. }
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
pose proof(YbKO start prep en entry lower ev rec a M(Yad _ _ _ D)U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(Yn _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(pose proof(YbY7 _ _ _ _ _ _ _ _ Run R Body);lia).
exact(YcOE input ctxt s0 k entry ev msg a r z D Global(eq_trans G A)Cells Msg Ext Floor Away
(YbbK entry a _(path_mapped _ _ _ _ Me R)Ord)
(YbOE input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r(lower+1)a Setters Global Body Good End))Body Good).
Qed.

Theorem Ya8G input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YgVw start lower ->YcN8 start lower.
Proof. exact(Ye1f input ctxt s0 k lower YaaX(fun ev a H=>or_introl H)). Qed.
Definition YgVA {F}(start:state 64 F)lower:=forall prep en ev rec msg,
reached QG.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->
reached preparation prep YaX en ->Yx en=Yx prep ->
(exists rv fin,evaluate(YaX,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->
forall a,a=(ev+n2w 112)%w \/YbMm ev a ->YjN4 en msg a.

Theorem Yatk input ctxt s0 k lower field:
(forall ev a,field ev a ->YbMm ev a) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgVA start lower ->YaZl field start lower.
Proof.
intros Class D start Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Choice.
assert(Field:addr=(ev+n2w 112)%w \/YbMm ev addr)by(destruct Choice;[now left|right;now apply Class]).
pose proof(Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field)as Raw.
intros te count T Cnt Pos entry InDeleg site s f args b ls rt Site Call Sel Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root Depth)as Hit.
pose proof(Yn _ _ _ _ _ _ Hit InDeleg)as At.
destruct Layout as((Lo & Hi & Al) & Ev & _).
assert(Off:exists i,List.In i[112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|].
destruct(Yb6O _ _ F)as(i & I & E);exists i;split;[now right|exact E]. }
destruct Off as(i & Off & Eq).
change(w2n ev+280<=2965299200)in Hi.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(High:scratchStart<=w2n addr)by(rewrite Eq,Yq by(cbn in Off;intuition lia);lia).
apply(Yck8 Ycy entry b(set_locals ls(dec_clock s))addr
(YbQ _ _ _ _ _ _ _ _ _ Site Call Enter)).
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ en _ _(YN _ _(proj1 M)_ _ Hit)depth_keeps_active InDeleg))as G.
assert(Active:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals en=globals prep)).
refine(YfNx input ctxt s0 k entry ev addr D At(eq_trans G Active)High _ _).
- intros j J Bad;rewrite Eq in Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(cbn in Off,J;intuition lia).
cbn in Off,J;intuition lia.
- intros q u g xs body loc sh Visit Here SelG Diff E;destruct(YcNN g SelG)as[->|[->|Other]].
+ exact(YcST start u q xs body loc sh addr M(Yad _ _ _ D)(Yn _ _ _ _ _ _ At Visit)Here E High).
+ exact(YckO input ctxt s0 k entry q u xs body loc sh addr D At Visit Here E High).
+ exact(Raw te count T Cnt Pos entry InDeleg q u g xs body loc sh Visit Here Other Diff E).
Qed.
Theorem YaRi input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YaKk start lower ->YgVA start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field
te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Diff Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:YD en ev)by(unfold YD;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_ & Hi & _);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:YdJ ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite <-(proj2 Me);
exact(YaHl en ev Me Record i ltac:(lia)Align)]. }
assert(Off:exists i,List.In i[112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|];destruct(Yb6O _ _ F)as(i & I & E);exists i;split;[now right|exact E]. }
destruct Off as(i & Off & ->).
apply(Yck8 Ycy entry b _ _(YbQ _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(YbF5 input ctxt s0 k en entry ev msg _ D(Raw prep en Root Time Depth Same Exit)At Deleg
(preparation_depth_arenas start prep en lower M(Yad _ _ _ D)U P Root Time Same)
Active(proj1 Record)Cells Msg Ext _ _ _).
- rewrite Yq by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(YbFb start en rec _(proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite Yq by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End QaGC.

Module QcL2.
Import QbHA QbDT QaGC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb1 QrW QaaB Qau Qc5 QZ QaE Qaj QQ Qab Qai QXq Qq5 Qe6 Qaa QN QYb QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ye1l input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YaKk start lower ->YaZl(fun ev a=>a=(ev+n2w 136)%w)start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field
te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:YD en ev)by(unfold YD;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_ & Hi & _);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:YdJ ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite <-(proj2 Me);
exact(YaHl en ev Me Record i ltac:(lia)Align)]. }
assert(Off:exists i,List.In i[112;136] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|Eq];[exists 112|exists 136];split;cbn;auto. }
destruct Off as(i & Off & ->).
apply(Yck8 Ycy entry b _ _(YbQ _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(YbF5 input ctxt s0 k en entry ev msg _ D(Raw prep en Root Time Depth Same Exit)At Deleg
(preparation_depth_arenas start prep en lower M(Yad _ _ _ D)U P Root Time Same)
Active(proj1 Record)Cells Msg Ext _ _ _).
- rewrite Yq by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(YbFb start en rec _(proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite Yq by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End QcL2.

Module QcL3.
Import QbHA QbDT QaGC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QND QaV Q6n QpM QhN Qbe Qag Qcv QdH Qns Qd1 Qbv QN5 Qbr Qb1 Qap Qeq QaF QaJ Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.

Open Scope N_scope.
Local Opaque evaluate.

Local Opaque Yi guestAst.

Import QaoX QaE QaTH QdS Q9j Qbq Qaj Qaa QaN Qai Qaw QbZ.

Import QaQ QfU QZg QLP QlO Qn1 Qa01 QW2 QaXK Qfc Qeo QjQ QZc QiN QpM QJh QrW Qae1 QabH Qb1 QQ8 QJ Qao Qns QZ Qau QaHp Qbr Qag.


 
Theorem YgVv input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YaZl(fun ev a=>a=(ev+n2w 136)%w)start lower ->
forall prep en ev rec,
reached QG.entry_call start preparation prep ->lower<=clock prep ->YD prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YG ev ->w2n rec+104<=w2n ev ->
reached preparation prep YaX en ->Yx en=Yx prep ->
(exists rv fin,evaluate(YaX,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->
Ya3L en(ev+n2w 136)%w.
Proof.
intros D start U P Setters Sites prep en ev rec Site Time Ev Cur Fr Gap Inside Same Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(Ya5i input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg & Value & Ext).
assert(A:YD en ev)by(unfold YD in *;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yj en ev 112=panSem.Word msg)by(unfold Yj in *;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:YdJ ev)by(apply YkS;rewrite <-(proj2 Me);apply(Yca en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same Exit V Ext)as Auth.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
set(a:=(ev+n2w 136)%w).
assert(Ha:w2n a=w2n ev+136)by(unfold a;rewrite Yq by lia;reflexivity).
assert(Away:forall i,List.In i[48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;rewrite Ha,Yq in Eq by(cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached YaX en p s ->YJ p(strlit "set_delegation")args ->
QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/ cell=a ->
YeI b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(YcUe input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite Yq by lia|rewrite Ha];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold YDU in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
- exact(YgH body(set_locals ls(dec_clock x))a(YN _ _ C _ _ At)
(Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _)
(Qbw.checked_callee _ _ _ _ _ _(YN _ _ C _ _ At)Enter)r z Body).
- pose proof Enter as(vs & Args & Lookup & Tick).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaF,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ C _ _ At)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in *.
assert(R:reached YaX en YaF entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:Yj x ev 112=panSem.Word msg).
{ apply(Ybvp en x ev msg site args C V);try assumption.
apply(YbnH en ev msg Me A Cells V Ext(proj1 Fr)).
intros;eapply Delegate;try eassumption;now left. }
pose proof(proj2(Yam _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
pose proof(YbKO start prep en entry lower ev rec a M(Yad _ _ _ D)U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(Yn _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(destruct Exit as(rv & fin & Run & Cut);pose proof(YbY7 _ _ _ _ _ _ _ _ Run R Body);lia).
exact(YcOE input ctxt s0 k entry ev msg a r z D Global(eq_trans G A)Cells Msg Ext Floor Away
(YbbK entry a _(path_mapped _ _ _ _ Me R)Ord)
(YbOE input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r(lower+1)a Setters Global Body Good End))Body Good).
Qed.
End QcL3.

Module QclO.
Import QbHA QbDT QaGC QcL3 Qb4O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QOF QY QT Qb1 Qdd QaoX Qeq Qau Qax Qce Qj7 QZ QbF Qap Qko Qf7 QaE Qaj Qcu QbO QatK QR8 QbK QQ QbZ QaQ Q2J QAf QdH Q9s QLw Qmc QlO QfC QqM Qab Qai Qvm QaH Qf1 Qbq QQ8 Q61 Qe6 QbgG Q07 Qeo QjQ QJ Qag QqG Qj4 Qcl Qn1 QfD Qft QaxY Qaa QN QG Qay QkD Qaw.
Open Scope N_scope.
Local Opaque evaluate.

Local Opaque Yi guestAst.

Local Example prepare_heap_checks:YjK[]YaX=true /\YhO YaX=true /\
excludes_site YlV Yl9 YaX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Theorem YkNm input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YaZl(fun ev a=>a=(ev+n2w 136)%w)start lower ->
YaKk start lower ->
forall prep en fin ev rec cut v,
reached QG.entry_call start preparation prep ->lower<=clock prep ->YD prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YG ev ->w2n rec+104<=w2n ev ->
reached preparation prep YaX en ->Yx en=Yx prep ->
scratchStart<=w2n cut ->w2n cut<w2n ev ->YgE en ev cut ->Y7 en ->YdS(w2n cut)(globals en) ->
Ycp en ev rec ->
(forall a,YdW en ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a /\w2n a<w2n ev)) ->
evaluate(YaX,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Ycp fin ev rec /\(forall a,YdW fin ev a ->YdW en ev a) /\
memory fin(ev+n2w 88)%w=memory en(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep en fin ev rec cut v Site Time Ev Cur Fr Gap Inside Same Low Below Fresh Arena Order Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(Ya5i input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg & Value & Ext).
assert(A:YD en ev)by(unfold YD in *;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yj en ev 112=panSem.Word msg)by(unfold Yj in *;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:YdJ ev)by(apply YkS;rewrite <-(proj2 Me);apply(Yca en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(YgVv input ctxt s0 k lower D U P Setters Auth136 prep en ev rec Site Time Ev Cur Fr Gap Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))as Out136.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(YP _ _ _ _ Run Me)as Mf.
assert(Keep:forall a,YdW en ev a ->memory fin a=memory en a).
{ intros a O.
assert(Cell:scratchStart<=w2n a /\w2n a<w2n ev+192 /\Ya3L en a).
{ destruct(Where a O)as[->|[->|(Hi & Lo)]].
- rewrite Yq by lia;split;[lia|split;[lia|]].
apply(YclV input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order);[rewrite Yq by lia;lia|right;reflexivity].
- rewrite Yq by lia;split;[lia|split;[lia|exact Out136]].
- split;[lia|split;[lia|]].
exact(YclV input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order a Hi(or_introl Lo)). }
destruct Cell as(Sc & Bl & Calls).
exact(YcOa en fin ev msg v a Me A V Cells Ext Sc Bl Calls Run). }
assert(O88:YdW en ev(ev+n2w 88)%w)
by(destruct Pk as(tab & keys & nodes & ord & cap & size & stride & P136 & _);left;exists tab;split;[exact P136|left;reflexivity]).
split;[|split;[intros a O;exact(Y30 en fin ev rec a Pk Keep O)|exact(Keep _ O88)]].
apply(YmX en fin ev rec Pk(Yzc en fin Me Mf));[|exact Keep].
intros low L;destruct prepare_heap_checks as(Marks & Pure & No).
exact(YWE YaX en fin low _ C Marks Pure No L Run I).
Qed.

 
Theorem YkNl input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YaZl(fun ev a=>a=(ev+n2w 136)%w)start lower ->
YaKk start lower ->
forall prep s ev rec cut,
reached QG.entry_call start preparation prep ->lower<=clock prep ->YD prep ev ->
FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YG ev ->w2n rec+104<=w2n ev ->
scratchStart<=w2n cut ->w2n cut<w2n ev ->
(forall en,reached preparation prep YaX en ->Yx en=Yx prep ->
YgE en ev cut /\Y7 en /\YdS(w2n cut)(globals en)) ->
Ycp prep ev rec ->
(forall a,YdW prep ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a /\w2n a<w2n ev)) ->
evaluate(preparation,prep)=(None,s) ->lower<=clock s ->Ycp s ev rec /\(forall a,YdW s ev a ->YdW prep ev a) /\
memory s(ev+n2w 88)%w=memory prep(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep s ev rec cut Site Time Ev Cur Fr Gap Low Below Hyp Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
pose proof(YP _ _ _ _ Run Mp)as Ms.
destruct(QaH.YaQ YI preparation prep)as(cost & Work).
destruct(YCh prep s cost(proj1 Mp)Run Work)
as[(Same & _)|(en & z & value & i & Ce & In & Call & W & Out & Cost & Dom & Visit)].
- destruct(Yaxc prep s ev rec Same Mp Ms Pk)as(A & B);split;[exact A|split;[exact B|exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Same))]].
- assert(Men:mapped en)by(split;[exact Ce|rewrite Dom;exact(proj2 Mp)]).
destruct(Yaxc prep en ev rec In Mp Men Pk)as(Pen & Oen).
destruct(Hyp en Visit In)as(Fresh & Arena & Order).
destruct(YkNm input ctxt s0 k lower D U P Setters Auth136 Rows prep en z ev rec cut value
Site Time Ev Cur Fr Gap Visit In Low Below Fresh Arena Order Pen(fun a A=>Where a(Oen a A))Call ltac:(pose proof(Ya4 _ _ _ _ _ _ _ _ Visit Run Call);lia))as(Pz & Oz & Kz).
pose proof(YP _ _ _ _ Call Men)as Mz.
destruct(Yaxc z s ev rec Out Mz Ms Pz)as(Ps & Os).
split;[exact Ps|split;[intros a A;exact(Oen a(Oz a(Os a A)))|]].
rewrite(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Out:memory s=memory z)),Kz;exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst In:memory en=memory prep)).
Qed.

 
Theorem Ye1k input ctxt s0 k x lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->YaZl(fun ev a=>a=(ev+n2w 136)%w)start lower ->
YaKk start lower ->YcN8 start lower ->
lower+1<=clock x ->reached QG.entry_call start Ycq x ->
exists ev rec l,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\
YG ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\Ycp x ev rec /\
(forall a,YdW x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n rec+104<=w2n a /\w2n a<w2n ev)) /\
YBC x ev rec l /\Yj x ev 88=panSem.Word l.
Proof.
intros D start U P Setters Auth136 Rows OpF Low At.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
destruct(YccK start x C At)as(s & z & Clock & Site & Store & Same & w & Snapshot).
destruct(Yauc start s C Site)
as(opening & u & frame & done_ & ret & Earlier & Open & Enter & Run & Kind & (msg & Msg & Op) & InData & OutData & Path & Prep).
destruct(YbAb start opening msg C Open Op)as(proc & Time & Process & Ptr & _).
pose proof(YbMu start proc msg(lower+1)Map
(YQQ start(lower+1)Map Base U P)ltac:(lia)Process Ptr)as Extent.
pose proof(Ycve start opening YnZ(lower+1)Map Base U P eq_refl Open ltac:(lia))as Arenas.
assert(A:Y7 frame)by(unfold Y7,YaL in *;
rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(YeD input ctxt s0 k QG.entry_call
(Yh guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent & Parent).
pose proof(YeD input ctxt s0 k QG.entry_call
(Yh guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Prev.
pose proof(YeD input ctxt s0 k QG.entry_call
(Yh guestFn_frame_open)frame(strlit "evm_empty")D Enter ltac:(cbn;auto))as EmptyFrame.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(Ybst frame done_ parent(n2w 0)msg ret Mf A Extent Parent Prev Kind Msg Run)
as(ev & rec & Returned & Active & Current & Gap & Cells & Value & Floor & Away).
assert(FA:YaHh frame).
{ destruct A as(h & fp & sp & (_ & Fp & Sp) & _ & _ & Lo & Order & Hi & _).
exists fp,sp;auto 8. }
destruct(YaPM frame done_ ret(proj1 Mf)FA Run)as(allocated & Exact & Layout).
rewrite Returned in Exact;injection Exact as <-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_ & Room & _);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply YvO;lia).
assert(Above:scratchStart<=w2n a)by lia.
assert(Below:w2n a<w2n ev)by lia.
pose proof(YFR frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(YamZ frame done_ ret(proj1 Mf)Run)as(_ & cursor & Key & Order).
rewrite Current in Key;injection Key as <-.
assert(OpenedOrder:YdS(w2n a)(globals done_)).
{ destruct Order as(fp & sp & Fp & Sp & Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(YbeZ frame done_ parent(n2w 0)msg ret Mf Parent Prev Kind Msg Run)
as(other & linked & Other & _ & Linked & _ & _ & Logs & AddressOrder).
rewrite Returned in Other;injection Other as <-;rewrite Current in Linked;injection Linked as <-.
assert(StartLogs:YgE done_ ev a).
{ apply(YcnB done_ ev a Logs);intros l data L Data;
pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:YgE u ev a).
{ apply(YtZ done_ u ev a Layout StartLogs);intros addr _;
exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
pose proof(YP _ _ _ _ Run Mf)as Md.
assert(EmptyDone:Ybd done_).
{ pose proof(YeD input ctxt s0 k QG.entry_call _ u(strlit "evm_empty")D Path ltac:(cbn;auto))as(e & Ee).
exists e;rewrite <-(f_equal snd OutData:globals u=globals done_);exact Ee. }
destruct(YbIB input ctxt s0 k frame done_(n2w 0)msg ret D Enter Kind Msg Run DoneArena EmptyDone)
as(child & rec' & Ret' & Cur' & _ & Full).
rewrite Returned in Ret';injection Ret' as <-;rewrite Current in Cur';injection Cur' as <-.
pose proof(Full ltac:(destruct Layout as(_ & Roof & _);lia))as Pd.
destruct(YbG9 input ctxt s0 k frame done_(n2w 0)msg ret D Enter Kind Msg Run DoneArena EmptyDone)
as(child & rec' & Ret' & Cur' & Where).
rewrite Returned in Ret';injection Ret' as <-;rewrite Current in Cur';injection Cur' as <-.
destruct(Ydwp frame done_ parent(n2w 0)msg ret Mf EmptyFrame Parent Prev Kind Msg Run)
as(child & rec' & l & Ret' & Cur' & L88 & Pl).
rewrite Returned in Ret';injection Ret' as <-;rewrite Current in Cur';injection Cur' as <-.
destruct(Yaxc done_ u ev rec OutData Md Mu Pd)as(Pu & Ou).
assert(Gu:globals u=globals done_)by exact(f_equal snd OutData).
assert(SiteU:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(ActU:YD u ev)by(unfold YD;rewrite Gu;exact Active).
assert(CurU:FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gu;exact Current).
assert(Hyp:forall en,reached preparation u YaX en ->Yx en=Yx u ->
YgE en ev a /\Y7 en /\YdS(w2n a)(globals en)).
{ intros en Depth In.
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
split;[|split;[unfold Y7,YaL in *;rewrite G;exact DoneArena|rewrite G;exact OpenedOrder]].
apply(YtZ u en ev a Layout FromOpen);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(WhereU:forall c,YdW u ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n a<w2n c /\w2n c<w2n ev)).
{ intros c O;destruct(Where c(Ou c O))as[E|[E|(Lo & Hi)]];[left;exact E|right;left;exact E|right;right;lia]. }
destruct(YkNl input ctxt s0 k lower D U P Setters Auth136 Rows u s ev rec a SiteU ltac:(lia)ActU CurU Layout Gap
Above Below Hyp Pu WhereU Prep ltac:(lia))as(Ps & Os & K88s).
assert(Ops:forall j,(j=8 \/j=232) ->memory s(ev+n2w j)%w=memory u(ev+n2w j)%w).
{ intros j J.
assert(Af:YaaX ev(ev+n2w j)%w)by(exists j;split;[destruct J as[-> | ->];cbn;tauto|reflexivity]).
destruct(YaQ YI preparation u)as(jj & W).
destruct(YCh u s jj(proj1 Mu)Prep W)
as[(Eq & _)|(en & fin & v & cost & C' & SameE & Body & Grade & End & _ & _ & Inside)].
- now rewrite(f_equal fst Eq:memory s=memory u).
- assert(Cut:lower<=clock fin)by(pose proof(Ya4 _ _ _ _ _ _ _ _ Inside Prep Body);lia).
rewrite(f_equal fst End:memory s=memory fin),(OpF u en fin ev rec v SiteU ActU CurU Layout Gap Inside SameE Body Cut _ Af).
now rewrite(f_equal fst SameE:memory en=memory u). }
pose proof(path_mapped _ _ _ _ Map At)as Mx.
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
assert(Mz:mapped z).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dz & _ & _ & _ & _ & _ & Cz & _).
split;[rewrite <-Cz;exact(proj1 Mx)|rewrite <-Dz;exact(proj2 Mx)]. }
assert(Sz:Yx z=Yx s)by exact Same.
destruct(Yaxc s z ev rec Sz Ms Mz Ps)as(Pz & Oz).
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.QkD.Ybwf u s(strlit "cur_cont")(proj1 Mu)
(proj2 active_writer_table)(proj2 ProofBatch0066.QkD.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.QkD.Ybwf u s(strlit "ev")(proj1 Mu)
(proj1 active_writer_table)(proj1 ProofBatch0066.QkD.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Active. }
assert(WhereZ:forall c,YdW z ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n rec+104<=w2n c /\w2n c<w2n ev))
by(intros c O;exact(Where c(Ou c(Os c(Oz c O))))).
destruct(YlfC z x ev rec w Mz Mx Curz Snapshot Store Layout Gap Pz WhereZ)as(Px & Ox & Kx).
destruct(YdYe z x rec w Curz Snapshot Store)as(Gx & _).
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
+ intros base cap B8 B232;apply Pl;unfold Yj in *;[rewrite <-(F8 8(or_introl eq_refl));exact B8|rewrite <-(F8 232(or_intror eq_refl));exact B232].
+ unfold Yj in *;rewrite F88;exact L88.
Qed.
End QclO.

Module QcL4.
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
Import QDE QaPf QcZz QY QT Qah Qa2 QeO Qel QfF Qce Qj7 QZ QbF Qap Qf7 QaE QbK QaV QQ QqM Qab QkG QdW Q07 Q06 QJ Qac Qag Qaa QN QG Qaer QmS QwQ QhH Qad.
Import QaW QR8.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import Parameters.

Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)Ymd)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.


Theorem YlyE input ctxt s0 k s t ev rec ret cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->
Ybd s ->YD s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ycp s ev rec ->
(forall a,YdW s ev a ->scratchStart<=w2n a) ->
(forall a,YdW s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall en,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->
forall r z,evaluate(prologue,en)=(r,z) ->Yaf r ->clock t<=clock z ->
forall a,YdW s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Yw2 en a) ->
evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
YgE s ev cut ->scratchStart<=w2n cut ->YbQJ t ev /\
Ycp t ev rec /\(forall a,YdW t ev a ->YdW s ev a) /\
memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w /\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w /\
memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run Fresh High.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YRV _ _ _(proj1 Ms)Run)as(en & z & before & last & Entry & C & Site & Path & Tail & End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yn _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yx en=Yx s)by(unfold Yx;rewrite Mem,Glo;reflexivity).
destruct(YaDf s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen & Oen & _ & _ & _).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yaf rr /\
FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\
forall a,Yen ev rec a ->memory before a=memory z a).
{ destruct Path as[(v & B & _ & S)|(v & handler & B & Err & S & Ch & Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yg9 handler before v Ch Err Catch)as(err & ls & u & rv & _ & Loc & Hand & Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YP _ _ _ _ B Men)).
assert(Em:Ybd st).
{ change(Ybd(Yl st));rewrite Hst;change(Yhq z(strlit "evm_empty")).
refine(YsF _ en z _ _ _ B);change(Ybd(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez & Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Ynl st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys & Safe).
destruct(YJQ st u ev rec rv(proj1 Mst)V R Hand)as(_ & Cu & _).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+ rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+ intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr & B & Flow & Rb & Hb & Kb).
pose proof(YaN _ _ _ _ Site)as Zt;rewrite Run,B in Zt;cbn[snd]in Zt.
specialize(Move en Site Entry rr z B Flow Zt).
destruct(YIT _ _ _ _ Rb Tail)as(G & W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,Yen ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_ & Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YP _ _ _ _ B Men)as Mz.
pose proof(YP _ _ _ _ Run Ms)as Mt.
destruct(YeTN input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold YD;rewrite Glo;exact Ev)Fr Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))
(fun a A=>Move a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R]))B Flow)as(Pz & Oz & K8 & K232 & K88).
assert(Hpz:exists hp,Yo z hp)
by(destruct Pz as(tab & keys & nodes & ord & cap & size & stride & _ & R & _);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp & H & _);exists hp;exact H).
destruct Hpz as(hp & Hpz).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->Yen ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia
|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,YdW z ev a ->memory t a=memory z a)
by(intros a A;exact(Kt a(YaMR z ev rec hp a(Yev z ev rec Pz)Fr Hpz Rlow A))).
split.
2:{
split;[|split;[|split;[|split]]].
- apply(YmX z t ev rec Pz(Yzc z t Mz Mt));[|exact Keep].
intros low(h & H & L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(Y30 z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
}
assert(Fen:YgE en ev cut).
{ unfold YgE,Yj;rewrite Mem;exact Fresh. }
destruct(YgHn input ctxt s0 k en z rr ev rec cut D M Ren
ltac:(unfold YD;rewrite Glo;exact Ev)Fr Pen
(fun a A=>Move a(or_introl(Oen a A)))Fen High B Flow)
as(l & data & Lo & Buf & Header & Slot & Data & Size).
exists l,data;split;[exact Lo|split;[exact Buf|split;[exact Header|]]].
assert(HeaderKeep:forall i,List.In i[0;16] ->Yj t l i=Yj z l i).
{ intros i I;apply Keep;right;exists l;split;[exact Slot|exists i;split;[cbn in I|-*;tauto|reflexivity]]. }
rewrite !HeaderKeep by(cbn;auto);split;[|auto].
unfold Yj;rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl))));exact Slot.
Qed.
End QcL4.

Module QdGz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QOF QY QT Qb1 Qdd QaoX Qeq Qau Qax Qce Qj7 QZ QbF Qap Qko Qf7 QaE Qaj Qcu QbO QatK QR8 QbK QQ QbZ QaQ Q2J QAf QdH Q9s QLw Qmc QlO QfC QqM Qab Qai Qvm QaH Qf1 Qbq QQ8 Q61 Qe6 QbgG Q07 Qeo QJ Qag QqG Qj4 Qcl Qn1 QfD Qft QaxY Qaa QN QG Qay QkD Qaw.
Open Scope N_scope.
Local Opaque evaluate.

Local Opaque Yi guestAst.

Local Example prepare_heap_checks:YjK[]YaX=true /\YhO YaX=true /\
excludes_site YlV Yl9 YaX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 



 



 
End QdGz.

Module QaMs.
Import QaY9 Qa7i QbgP QmW QcL2 QclO QaGC.
Import Qabt QlK.
Import QU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QsB Qgg Qmh QaF QZ QaV QbF QaE Qa3 QbZ Qaa QLw Qs6 QcW.
Import QxG QQs QKo QhN Qah Qce QbU Qcr.
Import QmS QhG Qam QZ4 QB0.
Import Qel.
Import QPe.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.
Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QjQ QZc QfU QQ Qaj Qab Qao Qxx.
Import QlK QkT Qqp.
Import QkG Qdd.
Import Base.
Import panLang.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.
Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Import extra.
Import QO6 Q3B Qbg.
Import Qfg Qeo QjQ Qxx.
Import QYb Q2O QWv QMC QMk Qc5 QbU QrW QpM QAV QJh Qa7 Qau.

Import Qph.
Import Qe6 QXt QtK.
Import Qd7 QadB Qaai QacF Qwc Qeq QkO QtL QeV Ql1 Qdc Qax QkD Qacl Qai QdC Qcl QrV Qdd QcY.
Import Qac QbZ.
Import Qj7 Qa3.
Import Q41 QZ4 QXv Qv5 Qko QZ QkG QaE QQ.
Import QmS Qel QbF Qcw QaF QaW Qay.
Import Qd1 Qbv Qag QdW QVj QG QJ Qaf QN QT Qao Qaa QaV Qbr QhN QQs Qo6 Qap Qah Qce.
Import Qak QkT QY Q8t.
Import QrU QadE.
Import QKo.
Import list.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qce Qah Qap QG QJ Qao Qaf QN QT Qaa Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6 QZ.
Import Qsu QsB QtT Qtu QkG Qph QkD Qko Qfm.

Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QSL.
Import QAr.
Local Opaque evaluate Yi guestAst.
Theorem Yc69 input ctxt s0 k cut x en r fin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
setter_tables_from start(cut+1) ->Y3j start cut ->
Yig start cut ->
cut<=clock x ->reached QG.entry_call start Ycq x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
evaluate(prologue,en)=(r,fin) ->Yaf r ->cut<=clock fin ->
forall cell,w2n rec<=w2n cell ->Yw2 en cell.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YaQp input ctxt s0 k x cut D U P Setters Auth Time At)
as(ev' & rec' & Root & Gap & Cells & Fr & Lo).
pose proof Root as(E1 & E2 & _).
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof Fr as(FLo & FRoof & _);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YN _ _ C0 _ _ Site).
destruct(Ybau start x C0 At)as(saved & Current & Scratch).
rewrite Curx in Current;injection Current as <-.
destruct(Yj en ev 112)as[msg]eqn:Ptr.
intros cell Later.
destruct(classic(YiL en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(Yaor en fin ev msg r Even Ptr Run NoErr)as(D1 & D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _(YasI en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->YdS(w2n w)(globals en) ->Yw2 en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;repeat split;try assumption;lia.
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
Import Q8w QciE QaPf QY QT Qah Qce Qj7 QZ QbF Qap Qf7 QaE Qaj Qij QbK QQ QaQ QqM Qab Qai Q61 QkG QdW Qaf Qeo QjQ QoE QJ Qac Qag QiU Qcl Qn1 QN QG QkD Qam Qav.
Import Qaa QcL4 QdGz Qq5 QpU QaV Qe6 Qfm Qfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QAr.
Local Opaque evaluate Yi guestAst.
Theorem Ylx8 input ctxt s0 k x y ev rec cut:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Ycq x ->
evaluate(Qcl.start_call,x)=(None,y) ->
Ybd x ->YD x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ycp x ev rec ->
(forall a,YdW x ev a ->scratchStart<=w2n a) ->
(forall a,YdW x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->
(forall a,YdW x ev a ->w2n rec<=w2n a) ->
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
setter_tables_from start(cut+1) ->Y3j start cut ->
Yig start cut ->
cut<=clock y ->
YgE x ev(rec+n2w 103)%w ->YbQJ y ev /\
Ycp y ev rec /\(forall a,YdW y ev a ->YdW x ev a) /\
memory y(ev+n2w 8)%w=memory x(ev+n2w 8)%w /\memory y(ev+n2w 232)%w=memory x(ev+n2w 232)%w /\
memory y(ev+n2w 88)%w=memory x(ev+n2w 88)%w.
Proof.
intros D start M At Call Empty Act Cur Fr Gap Rlow Pk Scr Out Bound U P Se Auth Sites Time Fresh.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YP _ _ _ _ Call Mx)as My.
pose proof(evaluate_clock _ _ _ _ Call)as Le.
pose proof(Yaw0 _ _ _ _ _ Call)as Tick.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & [= <-] & L & Body & _ & ->).
destruct(Qij.YiS6)as(ps & Fn).
pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|exact Tick]]. }
assert(Act2:reached QG.entry_call start(Yh guestFn_frame_start)entry).
{ refine(reached_child _ _ Qcl.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
pose proof(path_mapped _ _ _ _ M Act2)as Men.
assert(MG:Yx entry=Yx x)by reflexivity.
destruct(Yaxc x entry ev rec MG Mx Men Pk)as(Pen & Oen).
assert(High:scratchStart<=w2n(rec+n2w 103)%w).
{ rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
assert(Move:forall en,reached(Yh guestFn_frame_start)entry prologue en ->Yl en=Yl entry ->
forall r z,evaluate(prologue,en)=(r,z) ->Yaf r ->clock last<=clock z ->
forall a,YdW entry ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->Yw2 en a).
{ intros en Here Frame r z Run Good Z a A.
change(cut<=clock last)in Time.
refine(Yc69 input ctxt s0 k cut x en r z ev rec D U P Se Auth
Sites(N.le_trans _ _ _ Time Le)At Act Cur
(Yn _ _ _ _ _ _ Act2 Here)Frame Run Good(N.le_trans _ _ _ Time Z)a _).
destruct A as[Own|[-> | ->]];[exact(Bound a(Oen a Own))| |];
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YlyE input ctxt s0 k entry last ev rec ret(rec+n2w 103)%w D M Act2 Empty Act Cur Fr Gap Rlow Pen
(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))Move Body Fresh High)
as(Log & Pl & Ol & K8 & K232 & K88).
split;[exact Log|].
pose proof(YP _ _ _ _ Body Men)as Ml.
destruct(Yaxc last(set_locals(locals x)last)ev rec eq_refl Ml My Pl)as(Py & Oy).
split;[exact Py|split;[intros a A;exact(Oen a(Ol a(Oy a A)))|split;[exact K8|split;[exact K232|exact K88]]]].
Qed.
Theorem Yd14 input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->Yh6 start lower ->
Yig start(lower+1) ->
reached QG.entry_call start driver head ->lower+1<=clock head ->
YHx head.
Proof.
intros D start U P Setters Rows Sites At Time ev rec Ev Cur.
pose proof(proj1(Yn2 start lower(lower+1)ltac:(lia)Rows))as Auth.
pose proof(Ye1l input ctxt s0 k lower D U P(proj2 Rows))as Auth136.
pose proof(YaRi input ctxt s0 k lower D U P(proj2 Rows))as Fields.
pose proof(Ya8G input ctxt s0 k lower D U P Setters
(Yatk input ctxt s0 k lower _(fun ev a H=>or_introl H)D Fields))as OpF.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ _ _ _ D)]).
destruct(Ybat _ _ C At)as(x & y & Cl & Cy & Xt & Call & End).
assert(Cx:=YN _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold YD in Ev;rewrite Eq in Ev,Cur.
rewrite(Yao _ _(proj1 active_writer_table)(Qcl.start_call,x)Cx eq_refl _ _ Call)in Ev.
rewrite(Yao _ _(proj2 active_writer_table)(Qcl.start_call,x)Cx eq_refl _ _ Call)in Cur.
destruct(Ye1k input ctxt s0 k x lower D U P Setters Auth136(proj2 Rows)OpF ltac:(lia)Xt)
as(ev' & rec' & l & Evx & Curx & Fr & Rlow & Gap & Px & Where & Pl & L88).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Evx in Ev;injection Ev as ->.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Curx in Cur;injection Cur as ->.
pose proof(YeD input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Scr:forall a,YdW x ev a ->scratchStart<=w2n a)
by(intros a A;destruct(Where a A)as[->|[->|(Lo & _)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(Out:forall a,YdW x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a)
by(intros a A;destruct(Where a A)as[E|[E|(_ & Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
destruct(YeSI input ctxt s0 k x(lower+1)D U P(YiU _ _ Setters)Auth ltac:(lia)Xt)
as(e & r & E & R & _ & _ & _ & Fresh).
rewrite Evx in E;injection E as <-;rewrite Curx in R;injection R as <-.
assert(Bound:forall a,YdW x ev a ->w2n rec<=w2n a)
by(intros a A;destruct(Where a A)as[->|[->|(Lo & _)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
pose proof(YP _ _ _ _ Call Mx)as My.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(Ylx8 input ctxt s0 k x y ev rec(lower+1)D M Xt Call Empty Evx Curx Fr Gap Rlow Px Scr Out Bound
U P(YiU _ _ Setters)Auth Sites ltac:(lia)Fresh)
as((q & data & Above & _ & _ & Handle & Ptr & Cap) & Py & Oy & K8 & K232 & K88).
destruct(Yaxc y head ev rec End My Mh Py)as(Ph & Oh).
pose proof(f_equal fst End:memory head=memory y)as Mhy.
assert(Slot:Yj head ev 88=panSem.Word l)by(unfold Yj in *;rewrite Mhy,K88;exact L88).
exists l;refine(conj Ph(conj _(conj Slot(conj(fun a A=>Scr a(Oy a(Oh a A)))_)))).
- intros base cap B8 B232;apply Pl;unfold Yj in *;[rewrite <-K8,<-Mhy;exact B8|rewrite <-K232,<-Mhy;exact B232].
- unfold Yj in *;rewrite Mhy in Slot |- *.
rewrite Handle in Slot;injection Slot as <-.
split;[exact Cap|intros d Read;rewrite Ptr in Read;injection Read as <-;exact Above].
Qed.
End QaMs.

Module QdGA.
Import QaGC.
Import QY.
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
Import QG QjD QoE Qai Qah Qce Qcl Qcy QJ Qaf QT QN Qaj QbK Qau QQ Qap Qeh QaQ QaE Qaa Qac Qbj Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qp2 Qji QcY Qa5 QbE QKR.
Import Qk7 QM3 QlO Qpf Qcf QcL Qaw Qu9 Qmc Qdd Qc6 QAf QhJ QKw QhG QhL QdX Qam QZ Qak QQ QbF Qbq QQ8 Qab QbB QaF QaJ.

Import QZg Qeo QjQ QbQ Qapq Qet Qah8 QMG Qdz QbZ Qao Qns QcbG QdC ProtectedGlobal Qa2 QaZ Qay QaH QdH.
Theorem YkM9 input ctxt s0 k lower x ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->Yczm start lower ->
reached QG.entry_call start Ycq x ->YD x ev ->lower<=clock x ->
Yab x ev.
Proof.
intros D start U P Setters Auth Xt Ex Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YccK start x(proj1 M)Xt)as(post & z & T & Ready & Store & Eq & w & Snap).
destruct(Yauc start post(proj1 M)Ready)as(open & s & op & fin & out & _ & _ & _ & _ & _ & _ & _ & _ & After & Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(Yjdw input ctxt s0 k lower s D U P Site ltac:(lia))
as(child & rec & Fr & Lo & Gap & (Ev & R & Empty & Stack) & Buf).
pose proof(YOm s post(YN _ _(proj1 M)_ _ Site)Run)as Keys.
destruct(Ybi _ _ _ _ Store)as(_ & G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
unfold YD in Ex,Ev;rewrite KeysX,Ev in Ex by auto;injection Ex as <-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(YbE _ _ _ _ _ _(Ydy z _ rec 24 Cz) (Snap:eval z(Var Local(strlit "snapshot"))=_)Store)as(_ & _ & Keep).
assert(Bpost:Yab post child).
{ destruct(YaQ YI preparation s)as(j & W).
destruct(YCh s post j(YN _ _(proj1 M)_ _ Site)Run W)
as[(Same & _)|(en & last & v & cost & C & Same & Body & Grade & End & _ & _ & Inside)].
- exact(Yej s post child Same Buf).
- apply(Yej last post child End).
apply(Yio en last child).
+ exact(YbD _ _(@Yms _ _)_ depth_keeps_frame_floor en last _(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Site Inside))Body).
+ intros i I;apply(Ye1f input ctxt s0 k lower YdkO(fun ev a H=>or_intror H)
D U P Setters Auth s en last child rec v Site Ev R Fr Gap Inside Same Body).
* pose proof(Ya4 _ _ _ _ _ _ _ _ Inside Run Body);lia.
* exists i;split;[destruct I as[->|[->| ->]];cbn;auto|reflexivity].
+ exact(Yej s en child Same Buf). }
apply(Yio z x child);[now rewrite G| |exact(Yej post z child Eq Bpost)].
intros i I;apply Keep;intro Bad;apply(f_equal w2n)in Bad;destruct Fr as(_ & Hi & _);change(w2n child+280<=2965299200)in Hi.
unfold Ymm in I;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QdGA.

Module QzK.
Import QaY9 Qa7i QbgP QaGC QdGA.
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

Import Qux QY QT Qah Qb1 Qdd Qcr Qeh Qeq Qel Qk7 Qce Qj7 QZ QmT Qko QaE QbQ Qaj Qph Qtu QjD Qqp QtT QbK QaV QQ QbZ QaQ Qo6 QdH QlO Qab Qai QaH Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QjQ QoE QJ Qac QiU Qcl Qn1 QcY Qaa QN QG Qay Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QAr.
Local Opaque evaluate Yi guestAst.
Theorem YIE input ctxt initial k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
setter_tables_from start(lower+1) ->Y3j start lower ->
Yig start lower ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
forall s,lower<=clock s+1 ->reached QG.entry_call start Yavm s ->YmQ s.
Proof.
intros D start Setters Auth Sites U P.
apply(YhhY input ctxt initial k lower D).
- intros x Time At;exact(YaQp input ctxt initial k x lower D U P Setters Auth Time At).
- intros x en fin r ev rec Cut Origin Site Frame Root Record Floor Gap Run End Time.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
assert(Re:Ypc en ev rec)by(change(Ypc(Yl en)ev rec);rewrite Frame;exact Root).
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YvO;destruct Record as(_ & Room & _);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia. }
destruct(Yj en ev 112)as[msg]eqn:Ptr;destruct(classic(YiL en msg))as[Quiet|Busy].
+ destruct(Yb7a en fin r(YN _ _ C0 _ _ Site)Run)as[Ev Cur].
destruct Re as(E & C & T);split;[exact(eq_trans Ev E)|split;[exact(eq_trans Cur C)|]].
unfold Yj;rewrite(YdAR input ctxt initial k en ev msg(rec+n2w 16)%w r fin
D Site E Record ltac:(lia)ltac:(left;lia)Ptr Quiet Run End);exact T.
+ destruct(YbMl input ctxt initial k x lower D U P Setters Auth Cut Origin)as(e & cursor & E & R & Fresh).
rewrite(proj1 Root)in E;injection E as <-;rewrite(proj1(proj2 Root))in R;injection R as <-.
assert(FreshEn:YgE en ev(rec+n2w 16)%w).
{ apply(YtZ x en ev _ Record Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
refine(YeTP input ctxt initial k lower x en r fin ev rec D U P FreshEn Cut Origin Site Frame Root Record Floor Gap Run End Time _(YZQ(rec+n2w 16)%w ltac:(lia))).
exact(Sites x en r fin ev rec msg Cut Origin Site Frame Root Record Floor Gap Run End Time Ptr Busy).
Qed.
Theorem YeRb input ctxt s0 k cut x en r fin ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start cut ->YB QG.entry_call start cut ->
setter_tables_from start(cut+1) ->Y3j start cut ->
Yig start cut ->
cut<=clock x ->reached QG.entry_call start Ycq x ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->
reached QG.entry_call start prologue en ->Yl en=Yl x ->
evaluate(prologue,en)=(r,fin) ->Yaf r ->cut<=clock fin ->
Yaoo ev a ->w2n ev<=w2n a ->
memory fin a=memory en a.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin Obs High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YaQp input ctxt s0 k x cut D U P Setters Auth Time At)
as(ev' & rec' & Root & Gap & Cells & Fr & Lo).
pose proof Root as(E1 & E2 & _).
rewrite Evx in E1;injection E1 as <-;rewrite Curx in E2;injection E2 as <-.
pose proof Fr as(FLo & FRoof & _);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Above:scratchStart<=w2n a)by lia.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YN _ _ C0 _ _ Site).
destruct(Yj en ev 112)as[msg]eqn:Ptr;destruct(classic(YiL en msg))as[Quiet|Busy].
- exact(Yga1 input ctxt s0 k en ev msg a r fin D Site Even Fr Above Obs Ptr Quiet Run Flow).
- destruct(YbMl input ctxt s0 k x cut D U P Setters Auth Time At)as(e & cursor & E & R & Fresh).
rewrite Evx in E;injection E as <-;rewrite Curx in R;injection R as <-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YvO;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:YgE en ev(rec+n2w 16)%w).
{ apply(YtZ x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ybau start x C0 At)as(saved & Current & Scratch).
rewrite Curx in Current;injection Current as <-.
assert(Scopes:forall w,scratchStart<=w2n w ->YdS(w2n w)(globals en) ->Yw2 en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
refine(YhaB input ctxt s0 k en fin r ev(rec+n2w 16)%w a cut D Site Even Fr FreshEn ltac:(lia)ltac:(lia)High Run Flow TimeFin _ _).
+ intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:YdS(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp & sp & Fp & Sp & Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
+ intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yam _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YN _ _ Ce _ _ AtY).
assert(Target:b=YgL)by(rewrite(Qcr.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(YeAE input ctxt s0 k site y args ls rt ev a o z D
(Qaa.Yn _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(YZQ a Above)Eval Good).
Qed.
Theorem YbLX input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YcN8 start lower ->setter_tables_from start(lower+1+1) ->Y3j start(lower+1) ->
Yig start(lower+1) ->
forall head,reached QG.entry_call start driver head ->lower+1<=clock head ->Y15 head.
Proof.
intros D start U P Depth Setters Auth Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
apply(YkUA input ctxt s0 k lower D U P).
- intros s t ev Site E Time Run a A;destruct(YaQ YI preparation s)as(j & W).
destruct(YCh s t j(YN _ _(proj1 M)_ _ Site)Run W)
as[(Eq & _)|(en & fin & v & cost & C & Same & Body & Grade & End & _ & _ & Inside)].
+ now rewrite(f_equal fst Eq:memory t=memory s).
+ destruct(YgFG input ctxt s0 k lower s D U P Site ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(child & rec & Ev & Fr & Cur & Lo & Gap).
unfold YD in E,Ev;rewrite Ev in E;injection E as <-.
assert(Cut:lower<=clock fin)by(pose proof(Ya4 _ _ _ _ _ _ _ _ Inside Run Body);lia).
rewrite(f_equal fst End:memory t=memory fin),(Depth s en fin child rec v Site Ev Cur Fr Gap Inside Same Body Cut a A).
now rewrite(f_equal fst Same:memory en=memory s).
- intros x y ev At E Time Call a A;pose proof(evaluate_clock _ _ _ _ Call)as Tick.
destruct(YUF input ctxt s0 k lower x ev D U P At ltac:(lia)E)as(rec & Fr & Cur & Lo & Gap).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YeD input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
assert(Cells:YdJ ev)by(apply YkS;rewrite <-(proj2 Mx);apply(Yca x ev _ Mx Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(Yaoa ev rec a Fr Gap A))as Outside.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(Yaw0 _ _ _ _ _ Call)).
pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct(classic(YjC x ev))as[Q|B].
+ exact(proj2(Yag8 en last ev rec ret Mx Empty E Cur Fr Gap Q Body)a Outside).
+ assert(Entry:reached Ycq x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
assert(Keep:forall pen z rr,reached(Yh guestFn_frame_start)en prologue pen ->
Yl pen=Yl en ->evaluate(prologue,pen)=(rr,z) ->Yaf rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good.
pose proof(Ya4 _ _ _ _ _ _ _ _ Sub Body Do)as T.
destruct A as(i & Ii & ->).
assert(Hi:w2n ev<=w2n(ev+n2w i)%w)by(assert(Ib:i<=232)by(cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia).
refine(YeRb input ctxt s0 k(lower+1)x pen rr z ev rec _ D U P Setters Auth Sites ltac:(lia)At E Cur
(Qaa.Yn _ _ _ _ _ _ At(Qaa.Yn _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(lower+1<=clock last)in Time;lia)_ Hi).
left;right;exists i;split;[cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];tauto|reflexivity]. }
exact(proj2(YYN en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
Theorem YdLT input ctxt s0 k lower head ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
setter_tables_from start(lower+1) ->Yczm start lower ->Y3j start(lower+1) ->
Yig start(lower+1) ->
reached QG.entry_call start driver head ->lower+1<=clock head ->YD head ev ->
Yab head ev.
Proof.
intros D start U P Setters Auth Rows Sites At Time Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ybat _ _(proj1 M)At)as(x & y & Cl & Cy & Xt & Call & End).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
assert(E:YD x ev).
{ unfold YD in *;rewrite(f_equal snd End:globals head=globals y)in Active.
rewrite(Yao _ _(proj1 active_writer_table)(Qcl.start_call,x)(proj1 Mx)eq_refl _ _ Call)in Active;exact Active. }
pose proof(YkM9 input ctxt s0 k lower x ev D U P Setters Auth Xt E ltac:(lia))as Buf.
destruct(YUF input ctxt s0 k lower x ev D U P Xt ltac:(lia)E)as(rec & Fr & Cur & Lo & Gap).
pose proof(YeD input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
apply(Yej y head ev End).
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & last & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(Yaw0 _ _ _ _ _ Call)).
pose proof(Yai x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in *;change(Yab last ev).
destruct(classic(YjC x ev))as[Q|B].
- exact(YgJ1 en last ev rec ret Mx Empty E Cur Fr Gap Q Body Buf).
- assert(Entry:reached Ycq x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
apply(Yio en last ev);[exact(Yaze(Yh guestFn_frame_start)en last _(proj1 Mx)ltac:(vm_compute;reflexivity)Body)| |exact Buf].
intros i I;set(a:=(ev+n2w i)%w).
assert(Outside:Yen ev rec a).
{ unfold a;destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;unfold Ymm in I.
split;[intros off K Eq;apply(f_equal w2n)in Eq;cbn in K;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Keep:forall pen z rr,reached(Yh guestFn_frame_start)en prologue pen ->
Yl pen=Yl en ->evaluate(prologue,pen)=(rr,z) ->Yaf rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good;pose proof(Ya4 _ _ _ _ _ _ _ _ Sub Body Do)as T.
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
assert(Hi:w2n ev<=w2n a)by(unfold a;unfold Ymm in I;rewrite Yq by(pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);lia).
refine(YeRb input ctxt s0 k(lower+1)x pen rr z ev rec a D U P(YiU _ _ Setters)Rows Sites ltac:(change(clock head+1<=clock last)in Cy;lia)Xt E Cur
(Qaa.Yn _ _ _ _ _ _ Xt(Qaa.Yn _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(clock head+1<=clock last)in Cy;lia)_ Hi).
right;exists i;split;[exact I|reflexivity]. }
exact(proj2(YYN en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
End QzK.

Module Qw4.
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
Import QPb Q4W QbwC Qas QzN Qp7 QaD Qv3 QgK Qo7 Qiv QaR Qaq Qar Qad Qbo.
Import Qb9.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YCr(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yk5 s t ->
YiP s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YiP t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op(RT & item & address & inner & (Place & Prefix) & Gaps & Loc & High & Rows & Sep).
pose proof Prefix as((hp & H & A & Cap & _) & _).
pose proof Op as(G & D & Byte & K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold Yo;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|
now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(YsX s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- refine(YcKk s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp
Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _).
+ unfold Yo;now rewrite G.
+ intros;now rewrite G.
+ intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(Yx7 s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner B L Op Rows).
Qed.

 
Theorem Yln7(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
88<=w2n log ->w2n log+YH<=w2n tx ->
YiP s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall item address inner,
Yn8 s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YsB bs tx msg item ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner ->
(forall c k,YV item c k ->YS log YH c k) ->
(forall r,List.In r inner ->Yat(YV item)r) ->
Yb1 s t bs tx msg fence first /\
Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner /\
exists post,Yn8 t ws post kb bs pl rows n bo arr tx log builder msg fence first /\
YsB bs tx msg post /\forall hp,Yo s hp ->Yo6 hp item post) ->
YiP t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder Low After(RT & item & address & inner & Cache & Gaps & Loc & High & Rows & Sep)Read.
assert(Clear:forall r,List.In r inner ->Yat(YV item)r).
{ intros q I b len c k Seg;exact(Sep q I b len c k(or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(Keep & Next & it & Pc & New & Grow).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof Lay as(H & _ & _ & _ & Tx & Fence & Msg & Bound & _).
specialize(Grow hp H).
split;[exact(Keep X RT)|].
exists it,address,inner;refine(conj Pc(conj New(conj _(conj _(conj Next _))))).
- exact(Grow log YH Low ltac:(vm_compute;discriminate)ltac:(lia)Loc).
- intros b len Part.
destruct RT as(h & _ & _ & _ & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in H,Hh;rewrite H in Hh;injection Hh as <-.
destruct(Bounds b len Part)as(Min & Size & End).
exact(Grow b len Min ltac:(lia)End(High b len Part)).
- intros q I b len c k Part Seg.
destruct Part as[P|[P|P]].
+ exact(Sep q I b len c k(or_introl P)Seg).
+ exact(Sep q I b len c k(or_intror(or_introl P))Seg).
+ pose proof(proj1(YBL s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
destruct(YHH s hp q c k Rq Seg)as(Lc & Width & End).
pose proof(proj1 Rq)as Base;change(2701131776<=w2n(Yv q))in Base.
assert(Apart:forall d size,YV item d size ->YS c k d size).
{ intros d size Hit;destruct(Clear q I d size c k Hit Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia)ltac:(lia)End Apart b len P);[right|left];assumption.
Qed.
End Qw4.

Module QaH9.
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
Import QcH Qh0 Qf3 Qas QzN Qp7 QdL QbW QgK QZ6 Qi0 QME QeX QjA QaR Qad.
Import Qkh QfR QmP.
Import QoU Qar.
Open Scope N_scope.

 
Lemma YkX1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h os fs ws owns:
Yf5 s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
Yf5 t bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
YZ s bs tx msg fence first owns ->
YZ t bs tx msg fence first owns.
Proof.
intros(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _)
(Pt & Al & Max & Bl & Tx & Fence & Msg & Top & Bs & Ts & Ot & Rt & Wt & Gt & Unique & _)
(h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds').
unfold Yo in H';rewrite H in H';injection H' as <-.
assert(Os:os=os').
{ apply(YuV s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(YuV s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(YuV s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique Bounds'))))))))))))))).
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.

Theorem YhcE {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,YaA s ws item ->Yb7 s ws bs ->YsB bs tx msg item ->
YaA t ws item /\Yb7 t ws bs) ->
YeG s t bs tx msg fence first ->
(forall address lo inner,
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
(Ycn s bs tx msg fence first frames ->
forall p v,List.In(p,v)frames ->forall q,List.In q inner ->Yat(YcJ s p)q) ->
Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(Ycn t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->
(Ycn s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\YcJ s u b len) \/
(forall base,Yo s base ->w2n base<=w2n b)) ->
Yfm bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
Proof.
intros builder((ws & item & Gaps & Place & Cache & Tables) & Loc & High & address & lo & prior & Low & R & Fl & Apart)
CC Move Rows Step.
destruct(CC ws item Cache Place Gaps)as(Live & Placed).
destruct(Y7N s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
assert(Same:forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
{ intros owns Own;destruct(Move owns Own)as(more & Rt & Sub).
exact(Yd8 t bs tx msg fence first owns more Rt Sub). }
split;[|exact Same].
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(Same _ Tables))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old & u & v & Hit & Prev0)|New].
- exact(High Old ws item Cache u v Hit b len Prev0).
- intros d size Seg _;right.
destruct Cache as(h & H & _ & _ & Min & Ready).
exact(N.le_trans _ _ _(proj2(proj2(Ykw s h ws item Min Ready d size(or_intror Seg))))(New h H)). }
assert(Clear:Ycn s bs tx msg fence first frames ->
forall p v,List.In(p,v)frames ->forall q,List.In q inner ->Yat(YcJ s p)q).
{ intros Res p v I q Hit b len c k Part Seg.
pose proof(proj1(YBL s bs pl rows n bo arr tx log builder msg fence first inner q Ext Hit hp old fresh warm Lay))as Rq.
refine(Apart hp q(proj1 Lay)Rq(Reg q Hit)b len c k(or_introl _)Seg).
split;[exact Res|exists p,v;auto]. }
destruct(Rows address lo inner Prev Clear)as(nextP & (rn & Data) & Floor).
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_ & _ & _ & _ & (top & os & fs & hot & Post) & _ & Et & Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q & I & Eq).
destruct(YBL t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q & _).
assert(q=r)by exact(Ya6 t top h q r Q Ready Eq);subst q.
pose proof(proj1(YBL s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(Res & p0 & v & Hit & Rel)|(Above & w & it & Curr & S)].
- destruct(Step Res p0 v Hit b len Rel)as[Prev0|New].
+ exact(Apart hp r(proj1 Lay)Rq(Reg r I)b len c k(or_introl Prev0)Seg).
+ right;exact(N.le_trans _ _ _(YOw s hp r c k Rq Seg)(New hp(proj1 Lay))).
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
refine(Apart hp r(proj1 Lay)Rq(Reg r I)b len c k(or_intror _)Seg).
split;[exact Above|exists ws,item;auto].
Qed.

Theorem YhcF {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,YaA s ws item ->Yb7 s ws bs ->YsB bs tx msg item ->
YaA t ws item /\Yb7 t ws bs) ->
YeG s t bs tx msg fence first ->
(forall address lo inner,
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(Ycn t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->
Ycn s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\YcJ s u b len) ->
Yfm bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
Proof.
intros builder Head CC Move Rows Step.
refine(YhcE s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move(fun a l i R _=>Rows a l i R)_).
intros Res p r I b len Rel;left;exact(Step Res p r I b len Rel).
Qed.

Theorem YhcG {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,YaA s ws item ->Yb7 s ws bs ->YsB bs tx msg item ->
YaA t ws item /\Yb7 t ws bs) ->
(forall hp os fs hot,Yf5 s bs pl rows n bo arr tx log builder msg fence first hp os fs hot ->
Yf5 t bs pl rows n bo arr tx log builder msg fence first hp os fs hot) ->
(forall address lo inner,
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(Ycn t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->
Ycn s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\YcJ s u b len) ->
(exists ws item,YaA s ws item /\YaA t ws item) /\
Yfm bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
Proof.
intros builder Head CC Layout Rows Step.
split.
{ pose proof Head as((ws & item & Gap & Place & Cache & _) & _).
exists ws,item;exact(conj Cache(proj1(CC ws item Cache Place Gap))). }
refine(YhcF s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC _ Rows Step).
destruct Head as(_ & _ & _ & address & lo & prior & Low & R & Fl & Apart).
destruct(Y7N s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner & Prev & Reg).
pose proof Prev as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
intros owns Own;exists owns;split;[|auto].
exact(YkX1 s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm owns
Lay(Layout hp old fresh warm Lay)Own).
Qed.
End QaH9.

Module Q2T.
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
Import Qkh QcH Qh0 Qf3 Qas Qp7 QoU Qac QgK Qo7 Qi0 QaH9 QeX Qad.
Open Scope N_scope.

Definition YqD {F}(s t:state 64 F):Prop:=
forall hp ws item next,Yo s hp ->YaA s ws item ->YaA t ws next ->
Yo6 hp item next.

Lemma Ychj {F}(s t:state 64 F)ws item next:
YaA s ws item ->YaA t ws next ->
(forall hp,Yo s hp ->Yo6 hp item next) ->
YqD s t.
Proof.
intros A B Keep hp w i j H C D.
destruct(live_cache_unique s ws item w i A C)as(E & G);subst w i.
destruct(live_cache_unique t ws next ws j B D)as(_ & Eq);subst j.
exact(Keep hp H).
Qed.

Lemma Ya2I {F}(x a u y:state 64 F):
Yl a=Yl x ->Yl y=Yl u ->
YqD a u ->YqD x y.
Proof.
intros Entry End Move.
change(YqD(Yl x)(Yl y));rewrite <-Entry,End;exact Move.
Qed.

Theorem Yfbi {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:
let builder:=BuilderKeyBuffer buf in
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
(forall ws item,YaA s ws item ->Yb7 s ws bs ->YsB bs tx msg item ->
YaA t ws item /\Yb7 t ws bs) ->
YeG s t bs tx msg fence first ->
(forall address lo inner,
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->
Ybs t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) ->
(Ycn t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->
Ycn s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\YcJ s u b len) ->
Yfm bs pl rows n bo arr tx log buf msg fence first t next /\
YqD s t.
Proof.
intros builder Head CC Move Rows Step.
split;[exact(proj1(YhcF s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move Rows Step))|].
destruct Head as((ws & item & Gap & Place & Cache & _) & _).
refine(Ychj s t ws item item Cache(proj1(CC ws item Cache Place Gap))_).
intros hp H b len _ _ _ Clear;exact Clear.
Qed.
End Q2T.

Module Ql0.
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
Import QcH Q4W Qas Qp7 QaD Q2T QgK Qiv QaR Qaq Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
 
Definition Ygv:Type:=(table_instance * (N * word 64))%type.
Definition Yss(tx:word 64)(tag:Ygv):N:=N.max(w2n tx) (fst(snd tag)).

Definition Yds {F}(stamp:Ygv)(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb(X:word 64->N->Prop):=
let builder:=BuilderKeyBuffer buf in
YZ s bs tx msg fence first X /\
exists item address inner,
Yn8 s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
YsB bs tx msg item /\
(forall c k,YV item c k ->YS log YH c k) /\
(forall b len,X b len ->forall c k,YV item c k ->YS b len c k) /\
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx stamp)inner /\
(forall q,List.In q inner ->Yat(fun b len=>X b len \/YnD ws item b len)q) /\ item=fst stamp /\ address=snd(snd stamp).

Section Fixed.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pack:=(fun x:state 64 F=>YiP x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Pin:=(fun stamp(x:state 64 F)=>Yds stamp x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma YWl x:Pack x ->exists stamp,Pin stamp x.
Proof.
intros(R & item & address & L & P & G & J & H & Rows & Sep).
exists(item,(0,address));split;[exact R|].
exists item,address,L;unfold Yss;cbn[fst snd];rewrite N.max_0_r;exact(conj P(conj G(conj J(conj H(conj Rows(conj Sep(conj eq_refl eq_refl))))))).
Qed.

Lemma Y4H stamp x:Pin stamp x ->Pack x /\YaA x ws(fst stamp).
Proof.
intros(R & item & address & L & P & G & J & H & Rows & Sep & Eq & _).
subst item;split;[|exact(proj1(proj2 P))].
split;[exact R|].
exists(fst stamp),address,L;refine(conj P(conj G(conj J(conj H(conj _ Sep))))).
destruct Rows as(reg & Data & Low).
exists reg;split;[exact Data|].
intros ptr Registered;exact(N.le_trans _ _ _(N.le_max_l _ _) (Low ptr Registered)).
Qed.

Lemma YbL4 x y:Pack x ->(forall stamp,Pin stamp x -> Pin stamp y) ->
Pack y /\YqD x y.
Proof.
intros Pre Keep;destruct(YWl x Pre)as(stamp & Initial).
destruct(Y4H stamp y(Keep stamp Initial))as(Post & End).
split;[exact Post|].
refine(Ychj x y ws(fst stamp) (fst stamp) (proj2(Y4H stamp x Initial))End _).
intros base Top b len Min Size Bound Clear;exact Clear.
Qed.
End Fixed.
End Ql0.

Module QoC.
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
Import QcH Qf3 Q2T Qw4.
Import Ql0 Qac.
Import QPb Q4W QbwC Qas QzN Qp7 QaD Qv3 QgK Qo7 Qiv QaR Qaq Qar Qad Qbo.
Import Qb9.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Pin.
Context(stamp:Ygv).
Local Abbreviation Pack:=(Yds stamp).

Lemma YzH(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yk5 s t ->
Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op(RT & item & address & inner & (Place & Prefix) & Gaps & Loc & High & Rows & Sep & Stable).
pose proof Prefix as((hp & H & A & Cap & _) & _).
pose proof Op as(G & D & Byte & K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold Yo;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|
now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(YsX s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _(conj Sep Stable)))))).
- refine(YcKk s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp
Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _).
+ unfold Yo;now rewrite G.
+ intros;now rewrite G.
+ intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(Yx7 s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx stamp)inner B L Op Rows).
Qed.

Lemma pinned_frame(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yl t=Yl s ->
Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(YzH s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(YaaV s s t Eq);repeat split;intros;reflexivity.
Qed.
End Pin.
End QoC.

Module Qof.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qig Q3j QPb QvN QaEJ QPW QaGY Qas QT Qah QU QabB QeO QaK Qgx QaD QaV Qaof QQ Qbp QaH QcO Qcf QJ Qac Qag Qiv Qw4 Qni QiU QmP QN Qay QBl Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma Y9l(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yl t=Yl s ->
YiP s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YiP t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(YCr s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(YaaV s s t Eq);repeat split;intros;reflexivity.
Qed.

Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).
Lemma Yjpn(s u:S)op bs pl rows n bo arr tx log buf msg fence first ws kb X:
let Q:=fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->
eval s Yan=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) ->
(forall h t r,reached Yz s(Yh(Yaz op))h ->
Yl h=Yl s ->evaluate(Yh(Yaz op),h)=(r,t) ->
Yaf r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t)) ->
Q u.
Proof.
intros Q M Before After K Fetch Call Step.
destruct(YaQ YI Yz s)as(j & W).
pose proof(Yis _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgY s u _ j(proj1 M)Fetch Call W)as(z & jj & J & [(rv & Run & -> & _)|(exn & hh & Run & Handler & HH & _)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yajb _ s _ z op rv C Cen Hop DL Run)|exact(YaiW _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h & t & v & At & En & Hr & Fin).
exact(pinned_frame cacheTag t(set_locals(locals s)z)bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yaz op))h /\
Yl h=Yl s /\evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(Yaja _ s _ z op exn C Cen Hop DL Run)|exact(YaiV _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h & t & At & En & Hr & Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout & Stack).
destruct(Stack exn eq_refl)as(ev & rec & Fr & Lo & Gap & St).
pose proof(YP _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught u exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)
as(RT & item & address & items & (Placed & Cache) & Gaps & Loc & High & Rows & Sep).
destruct(YhF t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev & Cur & Empty & _).
destruct(YsT entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
apply(pinned_frame cacheTag last u bs pl rows n bo arr tx log buf msg fence first ws kb X Before After End).
split;[exact(Yiz entry last bs tx msg fence first X RT D B Keys ltac:(intros;apply Words;lia))|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+ apply(YgX entry last ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Words;change(w2n Yy)with scratchStart in Max;lia.
+ refine(Yxj ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first entry last _ _ D B _ Cache).
* intros key J0;apply Keys;apply in_or_app;now left.
* exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
* intros q Bound;apply Words;lia.
+ apply(YaZC bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(Yss tx cacheTag)items Before After entry last(Yh guestFn_frame_exception)_ Rows Exec).
* intros key In;apply Keys;apply in_or_app;now left.
* intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _((Yh guestFn_frame_exception),entry)(proj1 Mz)_ _ _ Exec);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
* intros q Bound;apply Words;lia.
Qed.

Lemma Yb8t(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->refund_path s t ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Path(RT & item & address & L & (Placed & Prefix) & Gaps & Loc & High & Rows & Sep).
split.
{ clear -Path RT;revert RT.
induction Path as[x y(G & D & B & K)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J];intro R.
- apply(Yiz x y _ _ _ _ _ _ R D B);[intros;now rewrite G|exact K].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
destruct(Ysx stmt x y ev rec fuel r Check M Fr St Run Flow)as(_ & Keys & Low).
refine(Yiz x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(Yiz x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- exact(J(IH R)). }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(YgX s t ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix Placed).
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply(YaJZ s t Path);lia.
- exact(YFY s t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Path Prefix).
- exact(YFZ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows).
Qed.
End TrackCache.
End Qof.

Module QaHa.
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
Import QU QaK Qdu Qdi Qa1 Qca Qak QiT QaH QaC QaY QJ Qac QN QBO Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YaOu {F} root(start s t:state 64 F):
code s=Yi ->reached root start YU s ->evaluate(YU,s)=(None,t) ->
(exists mid fin,reached root start Ybv mid /\evaluate(Ygf,Ya2 s)=(None,mid) /\
Ya mid(strlit "done")(n2w 1) /\Yl mid=Yl s /\evaluate(Ybv,mid)=(None,fin) /\t=YcP s fin(strlit "done")) \/
(exists pc u,let call:=Ybj(Ya2 s)pc in reached root start Yz call /\
evaluate(Yz,call)=(None,u) /\t=Yjq s u pc /\
eval s(Ya7(strlit "ev")0)=Some pc /\forall j,~YbM s t j).
Proof.
intros C At E;destruct(YaR0 _ _ _ _ _ _ _ _ At E)as(x & fin & [= <-] & Sq & B & ->).
destruct(Ya3 _ _ _ _ B)as(mid & Left & Right).
assert(Visit:reached root start Ygf(Ya2 s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YdV1 _ _ _ _ Visit Left)as[(D & Data)|(pc & u & Pc & Path & Call & ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(YaQ YI Yz(Ybj(Ya2 s)pc))as(n & N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YavL(Ybj(Ya2 s)pc)u n C Call N);
unfold Ybj,Ya2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in * end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcP,Ya;cbn[set_locals set_var locals res_var];repeat match goal with |-context[match ?x with Some _=>_ |None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(YaQ YI Ybv last)as(j & J);destruct(YbY6 _ _ _ Dl Right J)as(-> & _).
exists pc,u;split;[exact Path|split;[exact Call|split;[reflexivity|split;[exact Pc|]]]].
intros j0(m & final & k & Sel & Done & _).
lazymatch type of Left with evaluate(_,_)=(None,?mid0)=>change(evaluate(Ygf,Ya2 s)=(None,mid0))in Left end;rewrite Left in Sel;injection Sel as <-.
change(Ya last(strlit "done")(n2w 1))in Done.
unfold Ya in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.
End QaHa.

Module Qai1.
Import Qdi QaH Qay.
Import Qcto QcO QaKA Qbo Qad Qcf Qas Qj8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qr2 Qh8 Qep QU QuV QaK Qa1 Qbj Qca Qc6 QaD Qox QbE Qa5 QQ QaQ Qcy Qab QaC Qaf QJ Qac QiS Qa1R QN.
Import QaHa Qdi QiT Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Section PrefixFloor.
Context {F:Type}(head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf address msg fence first:word 64)(low:N)(Live:state 64 F->Prop).
Let P:state 64 F->Prop:=YgG bs pl rows n bo arr tx log buf address msg fence first low.

 
Lemma Yi5e(a out:state 64 F) (op:word 8):
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped a ->Yce a ->Yer a op ->
eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,out) ->P a ->P out.
Proof.
intros Before After M(ev & rec & Fe & Small & Gap & Stack)Price Fetch Call LiveA.
pose proof LiveA as(_ & (_ & _ & _ & _ & _ & _ & (hp & _ & _ & _ & Hp & Al & Hi & _) & _) & _).
destruct(YEK a out ev rec hp op Price Fetch M Fe Small Gap Stack Hp Hi Call)as(_ & K & W).
pose proof(YeS1 a out ev rec op M Fe Stack Price Fetch Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
refine(YaVw a out hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first low LiveA _
(J Qj8.journal_key ltac:(cbn;tauto)) (J(strlit "journal")ltac:(cbn;tauto))
(J(strlit "journal_cap")ltac:(cbn;tauto))Before After).
constructor;[exact Hp|unfold Yo;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
Qed.

Definition Yf7t {G}(x y u:state 64 G)pc :=
y=Yjq(dec_clock x)u pc /\
eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc /\
forall j,~YbM(dec_clock x)y j.

Definition YcTn :=
forall x y,live_history Live head x ->QbE.driver_prefix head x ->
Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->
Yal Yap y=true ->lower<clock y ->Live x ->Live y ->P x ->
(forall j,YbM(dec_clock x)y j ->P y) /\
(forall pc u,let a:=Ybj(Ya2(dec_clock x))pc in
reached driver head Yz a ->evaluate(Yz,a)=(None,u) ->
Yl y=Yl u ->lower<clock u ->Yf7t x y u pc ->P a -> ~Yato a ->
forall op:word 8,eval a Yan=Some(ValWord(w2w op)) ->
Yce a -> ~Yer a op ->P u).

Theorem YcTo:
mapped head ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n tx+72<=w2n address ->P head ->(forall a,Live a ->Yce a) ->YcTn ->
forall z,live_history Live head z ->Yal Yap z=true ->lower<clock z ->P z.
Proof.
intros M Low Before After Addr Seed Placed Steps z History On Time.
assert(Frame:forall x y:state 64 F,Yl y=Yl x ->P x ->P y)
by(intros x y E;exact(YXC x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(Frame head(YcY head)eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
specialize(IH Enabled ltac:(lia)).
destruct(Steps x y Previous Past Enabled Run On Time Lx(Ly On)IH)as(Child & Dispatch).
destruct(Qcy.YeF x Enabled)as(w & Guard & NZ & Cl).
pose proof(reached_child _ _ _ _ _ _(Ycf head x Past)(while_body_run _ _ _ w Guard NZ Cl))as At.
destruct(YaOu driver head _ _(YN _ _(proj1 M)_ _ At)At Run)
as[(mid & fin & Site & Sel & Done & E & End & ->)|(pc & out & Site & Body & -> & Pc & NC)].
+ destruct(YaQ YI Ybv mid)as(j & W).
apply(Child(12+j)).
exists mid,fin,j;exact(conj Sel(conj Done(conj E(conj End(conj W(conj eq_refl(or_introl eq_refl))))))).
+ set(a:=Ybj(Ya2(dec_clock x))pc)in *.
pose proof(Frame x a eq_refl IH)as Pa.
eapply(Frame out);[reflexivity|].
apply(Yech bs pl rows n bo arr tx log buf address msg fence first low Before After a out
(path_mapped _ _ _ _ M Site)Body Pa).
intro Miss.
destruct(YQv a out Body)as(op & Fetch).
assert(Stack:Yce a).
{ destruct(Placed x Lx)as(ev & rec & Fr & Small & Gap & S).
exists ev,rec;exact(conj Fr(conj Small(conj Gap(YhF x a ev rec eq_refl S)))). }
destruct(classic(Yer a op))as[Price|Rest].
* exact(Yi5e a out op Before After(path_mapped _ _ _ _ M Site)Stack Price Fetch Body Pa).
* exact(Dispatch pc out Site Body eq_refl Time(conj eq_refl(conj Pc NC))Pa Miss op Fetch Stack Rest).
Qed.
End PrefixFloor.
End Qai1.

Module QA1.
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
Import QaA Qf8 QJn Qig Qakg Qos Qa6Y QDP QeH Qas QY Qah Qqa QaK Qap QaU Qnz Qawa QuH QGB QaD Qbk Qnq QdL QQ Qab QlC Qcf QJ QbTR Qi0 QaH9 QeX QjA QaR QN Qaq QG Qaz Qby QeY Qad Qahp.
Import QoU.
Import QcH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example counter92:YQk(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yzs input ctxt s0 k s bs tx log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n tx ->
w2n(YE bs)+64<=w2n log.
Proof.
intros D start M Site Bs Ts J BT.
destruct dispatch_after_init_checked as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YCZ input ctxt s0 k st _ s bs tx D Visit From Bs Ts BT)as(j & Fit & _ & Name).
destruct(proj1 journal_globals_fixed)as(Stable & All).
rewrite(proj2(Yam _ _ All _ _ _ _(proj1(path_mapped _ _ _ _ M Visit))Stable From))in J.
rewrite J in Name;injection Name as <-;exact Fit.
Qed.

Theorem YlyW input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start Yz s ->
eval s Yan=Some(ValWord(n2w 92)) ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
evaluate(Yz,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yfm bs pl rows n bo arr tx log buf msg fence first s frames ->
(Ycn t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcJ t p b len ->
Ycn s bs tx msg fence first frames /\exists u v,List.In(u,v)frames /\YcJ s u b len) ->
(exists ws item,YaA s ws item /\YaA t ws item) /\
Yfm bs pl rows n bo arr tx log buf msg fence first t next /\
(forall owns,YZ s bs tx msg fence first owns ->YZ t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_ & _ & _ & ad & low & prior & _ & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H & A & Max & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key & _).

pose proof Head as(_ & _ & _ & z & l0 & pri & _ & (r0 & ll & _ & _ & (h0 & o & rr & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Name & _) & _) & _) & _).
pose proof(Yzs input ctxt s0 k s bs tx log D M0 Site Bs Ts Name BT)as KeyGap.
change(w2n hp<=scratchStart)in Max.
destruct(YJf input ctxt s0 k s D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k s q u D Site R)as(b' & B' & K').
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)Yz s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
destruct(Y4B input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia)ltac:(lia)Call)as(_ & G & Mem).
pose proof(YQp s t _ M Fetch counter92 Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
assert(W:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->Y9b bs log a ->memory t a=memory s a).
{ intros a Low End Safe;specialize(Safe Key KeyGap);apply Mem;[unfold YRg;lia|lia]. }
assert(Pt:Yo t hp)by(unfold Yo;rewrite G by(cbn;tauto);exact H).
refine(YhcG s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ _ _ Step).
- intros ws item Cache Place Gaps.
pose proof(YkR s ws bs item Cache Place)as(_ & Span).
destruct Cache as(h & H0 & A0 & Cap & L0 & R).
pose proof(Yc7 s hp h H H0)as Eq;subst h.
pose proof(proj2(YbFT input ctxt s0 k s ws kb D Site(proj1 R)Kb))as Bottom.
split.
+ exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(Yh4 s t hp hp ws item R(N.le_refl _)_ Dom Byte _).
* exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,s) (proj1 M)eq_refl _ _ Call).
* intros c len q Seg Fit;apply Mem.
-- unfold YA,YRg in *;destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof R as(_ & _ & _ & Room & Ready).
pose proof(Ytb _ _ _ Ready _ _ Seg).
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(Ykw s hp ws item L0 R c len Seg)as(_ & _ & End).
unfold YA in Fit;lia.
+ destruct Place as(l & u & Min & P).
pose proof P as(tab & b & i & v & c & S & Bound & _).
pose proof R as(_ & (_ & Slot) & _ & Room & _).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yrp s t ws bs l u tab P S);[now rewrite E|].
intros;apply Mem;[unfold YRg;lia|lia].
- intros h os fs hot Layout;pose proof(Yc7 s hp h H(proj1 Layout))as Eq;subst h.
refine(Yqk s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp os fs hot Layout Pt A(conj(N.le_refl _)Max)_ _ Dom Byte _).
+ apply G;cbn;tauto.
+ apply G;cbn;tauto.
+ intros q Cell;apply W.
* exact(YHe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
* exact(Ysq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
* intros K1 K2.
destruct Cell as[I|[I|[I|(r & c & len & I & Seg & Fq)]]];unfold YA in *;try lia.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct(proj1 Group r I)as(_ & Away).
assert(Region:YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YE bs)64)
by(left;apply Qf8.active_key_region).
specialize(Away _ _ c len Region Seg);unfold YS in Away;lia.
- intros addr lo inner Rows.
refine(YbCI s t bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first lo inner Before After G J Dom Byte _ Rows).
intros top x Ptr;pose proof(Yc7 s hp top H Ptr)as Eq;subst top;exact(W x).
Qed.
End QA1.

Module QTD.
Import Qdi QaH Qay.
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
Import QQB QaYQ Qbt6 Qa6Z Qakg Qa6Y Qr2 QjJ Qas Qh8 Qep Qah QU Qqa QaK Qa1 Qbj Qca Qawa QuH QGB QaD QbE QdL Qa5 QQ QaQ Qab QcO QJ Qac Qai1 QiS QA1 Qa1R Qaa QN Qih QG Qaz Qby QeY Qad Qahp.
Import QaqX QdM QaR Qbf QaG QZ QY Qar Qaq QaA Qf8 Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yaf9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
YZ s bs tx msg fence first owns ->
(forall b k,YR bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall top a,Yo s top ->w2n bs<=w2n a ->w2n a+8<=w2n top ->YNi bs a ->
Y9b bs log a ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros(hp & os & fs & ws & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & _ & _ & Gr & _)
Sub Dom Byte W.
change(w2n hp<=scratchStart)in Max.
refine(Ydaa s t bs tx hp os Dom Byte Bl _ _).
- intros i J;unfold Yj;apply(W hp _ H);unfold YNi,Y9b;
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros q I.
destruct(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))as(Q & Clear).
split;[exact Q|];intros b k a Seg Cell.
destruct Q as(Lo & _ & Wide & Live).
destruct(Ycu s hp _ _ _ _ Live Lo Wide b k Seg)as(B & Size & End).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;unfold Ybp;right;right;right;right;right;auto. }
assert(Key:owns(YE bs)64).
{ apply Sub;left;exact(active_key_region bs pl rows n bo arr tx log builder). }
pose proof(Clear _ _ b k Pre Seg)as Low.
pose proof(Clear _ _ b k Key Seg)as Away.
unfold YA in Cell;unfold YS in Low,Away.
change(w2n(n2w 88:word 64))with 88 in Low.
apply(W hp _ H);unfold YNi,Y9b;lia.
Qed.

Lemma Y3D {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
YZ s bs tx msg fence first owns ->
(forall b k,YR bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=scratchStart ->YNi bs a ->
Y9b bs log a ->memory t a=memory s a) ->
account_snapshot s t bs tx.
Proof.
intros Rt Sub Dom Byte W.
refine(Yaf9 s t bs pl rows n bo arr tx log builder msg fence first owns Rt Sub Dom Byte _).
destruct Rt as(hp & os & fs & ws & H & A & Max & _).
intros top a P Low End;unfold Yo in H,P;rewrite H in P;injection P as <-.
change(w2n hp<=scratchStart)in Max;apply W;lia.
Qed.
End QTD.

Module Qv1.
Import QDP QTD QdM Ql0 Qar Qad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qig Q3j QPb QvN QaEJ QPW QaGY Qas QT Qah QU QabB QeO QaK Qgx QaD QaV Qaof QQ Qbp QaH QcO Qcf QJ Qac Qag Qiv Qw4 Qni QiU QmP QN Qay QBl Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cells.
Context(tag:Ygv)(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pin:=(fun x:S=>Yds tag x bs pl rows n bo arr tx log buf msg fence first ws kb X).

Lemma YakE(x y:S)hp:
Pin x ->Yo x hp ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->
QdM.account_snapshot x y bs tx.
Proof.
intros(_ & item & address & inner & (Placed & Cache) & _ & _ & _ & (prior & (rn & _ & _ & _ & _ & RM & _) & _) & _)H Dom B Keep.
destruct(YkR x ws bs item(proj1 Cache)Placed)as(Wlo & Floor).
refine(Yaf9 x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom B _).
intros h a Ph Low End _ _;unfold Yo in H,Ph;rewrite H in Ph;injection Ph as <-;apply Keep;lia.
Qed.

Lemma YZ0(x y:S):
Pin x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
QdM.account_snapshot x y bs tx.
Proof.
intros(_ & item & address & inner & _ & _ & _ & _ & (prior & (rn & _ & _ & _ & _ & RM & _) & _) & _)Dom B Keep.
refine(Y3D x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom B _).
intros a _ End _ _;exact(Keep a End).
Qed.

Lemma YeRw(x y:S):
Pin x ->refund_path x y ->QdM.account_snapshot x y bs tx.
Proof.
intros Seed Path.
assert(E:memaddrs y=memaddrs x /\be y=be x).
{ clear Seed;induction Path as[u v(_ & D & B & _)|stmt u v ev rec fuel r Check M Fr St Run Flow|stmt u v r Run Keys Low|u v w A IH C J].
- exact(conj D B).
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);auto.
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);auto.
- exact(conj(eq_trans(proj1 J)(proj1 IH))(eq_trans(proj2 J)(proj2 IH))). }
exact(YZ0 x y Seed(proj1 E)(proj2 E)(YaJZ x y Path)).
Qed.
End Cells.
End Qv1.

Module QaVy.
Import Qv1 QdM.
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
Import Qae7 QakH Qb9 QbpF QCE QbwC Qas QY QT QU Qcz QZ Qap QaA6 QaE QaD QQ Qv3 QJ QAv Qiv Qw4 QN Qbo QcC Qae.
Import QoC Ql0 Qar Q2T QcH Qf3.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:Ygv).

Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).

Lemma Yboo(x y:T)bs pl rows n bo arr tx log buf msg fence first ws kb X hp stop:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
table_heap_frame x y hp stop ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros BL LT F Keys(R & item & address & L & (Placed & Prefix) & Gaps & Loc & High & Rows & Saved).
pose proof F as[H T0 Al Span _ _ D B W].
split;[exact(YsX x y bs tx msg fence first X hp stop R F)|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Saved))))).
- exact(YcKk x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp stop
Placed Prefix H T0 Al Span Keys D B W).
- refine(Yv0 x y hp stop bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(Yss tx cacheTag)L Rows F _ BL LT).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];discriminate.
Qed.

Definition YeUa(en:T)child message bs pl rows n bo arr tx log buf msg fence first ws kb X:=
forall x y rv hp len key,
reached Qcz.finish_body en(Yh guestFn_set_code)x ->
table_heap_frame en x hp(Yaa hp(len+n2w 8)%w) ->mapped x ->YD x child ->
FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->
Yj x child 160=panSem.Word(n2w 0) ->
Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->
Yj x message 32=panSem.Word key ->
(w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->
Yb1 en x bs tx msg fence first ->Yau x ->
evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->
Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,Yds cacheTag y bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X /\account_snapshot x y bs tx.

Lemma YkNR(en mid:T)child message bs pl rows n bo arr tx log buf msg fence first ws kb X:
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped en ->YD en child ->YG child ->Yau en ->
returned_deposit en en mid child message ->
Yds cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
YeUa en child message bs pl rows n bo arr tx log buf msg fence first ws kb X ->
exists ws1 kb1,Yds cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X /\account_snapshot en mid bs tx.
Proof.
intros BL LT M A Fr Links Ret Seed Publish.
pose proof(proj1 Seed)as R.
pose proof R as(hp & os & fs & warm & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
destruct(Yb9l en en mid child message hp M A H Cap Ret)
as(c & x & y & rv & len & key & At & Mc & Mx & Fee & Size & Small & Code & Len & Addr & Cell & Bound & Heap & Gl & High & Body & Back).
pose proof(YXx en c x child _ _ Fr Fee Heap)as Step.
destruct(Yadd en c x child _ Fee Gl High)as(Safe & W).
assert(Ax:YD x child)by(unfold YD;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L & Roof & _);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }

assert(Pass:Yb1 en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(Y8S en x bs tx msg fence first _ _ Q Q
(fun _ _ I=>or_introl I)Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG & D & B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_ & Roof & _);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x)k=FLOOKUP(globals en)k).
{ intros k Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
pose proof(Yboo en x bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto))Zero Code Len Addr Cell Msg Small Bound Pass
(YsY en x bs tx msg fence first X _ _ R Step Links)Body Sx)as(ws1 & kb1 & Sy & Sxy).
exists ws1,kb1;split.
2:{ refine(Ycb en x mid bs tx _
(Ycb x y mid bs tx Sxy
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X y mid Sy D B
(fun a _=>f_equal(fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
destruct Step as[Ptr P Alx Span Bs Ts Dx Bx W0].
exact(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X en x _ Seed Ptr Dx Bx
(fun a _=>W0 a)). }
refine(YzH cacheTag y mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X BL LT _ Sy).
exact(conj(f_equal snd MG)(conj D(conj B(fun a _=>f_equal(fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
Qed.
End TrackCache.
End QaVy.

Module Qsh.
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
Import QaA QcH QaNt QvN QDP Qas Qqa QaD Qj8 Qnq QdL QlC Qiv QME Qbf QaR QN Qaq Qad Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi evaluate.
Import ListNotations.

Lemma Ygf5 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h top os fs ws owns:
w2n h<=w2n top ->
Yf5 s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->
Yf5 t bs pl rows n bo arr tx log builder msg fence first top os fs ws ->
YZ s bs tx msg fence first owns ->
YZ t bs tx msg fence first owns.
Proof.
intros Grow(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & O & R & W & Group & _)
(Pt & Al & Max & Bl & Tx & Fence & Msg & Top & Bs & Ts & Ot & Rt & Wt & Gt & Unique & _)
(h' & os' & fs' & ws' & H' & _ & _ & _ & _ & _ & _ & _ & _ & _ & O' & R' & W' & Group' & _ & Bounds').
unfold Yo in H';rewrite H in H';injection H' as <-.
assert(Os:os=os').
{ apply(YuV s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(YuV s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(YuV s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists top,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique _))))))))))))))).
2:{ intros b len I;specialize(Bounds' b len I);lia. }
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.

Lemma YKn(x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:
let builder:=BuilderKeyBuffer buf in
Yo x hp ->Yo z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem
(RT & item & address & items & (Placed & Cache) & Gaps & Loc & High & Rows & Sep).
destruct(YkR x ws bs item(proj1 Cache)Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & Apart).
pose proof(Yc7 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
assert(Post:Yf5 z bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ refine(Yqk x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Lay T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split;[exact(Ygf5 x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm X(proj1 Span)Lay Post RT)|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(YgX x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Low End;apply Mem;lia.
- pose proof Cache as((h & H & _ & _ & Base & Ready) & Clear & Buf & _).
pose proof(Yc7 x hp h P H)as E;subst h.
split.
+ exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yh4 x z hp stop ws item Ready(proj1 Span) (Keys(strlit "ws")ltac:(cbn;tauto))D B0 _).
intros b len a R C.
destruct(Ykw x hp ws item Base Ready b len R)as(_ & _ & End).
unfold YA in C.
apply Mem;[|lia].
destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Fit & Re).
pose proof(Ytb x hp item Re b len Seg);lia.
+ refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;exact(conj Post Apart).
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
refine(YbZz x z bs pl rows n bo arr tx first log _ address builder msg fence first(Yss tx cacheTag)hp old fresh warm items
Rows Lay After D B0 _ Bs Ts _(ex_intro _ stop(conj T(conj Al Span)))).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[Tx|[M|(r & b & len & I & Seg & Cell)]]]|J];apply Mem;
try solve[unfold YA in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(Ycu x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold YA in Cell;unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End TrackCache.
End Qsh.

Module QSZ.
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
Import Q8h Qig QlV QcH QjB Qh0 Q9F QvN Q9t Qcp QY QT Qah QU QSM Qan QaK Qaj QQ QbZ Qsk Qn5 QTy Qab Qai QlC Qaf QJ Qcn Qnu Qaa QKX QaG QaR QKO QN Qaq QG Qad Qvr.
Import Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Ye2X input ctxt initial k main sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
(forall p u,reached main sys p u ->FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA start))YaD) ->
reached QG.entry_call start main sys ->
reached main sys(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yba start ws ->w2n YF<=w2n bs ->
forall key,(account_key_phase true s tx key /\YeJ s bs key \/
YeR s tx 8 20 key /\YeR s bs 72 20 key) ->Ya s(strlit "addr")key ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 s ws bs ->Yb7 t ws bs /\YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Origin Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YDR s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Yma ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:Yak s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
pose proof Placed as(l & r & Min & tab & _ & _ & _ & _ & Slot & Below & _).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold QY.Yj in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qaj.YQ guestAst _ initial D)).
assert(W: YFA(Yh guestFn_get_account_optional)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first O /\frozen O ws s u)).
{ intros en last v AtW(Rm & Ro & Fz)Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(Origin after_block_read en
(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q & os & fs & warm' & Hq & Aq & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(Y0k en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yaa4 en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(YaTD ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
assert(Done:Yak t bs pl rows n bo arr tx log builder msg fence first /\
YZ t bs tx msg fence first O /\frozen O ws s t).
{ destruct Mode as[(Kp & Kb)|(Kp & Kb)].
- exact(Ycho ws(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_frozen(Yh guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O
(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run). }
destruct Done
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
split.
{ apply(YgX s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold YA;change(w2n(n2w 88:word 64))with 88;lia. }
refine(YNO t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(Ybvc s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next & N & Grow & _).
unfold Yo in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(Yh4 s t hp stop ws item C Grow _ Dom B _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(Ytb s hp item Ready b len Seg);lia.
Qed.

Theorem Yclp input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start Yz sys ->
reached Yz sys(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yba start ws ->w2n YF<=w2n bs ->
forall key,(account_key_phase true s tx key /\YeJ s bs key \/
YeR s tx 8 20 key /\YeR s bs 72 20 key) ->Ya s(strlit "addr")key ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yb7 s ws bs ->Yb7 t ws bs /\YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys.
exact(Ye2X input ctxt initial k Yz sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D(fun p u=>YafL input ctxt initial k sys p u D Sys)Sys).
Qed.
End QSZ.

Module Q0T.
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
Import Qi7 QbL QaB QYd Qbdq QvN Q4W QbGS Qao2 QCE QT QU QaZ9 Qau Qan Qp7 QaK QaD QQ QbZ Qsk Qn5 Qc2 Q0P Qab Qai QbN QJ Qcn Qac QSZ Qe4 Qgh Qnu Qaa QN QoD QG.
Import QSM Qah.
Import Qdj Qcs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If YpQ YfY panLang.Skip).

Theorem Yax9 input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>Yn8 x ws item kb bs pl rows n bo arr tx log builder msg fence first /\Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
(forall p u,reached main sys p u ->FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA start))YaD) ->
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n YF<=w2n bs ->
Yba start ws ->
(account_key_phase true s tx key /\ YeJ s bs key \/
YeR s tx 8 20 key /\YeR s bs 72 20 key) ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Origin Map Sys Path U P Tables B After Sponge Work Mode Addr Run Time.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E(Pl & Rows);exact(conj(YrP a b ws item kb bs pl rows n bo arr tx log builder msg fence first E Pl)
(YcK a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E Rows)). }
assert(Optional:forall en last v,reached(Yh guestFn_get_account)s(Yh guestFn_get_account_optional)en ->Yl en=Yl s ->
(forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->
evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
assert(ModeE:account_key_phase true en tx key /\YeJ en bs key \/
YeR en tx 8 20 key /\YeR en bs 72 20 key).
{ destruct Mode as[(Phase & Block)|(Phase & Block)].
- left;exact(conj(account_key_phase_frame true s en tx key E Phase)(YhW s en bs key E Block)).
- right;exact(conj(Ynf s en tx 8 20 key E Phase)(Ynf s en bs 72 20 key E Block)). }
pose proof(Ya4 _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct GE as((Place & Cache) & Rows).
split.
- exact(Ye2X input ctxt s0 k main sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Origin Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P Get ltac:(lia)Work Sponge key ModeE(Ad _ Addr)Cache Place).
- destruct ModeE as[(Tx & Bs)|(Tx & Bs)].
+ exact(YaIP input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D(Qaa.Yn _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)Rows).
+ exact(Yax1 input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout
D(Qaa.Yn _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)Rows). }
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
rewrite Yvf in Visit,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Visit Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & Read & Get & Post & Tail & Frame & _).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(YdY _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0 & -> & Lm & ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in *.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaB empty_test final_account b last ret eq_refl Tail)as(u & Test & End).
apply(Same u t(eq_trans Frame(Yjk _ _ _ _ End))).
destruct(YpI _ _ _ _ Test)as[(bit & Cond & Nonzero & Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s YfY b).
{ refine(reached_child _ _ empty_test b _ _
(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YpQ YfY panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as((Place & Cache) & Rows).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & os & fs & warm & H & A & Hi & BT & TF & FM & MF & FH & _) & _) & _).
pose proof(Qaa.Yn _ _ _ _ _ _ Root At)as Site.
destruct(Ya8N start b u hp Map(Yad _ _ _ D)
Site H A Hi ltac:(lia)Empty)as(next & Alloc & Keys).
split.
{ destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
split.
- refine(YgX b u ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros;apply Keep;lia.
- exact(YcKn b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Cache H Pt Al Span
(Ybeh b u(path_mapped _ _ _ _ Map Site)Empty)Dom By Keep). }
exact(Yv0 b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Rows Alloc
(fun k I=>Ybeh b u(path_mapped _ _ _ _ Map Site)Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After).
Qed.

Theorem YbXZ input ctxt s0 k lower sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=fun x=>Yn8 x ws item kb bs pl rows n bo arr tx log builder msg fence first /\Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in
let main:=Yz in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
G s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n YF<=w2n bs ->
Yba start ws ->
(account_key_phase true s tx key /\ YeJ s bs key \/
YeR s tx 8 20 key /\YeR s bs 72 20 key) ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys.
exact(Yax9 input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb
D(fun p u=>YafL input ctxt s0 k sys p u D Sys)Map Sys).
Qed.
End Q0T.

Module QaHb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJn Qht QeH Qah Qau Qaj Qba QaD Qb4 QQ Qa6 Qc8 Qaf QJ QaG QN QG Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Yap2 input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec d ->reached Yec d body en ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
w2n(YE bs)+64<=w2n log /\Yah bs tx /\FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) /\
w2n bs+80<=w2n log /\w2n log+YH<=w2n tx /\
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)).
Proof.
intros D start Visit Path R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof R as(h & old & fresh & warm & _ & _ & Limit & Positive & Tlo & Fence & Msg & Bound & B & T & _).
destruct(YCZ input ctxt s0 k d _ en bs tx D Visit Path B T Positive)as(j & Low & High & Name).
destruct journal_globals_fixed as((Stable & JK) & (Fixed & CK)).
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
rewrite(proj2(Yam _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(YBd start d M(Qau.Yad _ _ _ D)Visit)as(buf & actual & stop & (_ & _ & Cap & _) & _).
destruct(Qb4.initialized_block_key_address input ctxt s0 k d D Visit)as(base & BG & K).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Path)),BG in B.
injection B as ->.
destruct initialized_tail_checked as(_ & _ & _ & _ & StableKey & Keeps & _).
pose proof(YlI bs ltac:(lia)).
split;[exact Low|]. split;[split;lia|]. split;[rewrite(proj2(Yam _ _ Keeps _ _ _ _ Cs StableKey Path));exact K|].
split;[lia|]. split;[exact High|].
rewrite(proj2(Yam _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.
End QaHb.

Module QaX7.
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
Import Qi7 QhC Q2R Qau2 QzY QJu QawR QazK QvN QJ3 QeD QAs Qb9 QYe QDP QeH Qas QT QBZ QU Qap4 Qan QaK Qaj Qvz QQ QbZ Qsk Qn5 Qab Qai QJ Qcn Qac Qag QauM Q0T Qof Qiv Qsh Qnu Qaa QN Qaq QdY QG Qaz.
Import QaHb Qig Qah Qba Qlj Qdj Qcs QiO QhV Qnz Qbk QaU Qaf.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).

Theorem Ydin sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let builder:=BuilderKeyBuffer buf in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot Yec d ->reached Yec d nonce s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YF<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(YN _ _(proj1 Map)_ _ Root)as C.
assert(Origin:forall p u,reached Yec d p u ->
FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA boot))YaD).
{ intros p u Route.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3z input ctxt initial k d D Root). }
pose proof Seed as(_ & i0 & a0 & l0 & (_ & (h0 & _ & _ & _ & _ & (Ws & _)) & _) & _).
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)_ d _ s C(proj2 ws_pointer_after_init)Rd))in Ws.
destruct(Y3A input ctxt initial k d D Root)
as(h_init & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
destruct(Yap2 input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J)as(High & Order & _ & Before & After & _).
pose proof(Yarz s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z /\Key z /\Yds cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ intros g z val At E Arg Get.
pose proof(Yeb s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yb2 s g _ _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z /\Yb1 g z bs tx msg fence first /\
(forall a,YA msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(Y0m input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New & Keep & Words);auto.
- destruct(YXk input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New & Keep & Words);auto. }
destruct Both as(New & Keep & Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yb2 g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
split;[exact(Keep sel RT)|].
pose proof(Yarz g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca /\ YeJ g bs ca \/
YeR g tx 8 20 ca /\YeR g bs 72 20 ca).
{ destruct(YvE bs tx msg fence first g ca Kg(proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(YfL g bs tx ca(proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(Yog g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(Yax9 input ctxt initial k lower Yec d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)items ca val ws item kb
D Origin Map Root(Yn _ _ _ _ _ _ Rd At)U P(conj Place Rows)Before After Floor Work Mode Arg Get ltac:(lia))as(Post & Next).
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
unshelve epose proof(Yasa s t ret ca M Addr _ Call)as Case.
2: destruct Case as(g & z & val & u & last & v & hp & top & Visit & E & Arg & Get & At & A & Fresh & Frame & Body & End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live & Ix & Ord & Links) & Kz & Rz).
pose proof(YrL z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yb2 z u _ _ _ _ _ _(fun X H=>proj1(Yxg z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ & JK).
rewrite(proj2(Yam _ _ JK _ _ _ _ C StableJ Path)),
<-(proj2(Yam _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(Yap2 input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)
as(_ & _ & Buf & _ & _ & Cap).
assert(Bu:Yds cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(YKn cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT & item & address & inner & (Placed & Cache) & Gap0 & JGap & Above & Rows & Sep).
apply(pinned_frame cacheTag last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End).
assert(ReadTx:Yol tx ca \/Yb4 u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm & Idx & Floors & All).
destruct(YbRP u last bs pl rows n bo arr tx log builder msg fence first v ca
(path_mapped _ _ _ _ M At)Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)
as(_ & _ & _ & _ & Move & _ & Early).
split;[exact(Move sel RT)|].
assert(Gap:YuH log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0 & In0 & Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YS in *;tauto. }
destruct(YkR u ws bs item(proj1 Cache)Placed)as(Base & Span).
destruct(YfFK bs pl rows n bo arr tx log buf address msg fence first(Yss tx cacheTag)boot u last v ca inner ws item kb
Map(Yn _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A Ku Body)as(Rend & Cend).
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(YgX u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.



End TrackCache.
End QaX7.

Module Qa7j.
Import QakC.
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
Import QaA QY QT QU QEb QZ QQ QaqX QdM Qjo Qmy Qbf QaG QN Qaq Qar QaO Qbm QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Lemma YdHN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(access:bool)sp tab ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp(if access then message_access_rows else tx_rows) ->
Yj s(if access then msg else tx)(record_offset sp)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key /\Ya s(strlit "value")value /\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
QdM.account_snapshot s t bs tx.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Sp Field M T Body.
assert(Binding:exists item,List.In item(fresh++warm) /\tab=Yv item).
{ destruct access.
- destruct(Ybg _ _ _ _ sp Warm Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
exists item;split;[apply in_or_app;right;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0.
- destruct(Ybg _ _ _ _ sp Tx Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
exists item;split;[apply in_or_app;left;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0. }
destruct Binding as(item & It & ->).
assert(In:List.In item((old++fresh)++warm))by(rewrite <-app_assoc;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s /\be t=be s /\
forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
(forall c k,YV item c k ->YS b len c k) ->
YA b len a ->memory t a=memory s a).
{ destruct Body as[(key & value & K & V & Run)|Run];
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:Yat(fun x n=>x=b /\n=len)item).
{ intros x nn c k(-> & ->);apply Apart. }
exact(YjU s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End
(proj1(YeZ _ _)A b len(conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(Yu7 s t item hp ret Ready(proj1 M)T Run).
intros(c & k & Seg & C);pose proof(Apart c k Seg);unfold YA,YS in *;lia. }
destruct Effect as(D & B & Keep).
set(O:=YR bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YA b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low & Size & End).
exact(Keep b len a Low Size End(fun c k=>proj2(proj1 Group item In)b len c k Ob)Cell). }

refine(Y1i s t bs tx hp old D B Block _ _).
- intros i J;unfold Yj;apply(Owned bs 80);[left;left;left;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
assert(Ne:Yv item<>Yv r).
{ rewrite <-app_assoc in ND;exact(not_eq_sym(YaGM old(fresh++warm)r item ND Old It)). }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End(fun c k=>Peer b len c k Seg)Cell).
Qed.

Lemma YbAu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->
Yj s tx(record_offset sp)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key /\Ya s(strlit "value")value /\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
QdM.account_snapshot s t bs tx.
Proof.
exact(YdHN s t bs pl rows n bo arr tx log builder msg fence first false sp tab ret).
Qed.
End Qa7j.

Module QbnW.
Import Qa7j QdM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdV QaA Qbb QY QT QU QZ QaI QQ Qat QfY Qac QaG QN Qaq Qar QaO Qad Qbm QaT Qcd Qae.

Open Scope N_scope.

Import Qg6 Qcrb.

Theorem YccV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->
evaluate(YdR(record_offset row)name,s)=(None,t) ->QdM.account_snapshot s t bs tx.
Proof.
intros G Member M Key Run.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t(record_offset row)name tx(Yv item)key(proj1 M)TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yv item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
refine(YdM s fin t bs tx Exit _).
refine(Ycb s en fin bs tx
(YdM s s en bs tx Entry(Yja s bs tx))_).
refine(YbAu en fin bs pl rows n bo arr tx log builder msg fence first row _ rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Member SlotE Me T _).
left;exists key,(n2w 1);auto.
Qed.
End QbnW.

Module QcL5.
Import QS6 QDl.
Import Qbf.
Import QT.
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
Import Qbx Qbb QY QZ QMQ Qa9 Qac QbW QakC QaG QN QPz Qaq Qar Qi4 Qare QaO QaT Qcb.
Import Qy0 QBr QdM QaA QPs Qsz Qcd Qmy Qad Qa4 Qbm QQ QU QJ Qoi Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YhL1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yo s hp ->Yj s bs 72=Word(Yv r) ->YaM s hp r ->
(YIV(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))key hp(Yas r) \/ YHW hp r key) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
QdM.account_snapshot s t bs tx.
Proof.
intros(h & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & _ & Group & ND & Bounds)
Ptr Slot Tr Rel M T K V Run.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(Yz6 _ _ _ Bl YaC ltac:(apply in_or_app;right;now left))
as(q & I & (_ & Field) & _).
change(Yj s bs 72=Word(Yv q))in Field.
rewrite Slot in Field;injection Field as Addr.
assert(InQ:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=q)by exact(Ya6 s hp hp r q(proj1 Tr)(proj1(proj1 Group q InQ))Addr).
subst q.
assert(Keep:forall b k a,YR bs pl rows n bo arr tx log builder fence first b k ->
YA b k a ->memory t a=memory s a).
{ intros b k a Own Cell;destruct(Bounds b k Own)as(Low & Size & End).
exact(YjU s t hp r key value ret(proj1 Tr)Ptr Lim M T K V Run b k a Low Size End
(proj1(YeZ _ _)(proj2(proj1 Group r InQ))b k Own)Cell). }
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
split.
- refine(YcgG s t bs tx hp old fresh warm Bl Tx
(fun item J=>proj1(proj1 Group item(in_or_app _ _ _(or_introl J))))ND Fit _).
intros b k a[(-> & ->)|[(-> & ->)|(item & J & Ne & _ & Seg)]]Cell.
+ apply(Keep bs 80);[left;left;left;auto|exact Cell].
+ apply(Keep tx 72);[left;right;auto|exact Cell].
+ change(Yv item<>theWord(Yj s bs 72))in Ne;rewrite Slot in Ne.
assert(A:List.In item((old++fresh)++warm))by(apply in_or_app;now left).
destruct(proj1(proj1 Group item A))as(Base & _ & Str & Live).
destruct(Ycu s hp _ _ _ _ Live Base Str b k Seg)as(Low & Size & End).
apply(YjU s t hp r key value ret(proj1 Tr)Ptr Lim M T K V Run b k a Low Size End);[|exact Cell].
exact(proj1(YeZ _ _)(proj2 Group r item InQ A(not_eq_sym Ne))b k Seg).
- assert(Field:Yj t bs 72=Word(Yv r)).
{ rewrite <-Slot;unfold Yj;apply(Keep bs 80);[left;left;left;auto|].
unfold YA;rewrite Yq by lia;lia. }
assert(Shape:YaM t hp r \/exists nodes order stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp nodes order)).
{ destruct Rel as[Public|Resident].
- exact(Yb7g s t hp r key(Word value)ret Tr Ptr Al Lim Public M T K V Run).
- exact(Y8U s t hp r key value ret Tr Ptr Al Lim Resident M T K V Run). }
destruct Shape
as[Same|(ns & ord & stop & _ & _ & Grown)].
+ exact(Yb3q s t bs tx hp hp r r(proj1 Tr)Slot(proj1 Same)Field ltac:(lia)eq_refl(or_introl eq_refl)).
+ exact(Yb3q s t bs tx hp stop r(relocated_row r hp ns ord) (proj1 Tr)Slot(proj1 Grown)Field ltac:(lia)eq_refl(or_intror(N.le_refl _))).
Qed.
End QcL5.

Module QbgQ.
Import Qnu QS6.
Import Qa4.
Import QaI.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdV QaB Qcp QT QU QNr QRr Qg6 QQ Qn5 QKg Qab QfY Qip QJ Qac QaG QN QaO QTw Qae.

Open Scope N_scope.

Import QcL5 QbnW QdM Qsk QlY QZ Qcd Qsz Qaf3 Qar Qaq QY QaA QaT Qad.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.

Lemma Ycse {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
(YeJ s bs key \/YeR s bs 72 20 key) ->
mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
QdM.account_snapshot s t bs tx.
Proof.
intros Tables Phase M K Run.
assert(Ready:exists hp item,Yo s hp /\Yaj s bs 72(Yv item) /\
YaM s hp item /\ (YIV(Yv item)(array_order(table_arrays_at item))
(YcT(table_arrays_at item))key hp(Yas item) \/YHW hp item key)).
{ destruct Phase as[Phase|(hp & item & P & S & R & Size & Rel)].
2:{ exists hp,item;exact(conj P(conj S(conj R(or_intror Rel)))). }
destruct Phase as[((hp & item & P & S & R & Size) & Above & Fit)|(hp & item & P & S & R & Size & Rel)].
- exists hp,item;split;[exact P|split;[exact S|split;[exact R|left;right;rewrite Size;auto]]].
- exists hp,item;exact(conj P(conj S(conj R(or_introl(or_introl Rel))))). }
destruct Ready as(hp & item & Ptr & Slot & Row & Rel).
pose proof Tables as(h & old & fresh & warm & H & Al & Limit & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Rest).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
destruct(Yoj s t bs(Yv item)ret(proj1 M)BG Slot Run)as(en & fin & rv & key' & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yv item))
by(change(Yj(Yl en)bs 72=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
refine(YdM s fin t bs tx Exit _).
refine(Ycb s en fin bs tx
(YdM s s en bs tx Entry(Yja s bs tx))_).
exact(YhL1 en fin bs pl rows n bo arr tx log builder msg fence first hp item key(n2w 1)rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Pe Field
(YhL s en hp item Entry Row)Rel Me T Key V Body).
Qed.

Theorem YjyV {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start block_lookup_tail s ->
R s ->YeJ s bs key ->Ya s(strlit "addr")key ->
(forall x y v,reached root start after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->QdM.account_snapshot x y bs tx) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->QdM.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(YdM s s t bs tx Frame(Yja s bs tx)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycd s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(ProofBatch0080.Qsk.Yba1 s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(Y5F mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(Yanh mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(Ycd marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
refine(YdM s done_ t bs tx Exit _).
refine(Ycb s before done_ bs tx _(Witness before done_ ret AtWitness Tb Read)).
refine(YdM s marked before bs tx Next _).
refine(Ycb s mark marked bs tx
(YdM s s mark bs tx Entry(Yja s bs tx))_).
exact(Ycse mark marked bs pl rows n bo arr tx log builder msg fence first key value
Tm(or_introl(ProofBatch0080.Qsk.Yba1 s mark bs key Entry Phase))Mm Key Write).
Qed.

Local Definition optional_tail:=Ymp(Yh guestFn_get_account_optional).

Theorem YguJ {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:
let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->
R s ->account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
(forall x y v,reached root start after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->QdM.account_snapshot x y bs tx) ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->QdM.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaB(YdR 8 "addr")optional_tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
pose proof(ProofBatch0080.Qsk.YbBG s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
pose proof(YccV s u bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl)Ms Addr Mark)as Su.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(YdM s u t bs tx Same Su).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycd u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark & _).
pose proof(ProofBatch0080.Qsk.YbBG mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(ProofBatch0080.Qsk.Yba1 u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
refine(YdM s last t bs tx Exit _).
refine(Ycb s marked last bs tx _
(YjyV root start marked last key value bs pl rows n bo arr tx log builder msg fence first Map AtBlock Rmark BlockZ
(YCw mark marked key AddrM MarkM)Witness Read)).
refine(Ycb s mark marked bs tx(YdM s u mark bs tx Entry Su)_).
exact(YccV mark marked bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" key Rm(or_introl eq_refl)Mm AddrM MarkM).
Qed.
End QbgQ.

Module QZj.
Import QaOH Qnu QbnW QaO QJ3 QeD Qhk.
Import Qad.
Import QbgQ QTD QdM QaA QZ QfY Qcp.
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
Import Qi7 QbeD Qciu Qbzv QT QU Qan Qp7 Qaj QaD QMX QQ QbZ Qsk Qn5 Q0P Qab Qai QJ Qaa Qbf QaG QKO QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Theorem Y7O input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
forall key,(account_key_phase true s tx key /\YeJ s bs key \/
YeR s tx 8 20 key /\YeR s bs 72 20 key) ->Ya s(strlit "addr")key ->
QdM.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Key Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yak u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
assert(All:R t /\QdM.account_snapshot s t bs tx).
2:{ exact(proj2 All). }
refine(YKR input ctxt initial k(Yh guestFn_get_account)s s t ret
(fun u=>R u /\QdM.account_snapshot s u bs tx)
D Visit(reached_root _ _)(conj RM(Yja s bs tx))_ _ _ _ Run).
- intros u v E(A & B);exact(conj(Ycd u v _ _ _ _ _ _ _ _ _ _ _ _ E A)
(YdM s u v bs tx E B)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(A & Snap)Fr.
split;[exact(YHi u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|].
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Ycb s u v bs tx Snap
(Yaf9 u v bs pl rows n bo arr tx log builder msg fence first owns A(fun _ _ W=>W)Dom Byte _)).
intros top addr Ptr _ End _ _;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Keep addr End).
- intros en last v At Fr Ad(A & Snap)Opt.
assert(Witness:forall x y rv,reached(Yh guestFn_get_account)s after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y /\QdM.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)|].
refine(Yaf9 x y bs pl rows n bo arr tx log builder msg fence first owns Rm(fun _ _ W=>W)Dom Be _).
intros top addr Ptr Low End _ _;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Keep addr Low End). }
destruct Key as[(Kp & Kb)|Resident].
2:{ refine(Y6t bs pl rows n bo arr tx log builder msg fence first _ s Ms
(fun z=>QdM.account_snapshot s z bs tx)_ _ _ _ en last key v At A
(Ynf s en tx 8 20 key Fr(proj1 Resident))
(Ynf s en bs 72 20 key Fr(proj2 Resident)) (Ad key Ka)Opt Snap).
- intros x y _ E Old;exact(YdM s x y bs tx E Old).
- intros x y addr Rx _ Mx _ Bind Write Old.
exact(Ycb s x y bs tx Old
(YccV x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr Rx(or_introl eq_refl)Mx Bind Write)).
- intros x y addr rv Rx _ Mx B Bind Write Old.
exact(Ycb s x y bs tx Old
(Ycse x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx(or_intror B)Mx Bind Write)).
- intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry & Sxy).
exact(conj Ry(Ycb s x y bs tx Old Sxy)). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(YhW s en bs key Fr Kb)as Block.
split.
+ exact(Ye1Y _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block(Ad key Ka)
(fun x y rv W Q E=>proj1(Witness x y rv W Q E))Opt).
+ exact(Ycb s en last bs tx Snap
(YguJ _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block(Ad key Ka)
(fun x y rv W Q E=>proj2(Witness x y rv W Q E))Opt)).
Qed.

Theorem Yewb input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
forall key,Ycv bs tx msg fence first s key ->Ya s(strlit "addr")key ->
QdM.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge Ix key Key Ka.
refine(Y7O input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge(proj1 Ix)key _ Ka).
destruct(YvE bs tx msg fence first s key Key(proj2(proj2 Ix)))as[Sep|Resident];[left|now right].
assert(Mode:YdQ s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(Yog s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
exact(YfL s bs tx key(proj2(proj2 Ix))Mode).
Qed.
End QZj.

Module Qb4P.
Import QZj Qv1 QdM QbgQ.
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
Import QaA Qa07 QctT QbjM QbwL QctU QbYp QvN Qb9 QbjN QfR Qbdv Qbdu QDP Qaia Qas QT QU QSM Qan QaK QaE Qaj QaD Qhk QvG QQ QbZ Qab Qai QJ Qcn QfY Qac Qof Qiv Qsh Qnu Qaa QN Ql2 QG Qad.
Import Qdj Qcs.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).

Theorem YfCS sel ws kb main sys input ctxt s0 k(s t:S)sp key ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA start))YaD) ->
reached QG.entry_call start main sys ->reached main sys deploy_checks s ->
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YF<=w2n bs ->Ya s(strlit "addr")key ->YeR s bs 72 20 key ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros D start builder Origin Sys Visit Work Before After U P Run Low Sp Floor Sponge Key Bk Ix Seed.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YamE _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ split;[|exact(YdM s s t bs tx Eq(Yja s bs tx))]. exact(pinned_frame cacheTag s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Seed). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycd s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(YaiP x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(Ynf s x bs 72 20 key Ex Bk)as Bx.
pose proof(YbFw x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(Yfh s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(Origin _ a(Yn _ _ _ _ _ _ Visit Ra))Nib)as Now.
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name Ywm ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold Ywm;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya4 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2 & os & fs & warm2 & HH & Align & Hi & BT & TF & FM & MF & Fh & _).
unfold Yo in H,HH;rewrite H in HH;injection HH as <-.
destruct(pinned_frame cacheTag s x bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Ex Seed)
as(RT & item & address & items & (Placed & Prefix) & Gaps & Loc & High & Rows & Sep).
destruct(YkR x ws bs item(proj1 Prefix)Placed)as(LowWs & Top).
assert(Mid:Yds cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ split.
- set(O:=YR bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/sel b len).
pose proof(YhY x bs tx msg fence first O sel R RT)as Joined.
destruct(Ya3I x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)
ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity))as(Y & _).
exact(Yd8 y bs tx msg fence first sel Both Y(fun _ _ I=>or_intror I)).
- exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+ apply(YgX x y ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros cell A;apply(Yck0 ws x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark LowWs Top cell);lia.
+ exact(YfN2 x y key r bs pl rows n bo arr tx log builder msg fence first ws item kb Mx R Bx Kx Mark Prefix).
+ exact(YfN3 x y key r bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address(Yss tx cacheTag)items Mx R Bx Kx Mark Before After Rows). }
destruct(Ya8T input ctxt s0 k a b lower ws hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)
Front Now Below Read Floor(N.le_refl _)Spa)as(stop & Out).
destruct Out as[H0 H1 Al0 Span Keys Dom Byte Keep _].
split.
2:{ pose proof(Ycb s x y bs tx(YdM s s x bs tx Ex(Yja s bs tx))
(Ycse x y bs pl rows n bo arr tx log builder msg fence first key r R(or_intror Bx)Mx Kx Mark))as Sy.
exact(YdM s b t bs tx Et(Ycb s a b bs tx
(YdM s y a bs tx Ea Sy)
(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel a b hp
(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid)H0 Dom Byte Keep))). }
apply(pinned_frame cacheTag b t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Et).
refine(YKn cacheTag a b hp stop bs pl rows n bo arr tx log buf msg fence first ws kb sel H0 H1 Al0 Span Dom Byte _ Before After Keep
(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid)).
intros name N;apply Keys;unfold YcdO;cbn[List.map List.In]in N|-*;tauto.
Qed.
End TrackCache.
End Qb4P.

Module QIs.
Import QdM Qv1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qh9 Qd6 Qbe QyV Qas Qxl QeL QT Qn9 Qa2 QU QaaD Qap QaJ QaF QbV QWz QaD QTs QFp Qbr Qqw QatO Qj9 Qsb QxX QQ Qpp QgR Qab Q3J Qao Qbv Qag Q8V QbgO QblY Qaj0 Qiv Qw4 Qsh Qj6 Qis QN Qa3 QBl Qad Qam Qav Qae.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma Yii8:
forallb(fun k=>forallb(preserves_key k 7)Y01)YqZ=true.
Proof. vm_compute;reflexivity. Qed.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Let builder:=BuilderKeyBuffer buf.
Local Abbreviation Live:=(YrK a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Bundle:=(fun x=>Yds cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Definition YqE(x:S):=Live x /\Bundle x /\account_snapshot a x bs tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

Lemma Ycj8(x z:S):
YG ev ->w2n rec+104<=w2n ev ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i(184::Yjf) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->
YqE x ->qbb o ev rec z ->YqE z.
Proof.
intros Fr Gap G D B Keep(L & Ix & Snap)Iz.
split;[exact(YbW5 a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap G D B Keep L Iz)|].
split.
2:{ refine(Ycb a x z bs tx Snap
(YZ0 cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z Ix D B _)).
intros q H;apply Keep;intros i I;apply Ypy;[exact Fr|cbn[Yjf List.In]in I;intuition lia|lia]. }
refine(YzH cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(conj G(conj D(conj B _)))Ix).
intros q H;apply Keep;intros i I;apply Ypy;[exact Fr|cbn[Yjf List.In]in I;intuition lia|lia].
Qed.

Lemma Ya3r(x z:S):
YG ev ->w2n rec+104<=w2n ev ->Yx z=Yx x ->
memaddrs z=memaddrs x ->be z=be x ->YqE x ->YqE z.
Proof.
intros Fr Gap E D B L.
exact(Ycj8 x z Fr Gap(f_equal snd E:globals z=globals x)D B
(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(YoF o x z ev rec E(proj1(proj1 L)))).
Qed.

Lemma Yiie(x z:S)dst val r:
YG ev ->w2n rec+104<=w2n ev ->YuS[64;72;184]dst val=true ->
YqE x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaU r ->YqE z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1 L))as Ix.
pose proof(Ybly x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i & wv & In & -> & ->).
refine(Ycj8 x z Fe Gap(proj2(Ybi _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Yjf]in In|-*;tauto.
Qed.

Lemma Yiia(x z:S)r:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->YqE x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaU r ->YqE z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(Ybj2 x z o ev rec r Mx Fe Gap(proj1(proj1 L))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@YCz HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(Yzt _(YmM 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qav.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbI _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y48 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G & Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(Ycj8 x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Yjf List.In]in I|-*;tauto.
Qed.
Lemma YfKM root(h:S)site f args:
mapped h ->YG ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/ f=strlit "credit_state_gas_refund") ->
YJ site f args ->YcC root h YqE site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 L))as Ix.
pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Free:forall q,(forall i,List.In i(184::Yjf) ->q<>(ev+n2w i)%w) ->
forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Yjf List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(YaAb root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(Ycj8 x z Fr Gap
(YaF8 c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YF7 c z ev _ YabE r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(Yau6 root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YamB Found)as ->.
set(c:=set_locals ls(dec_clock x))in *.
refine(Ycj8 x z Fr Gap
(YbE8 c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YF7 c z ev _[strlit "min"]r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.

Lemma YfKO root(h:S)site f args:
mapped h ->YG ev ->w2n rec+104<=w2n ev ->
YcE f=true ->YJ site f args ->YcC root h YqE site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At(L & BundleX & Snap)Enter Run Flow.
split;[exact(YdpV a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1 L)))as Sx.
destruct(YCm root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof BundleX as((hp & _ & _ & _ & Ptr & Al & Max & _) & _).
assert(Pt:Yo z hp).
{ unfold Yo;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact Ptr. }
split.
2:{ refine(Ycb a x z bs tx Snap
(YakE cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z hp BundleX Ptr D B _)).
intros q _ End;apply Low;change(w2n Yy)with scratchStart in Max;lia. }
refine(YKn cacheTag x z hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Pt Al
(conj(N.le_refl _)Max)D B _ Before After _ BundleX).
- intros key I.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & _ & Found & _);rewrite(proj1 Mx)in Found.
exact(Ybw key 7 f((proj1(forallb_forall _ _))((proj1(forallb_forall _ _))Yii8 key I)f(YAd f Check))
vs p ls rt Found(set_locals ls(dec_clock x))z r(proj1 Mx)Run).
- intros q _ End;apply Low;change(w2n Yy)with scratchStart in Max;lia.
Qed.
Lemma YaUm(s t:S)stmt r writers:
Yj7 YJt(YEw writers)stmt=true ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->YqE s ->
(forall site f args,writers f=true ->YJ site f args ->
Yha stmt s YqE site f args) ->
evaluate(stmt,s)=(r,t) ->YaU r ->YqE t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>Ya3r x z Fe Gap)as T.
refine(YEG stmt s YqE(fun p=>YJt p || arithmetic_read_only(arithmetic_reader 5)p)
(YDL(YEw writers))M(fun x z _=>T x z)_ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(T x z(Ydf _(YbP 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YJt in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply Ya8C in Rc;subst q.
exact(Yiia x z r0 Mx Fe Gap Full Body Fl).
+ destruct q;try discriminate Sp.
exact(Yiie x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply YsG;exact(reader_invocation stmt s YqE f Ar T M site args Here). }
unfold YEw in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+ apply YsG.
exact(YfKO stmt s site f args M Fe Gap Stack Here).
+ apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply YsG;exact(reader_invocation stmt s YqE _ Ar T M site args Here).
+ apply bool_decide_spec in Cg;apply YsG.
exact(YfKM stmt s site f args M Fe Gap(or_introl Cg)Here).
+ apply bool_decide_spec in Credit;apply YsG.
exact(YfKM stmt s site f args M Fe Gap(or_intror Credit)Here).
+ exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
End TrackCache.
End QIs.

Module Qatf.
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
Import QaA QaOH Qcp QT QU Qan Qaj QMX QQ QbZ Qsk Qn5 Qab Qai QJ QTD QbgQ QbnW QdM Qnu Qaa QaG QKO QN QG QaO Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YdPo input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
forall key,(account_key_phase true s tx key /\ YeJ s bs key \/
YeR s tx 8 20 key /\YeR s bs 72 20 key) ->
Ya s(strlit "addr")key ->
Yak t bs pl rows n bo arr tx log builder msg fence first /\
QdM.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Mode Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yak u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=YR bs pl rows n bo arr tx log builder fence first).
assert(Witness:forall x y rv,reached(Yh guestFn_get_account_optional)s after_block_read x ->R x ->
evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y /\QdM.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
split;[exact(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)|].
refine(Yaf9 x y bs pl rows n bo arr tx log builder msg fence first owns Rm(fun _ _ W=>W)Dom Be _).
intros top addr Ptr Low End _ _;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-;exact(Keep addr Low End). }
destruct Mode as[(Phase & Block)|(Tx & Bl)].
- split.
+ exact(Ye1Y _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms
(reached_root _ _)RM Phase Block Ka(fun x y rv W Q E=>proj1(Witness x y rv W Q E))Run).
+ exact(YguJ _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms
(reached_root _ _)RM Phase Block Ka(fun x y rv W Q E=>proj2(Witness x y rv W Q E))Run).
- refine(Y6t bs pl rows n bo arr tx log builder msg fence first _ s Ms
(fun z=>QdM.account_snapshot s z bs tx)_ _ _ _ s t key ret(reached_root _ _)RM
Tx Bl Ka Run(Yja s bs tx)).
+ intros x y _ E Old;exact(YdM s x y bs tx E Old).
+ intros x y addr Rx _ Mx _ Bind Write Old.
exact(Ycb s x y bs tx Old
(YccV x y bs pl rows n bo arr tx log builder msg fence first
(Build_record_table 8 20 24 32) "addr" addr Rx(or_introl eq_refl)Mx Bind Write)).
+ intros x y addr rv Rx _ Mx B Bind Write Old.
exact(Ycb s x y bs tx Old
(Ycse x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx(or_intror B)Mx Bind Write)).
+ intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry & Sxy).
exact(conj Ry(Ycb s x y bs tx Old Sxy)).
Qed.
End Qatf.

Module QclP.
Import QdM Qa7j QZj QaO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QbL Qaa3 QZi QJ3 QaE6 QeD Qas QT Qke QaaD Qbcr Qm7 Qan QaK QbF Qap Qbu QaE Qaj QaD Qhk Qbr QsK QQ Qa6 Qsk Qn5 Qab QFb Qai Qao QJ Qcn Qasl QIs Q8V Q0T QaUJ Qof Qis Qnu Qaa QN Qa3 QG Qam.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma YfK3 sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->YD h ev ->Ybd h ->
YdG h bs pl rows n bo arr tx log builder msg fence first ->
Ycx bs tx msg fence first h ev ->
w2n YF<=w2n bs ->Yah bs tx ->
YJ site(strlit "get_account")args ->
Yha(before_mark gc_m1 Yby)h
(YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(L & Seed & Snap)Enter Body Fl.
split;[exact(YcNb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_ & _ & _ & Index & _).
pose proof(Yac _ _ _ _ Route)as At.
destruct(Ybdo h x site args(proj1 M)At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(YasS h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(Yaqx h x ev Fr Clear)as Outer.
destruct(YAN h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
pose proof(Yk7 bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct(YrB a u h x z gc_m1 Yby site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0 & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yh2 x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Yk7 bs tx msg fence first h c addr
(Yt6 h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 Decl)|exact(YQ guestAst _ s0 Decl)]).
assert(Mode:account_key_phase true c tx addr /\ YeJ c bs addr \/
YeR c tx 8 20 addr /\YeR c bs 72 20 addr).
{ destruct(YvE bs tx msg fence first c addr Kc(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(YfL c bs tx addr(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(Yog c bs pl rows n bo arr tx log builder msg fence first addr Ic KeyLow)|now left]. }
destruct(YbXZ input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)items addr rv ws item kb
Decl M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Lz)as(Post & Next).
split.
2:{ exact(Ycb a x z bs tx Snap(Ycb x c z bs tx
(YdM x x c bs tx eq_refl(Yja x bs tx))
(Y7O input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor(proj1 Ic)addr Mode Addr))). }
split.
+ exact(proj1(YaoD sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr(YvE bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic sel RT)).
+ exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.

Lemma Yiid sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->Ycx bs tx msg fence first h ev ->
w2n YF<=w2n bs ->Yah bs tx ->
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
evaluate(before_mark gc_m1 Yby,h)=(r,t) ->YaU r ->
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YaUm cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h t _ r YXj
(proj1 Yacv)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold YXj in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St & _) & _) & _ & _ & Ix & _).
destruct(proj1 St)as(Ev & _ & Emp & _).
exact(YfK3 sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End TrackCache.
End QclP.

Module Qaut.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeD Qci Qr1 QjN Qxl Qke QaaD Qan QaK Qap Qbu QaD QaV QBF Qbr QaM QQ Qa6 Qab Qai Qao QJ Qcn Qac Qag Qasl QIs QclP Qaj0 Qis QN QG QRJ.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Local Abbreviation Live:=(YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).

Lemma creation_registered_stage(en:S)p mark c yes b(s t:S)r arm:
mapped en ->YG ev ->w2n rec+104<=w2n ev ->
prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaU v ->Live y) ->
Yj7 YJt(YEw arm)yes=true ->
(forall u,reached Yby en yes u ->forall site f args,arm f=true ->YJ site f args ->
Yha yes u Live site f args) ->
reached Yby en p s ->evaluate(p,s)=(r,t) ->Yaf r ->
Live t \/exists m last,reached Yby en b m /\Live m /\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s /\
reached Yby en(Seq(If c yes panLang.Skip)b)u /\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgP _ _ _ _ Cut _ _ _ _ _ Root Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- exact(YCt _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaU r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u & last & Path & Site & Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YP _ _ _ _ Exec Ms)as Mp.
refine(Ya3r cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre u Fr Gap
(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaU v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as <- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YaUm cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(Ya3r cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap
(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.

Lemma Yiib sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->Ycx bs tx msg fence first h ev ->
w2n YF<=w2n bs ->Yah bs tx ->
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
evaluate(Yby,h)=(r,t) ->Yaf r ->
let P:=YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached Yby h Ygs m /\P m /\evaluate(Ygs,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
refine(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ h t r
(fun _=>false)M Fr Gap C1 _(proj1(proj2 Yacv))_(reached_root _ _)Run Flow).
- intros y v;exact(Yiid cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.

Lemma Yiif sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Yba start ws ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yz a ->reached Yz a Yby h ->
evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->
YG ev ->w2n rec+104<=w2n ev ->Ycx bs tx msg fence first h ev ->
w2n YF<=w2n bs ->Yah bs tx ->
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
(forall m,reached Yby h Ygs m ->
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->
forall site f args,YL5 f=true ->YJ site f args ->
Yha(before_mark gc_m2 Ygs)m
(YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site f args) ->
(forall x,reached Yby h gc_col x ->
forall site args,YJ site(strlit "increment_nonce")args ->
Yha gc_col x
(YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->
evaluate(Yby,h)=(r,t) ->Yaf r ->
let P:=YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in
P t \/exists m last,reached Yby h YcN m /\P m /\evaluate(YcN,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(Yiib sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct Yacv as(_ & _ & K & J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 Ygs,m)=(v,y) ->YaU v ->
YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel y).
{ intros y v;exact(YaUm cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m y _ v YL5
K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ m last r
YNR M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YNR in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y & z & Hit & Iy & Body & Final)].
- left;exact(Ya3r cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap
(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End TrackCache.
End Qaut.

Module QauN.
Import QdM Qa7j QZj QaO.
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
Import QaA QbL QUL QhC QvN Qb9 Qamx Qbge QDP Qas QY QT QU Qke QaiJ QbDJ QacO QmD Qap Qbu QaD Qhk QvG QsK QQ Qgr QOR Qbq QjK Qao Qac QbKh QIs Qbsa QbDN Qof Qiv Qis Qi8 QN Qaq Qar Qa3 QaO Qad Qcd.
Open Scope N_scope.
Import QoC Ql0 Qar.
Section TrackCache.
Context(cacheTag:Ygv).

Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YijJ sel ws kb(s t:S)ev bs pl rows n bo arr tx log buf msg fence first ca:
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Yj s msg 152 ->Yjr s msg 152 ->
Ya s(strlit "contract_address")ca ->Yb4 s bs tx msg fence first ca ->
YdG s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ys4,s)=(None,t) ->
Yds cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
Yds cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s t bs tx.
Proof.
intros builder Before After M Fr Ev Link Tr K Created I Run Seed.
pose proof(proj1(creation_warm_packet sel s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run))as Pass.
destruct(proj1 I)as(hp & old & fresh & warm & Ptr & Al & Lim & _).
destruct(Tr hp Ptr)as(r & Slot & Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
destruct(Y92 s t ev(Yv r)ca M K Ev(conj D(eq_trans Link Slot))Run)
as(en & fin & rv & Entry & Exit & Names & Tab & Key & V & SetCall).
pose proof(Yfh s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm & Cache & Idx).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yv r))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(Yhs s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yb2 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(YcjN en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
pose proof(pinned_frame cacheTag s en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Entry Seed)
as(_ & item & address & inner & (Placed & Prefix) & Gaps & Loc & High & Rows & Sep).
split.
2:{ refine(YdM s fin t bs tx Exit(Ycb s en fin bs tx
(YdM s s en bs tx Entry(Yja s bs tx))_)).
exact(YdHN en fin bs pl rows n bo arr tx log builder msg fence first true
(Build_record_table 152 20 24 4) (Yv r)rv Rm(or_introl eq_refl)SlotE Me Tab
(or_introl(ex_intro _ ca(ex_intro _(n2w 1)(conj Key(conj V SetCall)))))). }
apply(pinned_frame cacheTag fin t bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Exit).
split.
- exact(YgR t fin _ _ _ _ _ sel(eq_sym Exit)(proj1(Pass sel(proj1 Seed)))).
- exists item,address,inner;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+ destruct(YkR en ws bs item(proj1 Prefix)Placed)as(Low & Top).
destruct(YdSl en fin bs tx msg fence first r hp ca(n2w 1)rv
(YR bs pl rows n bo arr tx log builder fence first)
ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)
Me Rm(or_introl SlotE)Re H Query Tab Key V SetCall)as(_ & Keep & _).
apply(YgX en fin ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Bound End;apply(Keep(n2w 88)(w2n bs+80-88)q ltac:(left;left;do 5 right;auto));unfold Qaq.YA;change(w2n(n2w 88:word 64))with 88;lia.
+ exact(YfyT en fin ws item kb bs pl rows n bo arr tx log builder msg fence first
warm_fields(Build_record_table 152 20 24 4)r hp ca(n2w 1)rv
Prefix(or_introl eq_refl)SlotE Re H Al Lim Query Me Tab Key V SetCall).
+ exact(Ydeu en fin bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(Yss tx cacheTag)inner r hp ca(n2w 1)rv
Me After Rows(or_introl SlotE)Re H(or_intror Query)Tab Key V SetCall).
Qed.

Lemma Ydp1 sel ws kb(a e o s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Yj s ev 168=Yj s msg 152 ->Yjr s msg 152 ->
Ya s(strlit "contract_address")ca ->Yb4 s bs tx msg fence first ca ->
YJ site(strlit "warm_address")args ->
Yha(before_mark gc_m2 Ygs)s
(YqE cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "warm_address")args.
Proof.
intros builder Before After M Fr Gap Link Tr K Created Here x p ls rt r z Route(L & Seed & Snap)Enter Body Fl.
split;[exact(Ydp0 a e o s ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
M Fr Gap Link Tr K Created Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(Ix & Quiet & Words & Idx & Pack).
assert(E:x=s /\args=QUL.Ynr).
{ change(lreach(Seq Ys4 YUb)s site x)in Route.
destruct(Yew _ _ _ _ _ Route)as[[-> _]|[L|(u & _ & L)]];[contradiction Here| |].
- destruct(Ybg4 _ _ _ _ _ _ L)as[[-> ->]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(Yg5 _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs & _ & Look & _);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
exact(Y0x(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YcNd s z p ls rt rv M Enter Body)as(t & Run & Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(YijJ sel ws kb s t ev bs pl rows n bo arr tx log buf msg fence first ca Before After M Fr Ev Link Tr K Created Idx Run Seed)as(Pin & Step).
exact(conj(pinned_frame cacheTag t z bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(eq_sym Exit)Pin)
(YdM a t z bs tx(eq_sym Exit)(Ycb a s t bs tx Snap Step))).
Qed.
End TrackCache.
End QauN.

Module Qsv.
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
Import Qig Q3j QHw QPb QvN Q4W QaGY QCE Qas QT Qah QU QRN QeO QfF Qce Qp7 QaK QbF Qap QaE QaD QaV QQ Qbp Qab QaH Qcf Qao QJ QaW Qac Qni QiU QN Qar QEZ Qatl Qa3 Qay Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(L:list table_instance).
Definition YBa(x:state 64 F):=
Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L /\
Yn8 x ws item kb bs pl rows n bo arr tx log builder msg fence first.
Local Abbreviation Step:=YBa.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

Lemma YafG(x y:state 64 F):Yk5 x y ->Step x ->Step y.
Proof.
intros(G & D & B & W) (Rows & Place & Cache).
split.
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & A & Max & _) & _) & _).
refine(Yv0 x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _ _ Before After).
+ constructor;[exact H|unfold Yo;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|
now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;change(w2n hp<=scratchStart)in Max;lia.
+ intros;now rewrite G.
- split.
2:refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B W Cache);
intros;now rewrite G.
refine(YgX x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
pose proof Cache as(_ & _ & _ & hp & _ & _ & _ & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n hp<=scratchStart)in Max;intros;apply W;lia.
Qed.

Lemma YMZ(x y:state 64 F):Yl y=Yl x ->Step x ->Step y.
Proof.
intros Eq;apply YafG;apply(YaaV x x y Eq);repeat split;intros;reflexivity.
Qed.






End Layout.
End Qsv.
