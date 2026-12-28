From Candidate Require Import ProofBatch0056 ProofBatch0070 ProofBatch0054 ProofBatch0069 ProofBatch0068 ProofBatch0067 ProofBatch0051 ProofBatch0043 ProofBatch0044 ProofBatch0047 ProofBatch0013 ProofBatch0004 ProofBatch0038 ProofBatch0028 ProofBatch0034 ProofBatch0018 ProofBatch0005 ProofBatch0000 ProofBatch0009 ProofBatch0014 ProofBatch0077 ProofBatch0078 ProofBatch0104 ProofBatch0101 ProofBatch0027 ProofBatch0042 ProofBatch0006 ProofBatch0015 ProofBatch0039 ProofBatch0016 ProofBatch0023 ProofBatch0055 ProofBatch0022 ProofBatch0001 ProofBatch0035 ProofBatch0061 ProofBatch0053 ProofBatch0049 ProofBatch0046 ProofBatch0024 ProofBatch0037 ProofBatch0012 ProofBatch0030 ProofBatch0026 ProofBatch0073 ProofBatch0045 ProofBatch0057 ProofBatch0041 ProofBatch0036 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0074 ProofBatch0071 ProofBatch0059 ProofBatch0008 ProofBatch0011 ProofBatch0019 ProofBatch0007 ProofBatch0075 ProofBatch0103 ProofBatch0079 ProofBatch0072 ProofBatch0080 ProofBatch0089 ProofBatch0065 ProofBatch0093 ProofBatch0076 ProofBatch0063 ProofBatch0088 ProofBatch0102 ProofBatch0095 ProofBatch0084 ProofBatch0092 ProofBatch0094 ProofBatch0099 ProofBatch0082 ProofBatch0086 ProofBatch0066 ProofBatch0096 ProofBatch0100 ProofBatch0060 ProofBatch0062 ProofBatch0081 ProofBatch0083 ProofBatch0085 ProofBatch0003 ProofBatch0090 ProofBatch0020 ProofBatch0097 ProofBatch0091 ProofBatch0064 ProofBatch0033 ProofBatch0058 ProofBatch0098.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.

Module QbnB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q7j Qbc4 QbSr Qage QcP QaA QbX Qas Qem Qc4 QiI QdJ QhA QlH Qsw QeU QdU QjO QSj Qcb Qa9 Qbb Qbn QaT Qb5 Qbm Qar Qa4 QbT Qaq Qad Qae QaI QU9 QhU Qq3 QdK QaS Qah QbM Qac QU QY QN QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QbNM QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66.

 

Example warm_catalog_globals_checked:
forallb(fun k=>forallb(Qah.entry_ok k Yd4x)(functions guestAst) &&
keeps_key k Yd4x delegated_warm)
[strlit "bal_accounts";Yae false;Yae true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlKc {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory ceiling:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
ceiling<=w2n tab ->
mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
Yaj s child 168 tab ->Yj s msg 152=Word tab ->
w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(delegated_warm,s)=(None,t) ->
YaR t bs tx msg fence first owns /\
Ynj t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover G(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in *.
set(base:=YR bs pl rows n bo arr tx log builder fence first)in *.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(YbSm s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_ & Updated & Kept).
split;[exact Updated|].
destruct(YbSl s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
assert(Ms:mapped setter)by(change(mapped(Yl setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:YaG(w2n hp)(globals setter)).
{ pose proof G as(h & os & fs & ws & H & A & Limit & _).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
exists hp;split;[change(Yo(Yl setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YF6(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top & Pt & Span).
assert(Top:Yo t top)by(change(Yo(Yl t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";Yae false;Yae true] ->
FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C & P).
exact(Yao _ _ C(delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->
forall a,YA b len a ->memory t a=memory s a)
by(intros b len Low Length Below;exact(Ydet s t child tab key bs tx msg fence first owns hp b len
M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(YcdA s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)
as(h & os & fs & ws & H & Bl & Tr & Warm & Full & Unique & Peers).
unfold Yo in H;rewrite Hp in H;injection H as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Active:YaV s bs pl rows n bo arr tx log builder)
by(exact(YnF s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:YdC s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item(in_or_app _ _ _(or_introl In)))as(R & A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q(in_or_app _ _ _(or_introl R)) (in_or_app _ _ _(or_introl Q))Ne). }
destruct(Ypk s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->Yv r<>tab).
{ destruct(Ybg _ _ _ _ _ Warm(or_introl eq_refl))as(pre & selected & post & Where & ((_ & Field) & _)).
change(Yj s msg 152=Word(Yv selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yv pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yv(old++fresh)++map Yv pre)
(map Yv post)(Yv selected)).
- now rewrite <-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite <-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h & oq & fq & H & _ & _ & BoundsBs & BoundsTx & _).
unfold Yo in H;rewrite Hp in H;injection H as <-.
destruct(Ybaj s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group
(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte
(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO))
(fun r b len a In Seg C=>Peers r b len a(in_or_app _ _ _(or_introl In)) (OldPeers r In)Seg C))
as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,Yea s hp directory segments records zones b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(YmL s hp directory segments records zones Dir b len D)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj1(proj1 Reads)b len D);lia|exact C]. }
destruct(proj1 Ix hp old fresh Hp Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
assert(IndexName:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false))
by(apply Names;right;left;reflexivity).
assert(IndexReady:Yay t top item).
{ pose proof Ready as(B & W & Stride & Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(Yfr s t hp top _ _ _(table_lanes item)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(YgU _ _ _ _ _ _ Content B Stride b len S)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj2(proj1 Reads)item Index Ready b len S);lia|exact C]. }
destruct(proj1(proj2 Ix)hp old fresh Hp Bo Tx Group)as(sitem & SIndex & SWidth & SOrder & SReady & SApart & SScratch & SSeparated).
assert(SIndexName:FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true))
by(apply Names;right;right;left;reflexivity).
assert(SIndexReady:Yay t top sitem).
{ pose proof SReady as(B & W & Stride & Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(Yfr s t hp top _ _ _(table_lanes sitem)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(YgU _ _ _ _ _ _ Content B Stride b len S)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj2 Reads sitem SIndex SReady b len S);lia|exact C]. }
exists top,segments,records,zones;split.
- exact(YoN s t hp top directory segments segments records zones Dir M Domain Byte Top
(proj1 Span)(or_introl eq_refl)(Names _(or_introl eq_refl))DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ refine(conj _(conj _ _));[intros high post fresh' H' B' T' G'..|].
3:{ exact(YcfE s t item sitem hp hp top top(proj2(proj2 Ix))Index Ready SIndex SReady IndexName SIndexName IndexReady SIndexReady). }
all:unfold Yo in H';unfold Yo in Top;
rewrite Top in H';injection H' as <-;
destruct(Ypk t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
* exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
* exists sitem;split;[now rewrite SIndexName|].
exact(conj SWidth(conj SOrder(conj SIndexReady(conj SApart(conj SScratch SSeparated))))).
+ split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(YchH s t hp top directory segments segments records zones ceiling item sitem
Dir Reads DirectoryKeep Index IndexName Ready IndexReady SIndex SIndexName SReady SIndexReady).
Qed.
End QbnB.

Module QbzV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QaO6 Qem QbX Qas QrB Qsw QaI QZ Qkj Qap Qbq QbM QKy Q9N QU9 QaoK Qayj Qawj QbC Qjn Qarl QsF Qbc Qac Qaa QJ Qaf QQ QG QN QT Qb2D QcP QbT QaA QY Qad Qae QNI Qbl QU Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa8g QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66.

 

Definition Ydso {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns :=
exists gate ended,
reached YvJ s Ye3 gate /\Yl t=Yl ended /\
Ya gate(strlit "msg")msg /\Yaj gate msg 152 first /\
YaR gate bs tx msg fence first owns /\
evaluate(Ye3,gate)=(Ydq raised rv,ended) /\
((raised=false /\YaAF gate ended gate false rv /\
YaV gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ynj gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/ exists end_arm key stop copied last,
reached Ye3 gate Yj8 copied /\
evaluate(Yj8,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
Yl end_arm=Yl last /\Ya copied(strlit "daddr")key /\aligned 3 key /\
w2n key+24<=w2n stop /\
YaR copied bs tx msg fence first(Yag owns key stop) /\
YaV copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ynj copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj copied msg 152 first /\Yc8 copied child msg /\YaAF gate ended end_arm raised rv /\
(raised=false ->exists warmed fin,
reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\
Yl last=Yl fin /\Ya warmed(strlit "daddr")key /\
YaR warmed bs tx msg fence first(Yag owns key stop) /\
Ynj warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
End QbzV.

Module QbYs.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Qa8g Qbeg Q4B QsF Qsw QrB QaA QbX Qas QcP Qage Qad Qae QG Qab QQ QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Import Qblm QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66 QbzV.

 

Theorem YiEH {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ydso s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
YaR t bs tx msg fence first owns /\
Ynj t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M(gate & ended & Here & Exit & Name & First & Warm & Guard & Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
split.
- change(YaR(Yl t)bs tx msg fence first owns).
rewrite Exit;exact(Yc3y gate ended rv bs tx msg fence first owns Mg Warm Guard).
- destruct Cases as[(Bad & _)|(end_arm & key & stop & copied & last & At & Tail & End & Addr & Align & Room & Group & Block & Catalog & _ & _ & Back & _)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(Yj8,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(YbM0 copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
pose proof(f_equal snd Data:globals last=globals copied)as Globals.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
pose proof Group as(h & old & fresh & ws & Ptr & Al & High & _).
assert(Top:Yo last h)by(unfold Yo;rewrite Globals;exact Ptr).
pose proof(proj2(Yba6 copied last h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Mc Block Catalog Ptr Top Al(conj(N.le_refl _)High)Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Memory) (fun k _=>f_equal(fun g=>FLOOKUP g k)Globals)))as Last.
change(end_arm=ended)in Back;subst end_arm.
exact(YaeP last t bs pl rows n bo arr tx log buf cell directory floor _(eq_trans Exit End)Last).
Qed.
End QbYs.

Module QbTs.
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
Import QbGb QbCL Qsw QPB Qa6 QVo QfU.
Import QbGf QC0 Qm8 QqA Qby.
Import QbNL QrB QoD Qe4 QBX Qau QzA Qbo QbN Qgh.
Import QbGe.
Import QDw QaFf QbJs QaA Qage QM5 Qem Qrc QqY QdU QdJ Qc4 QbX QhA QeU Qaz Qcp QsQ QbR Qaj Qan Qcs Qai QaB Qaf Qab Qaa.
Import Qb2 QbXf Qa1Q QfN QfW QaN Qbn Qb5 Qa0.
Import Qas.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0.
Import QbSt QbGf QbGe QC0 Qb5 Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Yrq:=(Yh guestFn_get_code).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
 
Theorem YcGL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret(a:word 64):
let buf:=YE bs in mapped s ->YaV s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall base bytes,
Yda(Ybp bs pl rows n log bo arr builder tx)tx base bytes ->YA base bytes a ->
(w2n a+8<=w2n buf \/ w2n buf+52<=w2n a) ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run base bytes Region Own Apart.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz & Around);
pose proof(Y2C entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply YaS).
destruct(YaCl u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm & Keep).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
rewrite Mem,(Keep base bytes a Region Own).
change(memory z a=memory s a);rewrite(Around a Apart);exact(f_equal(fun pair=>fst pair a)Before).
Qed.
End QbTs.

Module QbTt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA3 QbSq QbNM Qsw QrB QaA QcP Qage Qas Qap QaI QU9 QsF Qem Qad QbT Qaq QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.

Open Scope N_scope.
Local Opaque evaluate.

Import Qb2D QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66.

 

Import Parameters.
Import Qaq Qap QH5 QZ Qa5G QbnB QbJk QaTG Q7j.
 
Lemma YbR3 {F}(s:state 64 F)bs tx msg fence first owns child a off:
YaR s bs tx msg fence first owns ->YG child ->YA tx 72 a ->off<=280 ->
a<>(child+n2w off)%w.
Proof.
intros(hp & old & fresh & warm & _ & _ & Lim & _ & TF & FM & MF & FH & _)(Lo & Hi & _)(In1 & In2)Off Eq.
apply(f_equal w2n)in Eq;pose proof Yb2C;change scratchEnd with 2965299200 in Hi.
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbTt.

Module QbKq.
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
Import Qa8f QDw Qsw Qarl QaoK QAg QU9 QsF QaA QbC Qas QcP QbT Qaz QfU Qa6 QbR Qaj QaW QJ Qaf Qab QN QT QU QQ QG Qaa Qac Qai QaB Qan.
Import QbNN QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66 Qbik.
Import words.
Import Qa8g QbNN QbGc QaO6 QYN Qayj Qawj Qarl QU9 Qb1 Qbq QfU Qjn QaA QcP QbC Qas Qa6 Qaz QbR Qaj Qau QY Qan Qai QaB QaW Qac Qab QN QT QJ Qaf QQ QG Qaa QU.
Import QbfU QayP QaE2 QaFg QaGa QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66 QbzV.
Import QbTs Qaq Qap QH5 QZ QbTt QDw Qae Qsw Qava Qb5 Qbn QaJ9 QawZ Q4B.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
 
Lemma YaLI {F}(s:state 64 F)bs tx msg fence first owns a off:
YaR s bs tx msg fence first owns ->YA tx 72 a ->off<=176 ->
w2n a<scratchStart /\a<>(msg+n2w off)%w.
Proof.
intros(hp & old & fresh & warm & _ & _ & Lim & _ & TF & FM & MF & FH & _)(In1 & In2)Off.
pose proof Yb2C;pose proof(w2n_lt(Yy:word 64)).
split;[lia|intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia].
Qed.
Lemma Yj5v {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
Ynj s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(hp & segs & recs & zns & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
exists hp,segs,recs,zns;exact(conj Dir(conj Snap(conj(proj1 Ix)(conj Floor(conj Bound(conj Regions(proj1 Reads))))))).
Qed.
End QbKq.

Module QcjO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QaGv QaJH QaGt QaCC Qak6 QAE QdH QaE Qai Qap Qa2 ProtectedGlobal Qah Qfo QU QaB QG QQ Qab QN QT Qaf QJ Qag Qac Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Import QlT QbA QZ QcP QaMQ Q9N QKy Qbeg Qayj QsF Qjn QaO6 QY Qad Qaq.
Lemma Ycdz {F}(s t:state 64 F)msg:
(forall i: N,152<=i<=160 ->Yj t msg i=Yj s msg i) ->
Ybx s msg ->Ybx t msg.
Proof.
intros Keep Order.
change(w2n msg+176<=w2n(theWord(Yj t msg 152)) /\w2n(theWord(Yj t msg 152))+88<=w2n(theWord(Yj t msg 160))).
rewrite !Keep by lia;exact Order.
Qed.

Lemma YiEJ {F}(s t:state 64 F)rv bs tx msg fence first owns:
mapped s ->Ya s(strlit "msg")msg ->YaR s bs tx msg fence first owns ->
evaluate(YvJ,s)=(Ydq true rv,t) ->
Ybx s msg ->Ybx t msg.
Proof.
intros M Msg Group Run Order.
destruct(YaVh _ s s t msg rv(proj1 M)(reached_root YauX s)Msg Run)
as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:YaR gate bs tx msg fence first owns).
{ change(YaR(Yl gate)bs tx msg fence first owns);now rewrite Frame. }
destruct(YG6 gate ended true rv bs tx msg fence first owns Mg Gate Eval)
as[(Bad & _)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(Yj8,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(YbM0 copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Gate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
change(Ybx(Yl t)msg);rewrite Exit,End.
refine(Ycdz gate last msg _ _).
- intros i R;unfold Yj;rewrite Memory;apply Keep;left.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- change(Ybx(Yl gate)msg);now rewrite Frame.
Qed.

Lemma YiZW {F}(start h t:state 64 F)lower child msg rv bs tx fence first owns:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YjZ h ->lower<=clock h ->
YG child ->YD h child ->Ya h(strlit "msg")msg ->Yzg h ->
YaR h bs tx msg fence first owns ->
evaluate(YjZ,h)=(Some(panSem.Return rv),t) ->
Ybx h msg ->Ybx t msg.
Proof.
intros M Base U P At Time Fr Ev Msg Snap Group Run.
destruct(Ybhe start h t lower child msg rv[]eq_refl M Base U P At Time Fr Ev Msg Snap Run)as(_ & Words).
pose proof Group as(hp & old & fresh & warm & Ptr & _ & Hi & _ & _ & _ & MsgTop & FirstEnd & _).
change(w2n hp<=scratchStart)in Hi.
apply Ycdz;intros i R;unfold Yj;apply Words.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcjO.

Module Qc1L.
Import QcjO QlT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qm8 QAp Qem QbX Qas QCy Q57 QfU Qjn QMt Qm7 Qir Qap QaI Qbq QbR Qan Qaz QY Qac QaB Qai QaW Qaj QU QN QT QJ Qaf QQ QG Qab Qaa QaA QPB Qa8f QDw Qage Qsw QZ QkV Qkj QiN Qy7 Qce Qah QcP Qa6 Qb5 Qbl QfS QbT Qaq Qbm.
Open Scope N_scope.
Import QchU Qbpi QaNT Qaq.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext := (Yh guestFn_ext_code_of).
Import QaO6 QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66 Qbik.

 

 
Theorem Ylth input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out YaF s ->
reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaF s ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YG child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->
YfK s msg bs ->Yc8 s child msg ->Yf0 s(child+n2w 168)%w ->
Yah bs tx ->w2n bs<=floor ->w2n YF<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yaj s msg 152 first ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(YaF,s)=(Ydq raised rv,t) ->lower<=clock t ->
exists post last YHB,
reached YaF s YvJ post /\
evaluate(YvJ,post)=(Ydq raised rv,last) /\Yl t=Yl last /\
Ya post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some YHB /\
YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ynj post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj post msg 152 first /\Yc8 post child msg /\
YaR post bs tx msg fence first owns /\
(Ybx s msg ->Ybx post msg) /\
(forall a,YA tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yaj s child 112 msg)by(split;[apply(Yca s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YDY raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)
Ev Slot(YEl s msg bs Inputs)Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
YvJ,call)=(Ydq raised rv,end_))in R.
destruct(YEp raised YaF s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (Yhw(strlit "ext_code_of")eq_refl)Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaN _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaR ent bs tx msg fence first owns).
{ change(YaR(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,Yct ptr 20 a ->exists b len,owns b len /\YA b len a).
{ intros a A;destruct(Yxd bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:Ynj ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YaeP s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)
(eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YhfN input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:YaR post bs tx msg fence first owns).
{ change(YaR(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(YnF post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YaeP ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)|].
assert(TxRecip:forall a,YA tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(YnF ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as TablesEnt.
pose proof(Yfjc _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)as ScanEnt.
destruct(YiGF input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd D Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Dispatch Visit))TablesEnt ScanEnt
Base Front Lo ltac:(lia)Addr U P Call Cut)as(_ & TxK).
intros a In;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':YA tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(Yl ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,Ykd s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(YbN _ _ _ _ Next).
+ unfold Yj in *;rewrite Observed;[exact Value|left;unfold YA].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:Ybx s msg ->Ybx post msg).
{ apply Ycdz;intros i RangeI;unfold Yj;apply Observed;left.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
unfold YA;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(Yam _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+ split;unfold Yj in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(YsU child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold YA.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qc1L.

Module QdwY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaA3 QbSq QbNM Qsw QrB QaA QcP Qage Qas Qap QaI QU9 QsF Qem Qad QbT Qaq QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.

Open Scope N_scope.
Local Opaque evaluate.

Import Qb2D QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66.

 

Import Parameters.
Import QbTt QaNT Qbph Qbpi QbSr Qa9 QaT QaA Qbm Qar QaO Qbb.
Import Qaq Qap QH5 QZ Qa5G QbnB QbJk QaTG Q7j.
 
Theorem YiLW {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->YG child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
Yaj copied child 168 first ->Yaj copied msg 152 first ->
YaR copied bs tx msg fence first owns ->
Ynj copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,Yct key 20 a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yj8,copied)=(None,last) ->
exists warmed fin,reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\Yl last=Yl fin /\
Ya warmed(strlit "daddr")key /\YaR warmed bs tx msg fence first owns /\
Ynj warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(forall a,YA tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(YnF copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(YbGV copied last child first key bs tx msg fence first owns
(fun s=>Ynj s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,YA tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
(fun s=>Ynj s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,YA tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yo mid h)by(unfold Yo;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(Yba6 copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before & Kept).
pose proof(YnF s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(YkPN s t child fee bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_ & _ & Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(YbR3 s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|
exact(YbR3 s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+ exact(YbHO s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(Yanc s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+ exact(YbHO s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(Yanc s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before & Kept).
split;[exact(proj2(YlKc s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write))|].
destruct(YbSm s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_ & _ & Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(Yanc s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j & tb & Ij & Gj & Ca).
destruct(YcdA s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)
as(hq & oq & fq & wq & Hq & Blq & Trq & Wmq & Grq & NDq & Peer).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(Ybg s tx tx_rows fq r Trq Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(Yj s tx(record_offset r)=Word(Yv q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(Ybg s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))
as(xs' & w0 & ys' & Eq' & ((_ & Gw) & _)).
change(Yj s msg 152=Word(Yv w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(Yv q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(YcY1 _ _(Yv q)NDq).
+ rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+ rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.
End QdwY.

Module QcuI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QaO6 Qem QbX Qas QrB Qsw QaI QZ Qkj Qap Qbq QbM QKy Q9N QU9 QaoK Qayj Qawj QbC Qjn Qarl QsF Qbc Qac Qaa QJ Qaf QQ QG QN QT Qb2D QcP QbT QaA QY Qad Qae QNI Qbl QU Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import Qa8g QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66.

 

Import QbzV QbTt QdwY QaNT Qbpi Qaq.
 
Definition YcOB {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns :=
exists gate ended,
reached YvJ s Ye3 gate /\(forall a,YA tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\Yl t=Yl ended /\
Ya gate(strlit "msg")msg /\Yaj gate msg 152 first /\
YaR gate bs tx msg fence first owns /\
evaluate(Ye3,gate)=(Ydq raised rv,ended) /\
((raised=false /\YaAF gate ended gate false rv /\
YaV gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ynj gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/ exists end_arm key stop copied last,
reached Ye3 gate Yj8 copied /\(forall a,YA tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\
evaluate(Yj8,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
Yl end_arm=Yl last /\Ya copied(strlit "daddr")key /\aligned 3 key /\
w2n key+24<=w2n stop /\
YaR copied bs tx msg fence first(Yag owns key stop) /\
YaV copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Ynj copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj copied msg 152 first /\Yc8 copied child msg /\YaAF gate ended end_arm raised rv /\
(raised=false ->exists warmed fin,
reached Yj8 copied Yjb warmed /\evaluate(Yjb,warmed)=(None,fin) /\
Yl last=Yl fin /\Ya warmed(strlit "daddr")key /\
YaR warmed bs tx msg fence first(Yag owns key stop) /\
Ynj warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(forall a,YA tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).

Theorem Yiw3 {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->YG child ->Yc8 s child msg ->
YaV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yaj s msg 152 first ->
YaR s bs tx msg fence first owns ->
evaluate(YvJ,s)=(Ydq raised rv,t) ->
YcOB s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold YcOB.
change(evaluate(YauX,s)=(Ydq raised rv,t))in Run.
assert(Guard:exists gate ended,reached YauX s Ye3 gate /\
Ya gate(strlit "msg")msg /\Yl gate=Yl s /\
evaluate(Ye3,gate)=(Ydq raised rv,ended) /\Yl t=Yl ended).
{ destruct raised;[eapply YaVh|eapply YJx];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:YaV gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(YaV(Yl gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YaeP s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yaj gate msg 152 first).
{ change(Yaj(Yl gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Yc8 gate child msg).
{ change(Yc8(Yl gate)child msg);now rewrite Frame. }
assert(WarmGate:YaR gate bs tx msg fence first owns)
by(change(YaR(Yl gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,YA tx 72 a \/journal_header s tx a ->memory gate a=memory s a)
by(intros a _;change(memory(Yl gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(YG6 gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)
as[(Normal & Skip)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:Yo copied stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yo in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(YbN _ _ _ _ At)as Domain.
pose proof(QNI.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;Yae true] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(Yba6 gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog
Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc & Cc).
assert(FirstCopied:Yaj copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yj;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YKy gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,YA tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0 & os0 & fs0 & ws0 & H0 & _ & _ & _ & TF0 & FM0 & MF0 & FH0 & _).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as <-;destruct In;lia.
- destruct(YcSA gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1 & H1 & _ & Hi1).
unfold Yo in H1;rewrite Ptr in H1;injection H1 as <-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab & Ev & WarmCell & MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as <-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yaj copied child 168 first).
{ split;[exact(Yca copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
refine(YiLW copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yag owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)_ Tail).
exact(YrT hp stop owns Al Room).
Qed.
End QcuI.

Module QdwZ.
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
Import QuA.
Import QaA QbC.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Import Qgr Qaq QcP Qa9 Qfv Qar QaT.
 
Theorem YgxP {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)o row tab key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
YaR s bs tx msg fence first owns ->List.In row(owner_rows o) ->
Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaR t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(forall row' tab' x,List.In row' tx_rows ->Yj s tx(record_offset row')=Word tab' ->tab'<>tab ->YA tab' 88 x ->memory t x=memory s x).
Proof.
intros BsR TxR MsgR(hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)
Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\YaP s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybg _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(Ybg _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yv item))by(congruence).
destruct(Yapa s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->YA b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall row' tab' x,List.In row' tx_rows ->Yj s tx(record_offset row')=Word tab' ->tab'<>tab ->YA tab' 88 x ->memory t x=memory s x).
{ intros row' tab' x InR G' Ne Cx.
destruct(Ybg s tx tx_rows fresh row' Tx InR)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(Yj s tx(record_offset row')=Word(Yv q))in Gq;rewrite G' in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite ListEq in Iq.
assert(Iq':List.In q(pre++post)).
{ apply in_app_or in Iq as[A|[B|B]];[apply in_or_app;left;exact A| |apply in_or_app;right;exact B].
exfalso;subst q;apply Ne;rewrite Tq;exact(eq_sym Addr). }
apply(Keep(Yv q)88 x);[right;exists q;split;[exact Iq'|left;split;reflexivity]|now rewrite<-Tq]. }
split;[|exact(conj W Peer)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YaKP s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold Yv2;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:Yne s t msg 176).
{ split;[exact Dom|intros c[L E];apply(W fence(w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(YbxC pre item post a)as Same;rewrite <-ListEq in Same.
destruct(Ya9T(old++fresh)warm _ Same)as(both & warm' & NewList & BothSame & WarmSame).
destruct(Ya9T old fresh _ BothSame)as(old' & fresh' & MidList & OldSame & TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(Y81 t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(Y81 t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* refine(Y81 t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r[<-|[<-|[]]];vm_compute;discriminate.
* rewrite <-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End QdwZ.

Module QcIB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QBv QbX Qem Qsw QaA QcP Qgr Qage Qar QcV Qcb Qbm Qb5 Qbn QaT Qa9 Qbb QaO Qas Qaz QY QU QN QT QJ Qaf QQ QG Qad QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaLb QdwZ QaNT QchS Qgr Qaq QbX Qa9 QaT Qbb.
 
Lemma YhLU {F}(s:state 64 F)bs pl rows n bo arr tx log builder row j a b:
YaV s bs pl rows n bo arr tx log builder ->List.In row(block_rows++[YaC]) ->
List.In j[16;32;48;64;24;56] ->Yj s bs(record_offset row)=Word a ->Yj s tx j=Word b ->a<>b.
Proof.
intros(hp & old & fresh & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & Unique & _)Ir Ij Ga Gb Eq;subst b.
destruct(Ybg s bs _ old row Bl Ir)as(xs & q & ys & Eq1 & ((_ & Gq) & _)).
destruct(journal_row j Ij)as(r & Itx & Or).
destruct(Ybg s tx tx_rows fresh r Tx Itx)as(xs' & q' & ys' & Eq2 & ((_ & Gq') & _)).
change(Yj s bs(record_offset row)=Word(Yv q))in Gq.
change(Yj s tx(record_offset r)=Word(Yv q'))in Gq';rewrite Or in Gq'.
rewrite Ga in Gq;rewrite Gb in Gq';injection Gq as Hq;injection Gq' as Hq'.
rewrite map_app in Unique;apply(YcY1 _ _ a Unique).
- rewrite Hq,Eq1;apply in_map;apply List.in_elt.
- rewrite Hq',Eq2;apply in_map;apply List.in_elt.
Qed.
Theorem YgxJ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret ceiling:
let builder:=BuilderKeyBuffer buf in
let base:=YR bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
YaR s bs tx msg fence first owns ->
YfN s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if block then block_rows++[YaC]else tx_rows) ->
Yj s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Yct key(record_key_size row)a ->exists b len,owns b len /\YA b len a) ->
(block=false ->List.In(record_offset row)[8;40]) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaR t bs tx msg fence first owns /\
YfN t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Mark Run.
pose proof(YnF s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp & old & fresh & warm & Ptr & A & Hi & Bf & Tf & Mf & Top & Hf & B & X & Block & Tx & W & Group & ND & Bounds).
assert(Extent:forall h,Yo s h ->forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as <-;exact Bounds. }
set(regular:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Ready:YdC s hp owns(old++fresh))
by(eapply YahB;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->YdC s h regular(os++fs) ->
forall item,List.In item(os++fs) ->Yat owns item).
{ intros h os fs P Bl Tr All item I.
destruct(Ypk s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaR t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a)).
{ destruct block.
- destruct(YgxP s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run)as(T1 & W1 & P1).
split;[exact T1|split;[exact W1|]].
intros a(j & tb & Ij & Gj & Ca);destruct(journal_row j Ij)as(r' & Ir & Or).
apply(P1 r' tb a Ir);[rewrite Or;exact Gj| |exact Ca].
intro E;subst tb;exact(YhLU s bs pl rows n bo arr tx log builder row j _ _ Active Member Ij Slot Gj eq_refl).
- destruct(YgxP s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run)as(T1 & W1 & P1).
split;[exact T1|split;[exact W1|]].
intros a(j & tb & Ij & Gj & Ca);destruct(journal_row j Ij)as(r' & Ir & Or).
apply(P1 r' tb a Ir);[rewrite Or;exact Gj| |exact Ca].
intro E;subst tb;exact(Yfgg s bs pl rows n bo arr tx log builder(record_offset row)j _ _ Active(Mark eq_refl)Ij Slot Gj eq_refl). }
destruct(Updated)as(Tables & Words & Hd).
split;[exact Tables|].
refine(conj _(conj Words Hd)).
exact(proj1(Yd5s s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b & len & R & Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run)).
Qed.
End QcIB.

Module Qdw0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaLb Qem Qas Qsw QaA QcP Qar QdV QlY Qbm Qb5 Qbn QaT Qa9 QaO Qbb Qaz QY QU Qac QaI QN QT QJ Qaf QQ QG Qad QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QDw.
Import QcEO QcIB QaNT.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.

Local Abbreviation CBefore := (Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
 
Theorem YjZA ceiling(s t:state 64 F)addr:
mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
evaluate(YdR 8 "addr",s)=(None,t) ->CBefore ceiling t /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M C(Fit & Query)Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybg s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(YDc bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yv item))
by(change(Yj(Yl ent)tx 8=Word(Yv item));rewrite En;exact(proj2 Slot)).
destruct(YgxJ ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row(Yv item)addr(n2w 1)ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query(fun _=>or_introl eq_refl)Body)
as(Warm & Final & Words & Hd).
split.
2:{ split;[intros b len a Owned Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yl ent)a=memory s a);now rewrite En|].
intros a Ha;assert(Ha':journal_header ent tx a)by(change(journal_header(Yl ent)tx a);rewrite En;exact Ha).
change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Hd a Ha');change(memory(Yl ent)a=memory s a);now rewrite En. }
exact(YDc bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.

Theorem YjZv ceiling(s t:state 64 F)addr ret:
mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->CBefore ceiling t /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M C(Fit & Query)Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block In)as(pre & item & post & _ & (Slot & _)).
destruct(Yoj s t bs(Yv item)ret(proj1 M)Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(YDc bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yv item))
by(change(Yj(Yl ent)bs 72=Word(Yv item));rewrite En;exact(proj2 Slot)).
destruct(YgxJ ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
YaC(Yv item)addr(n2w 1)val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query(fun E=>False_ind _(Bool.diff_true_false E))Body)
as(Warm & Final & Words & Hd).
split.
2:{ split;[intros b len a Owned Cell;change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(Yl ent)a=memory s a);now rewrite En|].
intros a Ha;assert(Ha':journal_header ent tx a)by(change(journal_header(Yl ent)tx a);rewrite En;exact Ha).
change(memory(Yl t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Hd a Ha');change(memory(Yl ent)a=memory s a);now rewrite En. }
exact(YDc bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End Qdw0.

Module QcIC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QDw QaA Qas QdV Qaz QBj Qcp Qip QaB QaW Qac Qa0 QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import QaFf QcEO Qaq Qdw0 QaNT Qbpi QbXf.
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation CBefore := (Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
 
Theorem YjZU ceiling(s t:state 64 F)addr rv:
mapped s ->CBefore ceiling s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->CBefore ceiling en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->
CBefore ceiling last /\forall a,YA tx 72 a \/ journal_header en tx a ->memory last a=memory en a) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->
CBefore ceiling t /\forall a,YA tx 72 a \/ journal_header s tx a ->memory t a=memory s a.
Proof.
intros M Cat Q Addr Witness Run.
pose proof Cat as((hp & old & fresh & warm & _ & _ & Lim & _ & TF & FM & MF & FH & _) & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(TxOwned:owns tx 72)by(apply Cover;left;right;auto).
set(P:=fun u:state 64 F=>forall a,YA tx 72 a \/ journal_header s tx a ->memory u a=memory s a).
assert(Lift:forall u a,P u ->journal_header s tx a ->journal_header u tx a)
by(intros u a Pu Ha;exact(Yanc u s tx a Fit(fun b B=>Pu b(or_introl B))Ha)).
refine(owned_catalog_optional_observer owns(fun u=>CBefore ceiling u /\ P u)
_ _ _ s t addr rv M(conj Cat(fun _ _=>eq_refl))Q Addr _ Run).
- intros u v Frame[Cu Pu];split;[exact(YDc bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling u v Frame Cu)|].
intros a A;change(memory(Yl v)a=memory s a);rewrite Frame;exact(Pu a A).
- intros u v key Mu[Cu Pu]Query Key Mark.
destruct(YjZA bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key Mu Cu Query Key Mark)as(Cv & Keep & Hd).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep tx 72 a TxOwned In)(Pu a(or_introl In)))|exact(eq_trans(Hd a(Lift u a Pu Ha))(Pu a(or_intror Ha)))]].
- intros u v key r Mu[Cu Pu]Query Key Mark.
destruct(YjZv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key r Mu Cu Query Key Mark)as(Cv & Keep & Hd).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep tx 72 a TxOwned In)(Pu a(or_introl In)))|exact(eq_trans(Hd a(Lift u a Pu Ha))(Pu a(or_intror Ha)))]].
- intros u v r Here[Cu Pu]End Time;destruct(Witness u v r Here Cu End Time)as(Cv & Keep).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep a(or_introl In))(Pu a(or_introl In)))|exact(eq_trans(Keep a(or_intror(Lift u a Pu Ha)))(Pu a(or_intror Ha)))]].
Qed.
End OwnedAccountLookup.
End QcIC.

Module Qb3R.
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
Import QbGb QbCL Qsw QPB Qa6 QVo QfU.
Import QbGf QC0 Qm8 QqA Qby.
Import QbNL QrB QoD Qe4 QBX Qau QzA Qbo QbN Qgh.
Import QbGe.
Import QDw QaFf QbJs QaA Qage QM5 Qem Qrc QqY QdU QdJ Qc4 QbX QhA QeU Qaz Qcp QsQ QbR Qaj Qan Qcs Qai QaB Qaf Qab Qaa.
Import Qb2 QbXf Qa1Q QfN QfW QaN Qbn Qb5 Qa0.
Import Qas.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Q4A QbX Qaz.
Import QA0.
Import QbTs QcIC Qcsn Qf8 QZ Qaq QchU Qbpi QaNT QbN2 Qad.
Import QbSt QbGf QbGe QC0 Qb5 Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Yrq:=(Yh guestFn_get_code).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
 
Theorem Ylt0 input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out opt s ->
reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
forall a,YA tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
refine(YjZU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm & Catalog)End Ct.
pose proof(YnF en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YDr input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(Yn _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(YaH _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
pose proof(YnF en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as GroupA.
intros a[In|Ha].
- exact(YhqL input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(Yn _ _ _ _ _ _ Site Here)GroupA Front U P End Ct' a In).
- exact(YfjE input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(Yn _ _ _ _ _ _ Site Here)GroupA Front U P End Ct' a Ha). }
split.
- exact(YaCL input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys(Yn _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(Yc6u input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.

Theorem Yfc3 input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached sys_body sys(Yh guestFn_get_account)s ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
forall a,YA tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@YDc HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite Yvf in Run,Site.
destruct(YeE _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Zw:Catalog z /\forall a,YA tx 72 a \/journal_header s tx a ->memory z a=memory s a).
{ apply(Ylt0 input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit KeyFit D Out(Yn _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z & Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(Yjk _ _ _ _ End))as Result.
assert(Lift:Catalog mid /\(forall a,YA tx 72 a \/journal_header s tx a ->memory mid a=memory b a) ->Catalog t /\forall a,YA tx 72 a \/journal_header s tx a ->memory t a=memory s a).
{ intros[Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
intros a Sa;change(memory(Yl t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite(Keep a Sa);exact(Saved a Sa). }
apply Lift.
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj B(fun _ _=>eq_refl))].
assert(E:reached sys_body sys YfY b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(YnF b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M(Yad _ _ _ D)
(Yn _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
2:{ assert(FitB:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
intros a[In|Ha];apply Keep;[destruct In;lia|].
destruct(YcSA b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)a Group
(Yanc b s tx a FitB(fun c C0=>Saved c(or_introl C0))Ha))as(h1 & H1 & _ & Hi1).
unfold Qad.Yo in Ptr,H1;rewrite Ptr in H1;injection H1 as <-;exact Hi1. }
split.
- exact(YGD b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(Y9E b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.

Theorem Yd8s {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=YE bs in mapped s ->YaV s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,journal_header s tx a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run a Ha.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz & Around);
pose proof(Y2C entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply YaS).
destruct(YgmZ u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia)Key Write)as(Gm & Keep & Hd).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
destruct Ha as(j & tb & Ij & Gj & Ca).
destruct(YcU9 s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp1 & _ & Lo1 & Hi1 & Ap1).
pose proof(Ap1 _ _(active_key_region bs pl rows n bo arr tx log builder))as Sep;unfold YS in Sep.
pose proof G as(hg & og & fg & Hg & _ & _ & _ & TxG & _).
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
assert(MemS:forall x,(w2n x+8<=w2n buf \/ w2n buf+52<=w2n x) ->memory z x=memory s x).
{ intros x X;rewrite(Around x X);exact(f_equal(fun pair=>fst pair x)Before). }
assert(Gju:Yj u tx j=Word tb).
{ unfold Yj in *;change(memory z(tx+n2w j)%w=Word tb);rewrite MemS;[exact Gj|right;rewrite Yq by(pose proof(w2n_lt hg);lia);unfold buf in *;lia]. }
rewrite Mem,(Hd a(ex_intro _ j(ex_intro _ tb(conj Ij(conj Gju Ca))))).
change(memory z a=memory s a);apply MemS;unfold buf in *;destruct Ca,Sep;[right|left];lia.
Qed.

Theorem Yfc6 input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Yah bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->
reached sys_body sys YaF dispatch ->reached YaF dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
Ysl bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YF<=w2n bs ->
query_owned owns addr ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall a,YA tx 72 a \/journal_header s tx a ->memory t a=memory s a.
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
assert(MidWord:Catalog mid /\forall a,YA tx 72 a \/journal_header s tx a ->memory mid a=memory s a).
{ apply(Yfc3 input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid & Saved).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(YnF code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yn _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(YoV input ctxt s0 k out _ code_entry D Out Full)as(owner & Bs & Sk).
pose proof Active as(hp & os & fs & Ptr & A1 & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(YuZ input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))as Result.
assert(FitC:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(BkLo:w2n bs+80<=w2n(YE bs))by lia.
assert(BkHi:w2n(YE bs)+64<=w2n tx)by lia.
intros a0 Sa;change(memory(Yl t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
assert(Kc:memory post a0=memory code_entry a0).
{ destruct Sa as[In|Ha].
- assert(Ap0:w2n a0+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a0)by(right;destruct In;lia).
exact(YcGL code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0
(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun tx 72(or_intror(conj eq_refl eq_refl))In Ap0).
- exact(Yd8s code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v
(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun a0(Yanc code_entry s tx a0 FitC(fun c C0=>Saved c(or_introl C0))Ha)). }
rewrite Kc;exact(Saved a0 Sa).
Qed.
End Qb3R.

Module Qdw1.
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
Import Qa8f QDw Qsw Qarl QaoK QAg QU9 QsF QaA QbC Qas QcP QbT Qaz QfU Qa6 QbR Qaj QaW QJ Qaf Qab QN QT QU QQ QG Qaa Qac Qai QaB Qan.
Import QbNN QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66 Qbik.
Import words.
Import Qa8g QbNN QbGc QaO6 QYN Qayj Qawj Qarl QU9 Qb1 Qbq QfU Qjn QaA QcP QbC Qas Qa6 Qaz QbR Qaj Qau QY Qan Qai QaB QaW Qac Qab QN QT QJ Qaf QQ QG Qaa QU.
Import QbfU QayP QaE2 QaFg QaGa QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66 QbzV.
Import QbKq Qb3R QaNT QbTs Qaq Qap QH5 QZ QbTt QDw Qae Qsw Qava Qb5 Qbn QaJ9 QawZ Q4B.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
 
Theorem Yiox input ctxt s0 k out sys dispatch warmed fin key stop lower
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
YRF bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
evaluate(Yjb,warmed)=(None,fin) ->
exists post last,reached Yjb warmed YnU post /\
evaluate(YnU,post)=(None,last) /\Yl fin=Yl last /\clock fin=clock last /\
YRF bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post /\
(forall a,YA tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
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
pose proof(YaF3 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(YhfN input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
assert(TxEf:forall a0,YA tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(Yfc6 input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D
Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(Yj5v _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))
Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(YaF3 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End Qdw1.

Module Qc1M.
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
Import Qa8f QDw Qsw Qarl QaoK QAg QU9 QsF QaA QbC Qas QcP QbT Qaz QfU Qa6 QbR Qaj QaW QJ Qaf Qab QN QT QU QQ QG Qaa Qac Qai QaB Qan.
Import QbNN QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66 Qbik.
Import words.
Import Qa8g QbNN QbGc QaO6 QYN Qayj Qawj Qarl QU9 Qb1 Qbq QfU Qjn QaA QcP QbC Qas Qa6 Qaz QbR Qaj Qau QY Qan Qai QaB QaW Qac Qab QN QT QJ Qaf QQ QG Qaa QU.
Import QbfU QayP QaE2 QaFg QaGa QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66 QbzV.
Import Qdw1 QcuI Qa20 Qbph QbKq Qb3R QaNT QbTs Qaq Qap QH5 QZ QbTt QDw Qae Qsw Qava Qb5 Qbn QaJ9 QawZ Q4B.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
 
Theorem YjON input ctxt s0 k out sys dispatch ended post resumed lower rv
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
YcOB post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->
YaR ended bs tx msg fence first base /\
Ynj ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
YIW post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Md);apply(Yca dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate & last & Gate & TxGate & Exit & Name & First & WarmGate & Guard & Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaN _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaF dispatch Yfn s ->
YaR s bs tx msg fence first base ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(Yfn,s)=(Some(panSem.Return rv),last) ->
YaR ended bs tx msg fence first base /\
Ynj ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
YIW s ended tx).
{ intros s At Tables Catalog Final.
destruct(YiKp dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)
as(After & Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(YaR(Yl ended)bs tx msg fence first base);now rewrite Frame.
- exact(YaeP last ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Before).
- intros a H0;change(memory(Yl ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart /\a<>(msg+n2w 112)%w /\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(YaLI s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low & N1).
destruct(YaLI s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_ & N2);auto.
- destruct(YaHF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc & Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low & N1 & N2).
exact(YRT start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG & oG & fG & wG & _ & _ & _ & _ & TFG & FMG & MFG & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_ & (At & Eval) & Group & Catalog)|
(end_arm & key & stop & copied & result & Copied & TxCopied & CopyRun & ArmFrame & Key & Al & Room & WarmCopy & Group & Catalog &
Message & Handle & (AfterArm & Eval) & Warm)].
- destruct(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval)as(T1 & C1 & K1).
exact(conj T1(conj C1(YIX post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed & fin & Warmed & WarmRun & FinFrame & Address & WarmTables & Before & TxWarm).
pose proof(Yn _ _ _ _ _ _ AtGate(Yn _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaN _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(Yiox input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & TxDone).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yag base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YioG dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables & AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:YIW done_ tail tx).
{ intros a H0.
pose proof(YzY done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a(memory done_ a)Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(YaLI done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(YaHF done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(YbR3 done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(YbHO done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm))as(T1 & C1 & K1);[| |exact Eval|].
+ change(YaR(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YzY tail bs tx msg fence first owns base Cover AfterTables).
+ exact(YaeP tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
+ split;[exact T1|split;[exact C1|]].
exact(YIX post gate ended tx Fit TxGate(YIX gate copied ended tx Fit TxCopied(YIX copied warmed ended tx Fit TxWarm
(YIX warmed done_ ended tx Fit TxDone(YIX done_ tail ended tx Fit TxTail(YIX tail end_arm ended tx Fit(Ycdb tail end_arm tx Frame)K1)))))).
Qed.
End Qc1M.

Module Qc1N.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Qa8g Qbeg Q4B QsF Qsw QrB QaA QbX Qas QcP Qage Qad Qae QG Qab QQ QN QT Qaf QJ Qag Qac Qaa.
Import Qblm QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66 QbzV.
Import Parameters.
Import QaoM QaMQ Qbwj Qsw QrB QaA QbX Qas QbM Qai QaE QaCC QdH QAE Qae Qad Qap QZ QcP Qa2 ProtectedGlobal Qah QU QG QQ Qab QN QT Qaf QJ Qac Qaa.
Import Qbln Qava QaOE QaCi QaQu QaVb.
Import words alignment.
Import extra.
Import panLang.
Import Ast.
Import SourceSemantics Parameters.
Import Qa8f QaoK QAg QsF QbT.

Import Qa8g QbNN QbGc QaO6 QYN Qayj Qawj Qarl QU9 Qb1 Qbq QfU Qjn QaA QcP QbC Qas Qa6 Qaz QbR Qaj Qau QY Qan Qai QaB QaW Qac Qab QN QT QJ Qaf QQ QG Qaa QU.
Import QbfU QayP QaE2 QaFg QaGa QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F QbzV.
Import QbTs Qaq Qap QH5 QZ QbTt QDw Qae Qsw Qava Qb5 Qbn QaJ9 QawZ Q4B.
Import QbYs Qa66 QbKq QaMQ QcuI Qa20 Qbph QaNT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Lemma YfQy {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
YcOB s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
Ydso s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros(gate & ended & Here & _ & Exit & Name & First & Warm & Guard & Cases).
exists gate,ended;refine(conj Here(conj Exit(conj Name(conj First(conj Warm(conj Guard _)))))).
destruct Cases as[L|(end_arm & key & stop & copied & last & At & _ & Tail & End & Addr & Al & Room & Group & Block & Catalog & Slot & Handle & Back & W)];[left;exact L|right].
exists end_arm,key,stop,copied,last.
refine(conj At(conj Tail(conj End(conj Addr(conj Al(conj Room(conj Group(conj Block(conj Catalog(conj Slot(conj Handle(conj Back _)))))))))))).
intro Normal;destruct(W Normal)as(warmed & fin & R & E & Fr & K & T & C & _).
exists warmed,fin;exact(conj R(conj E(conj Fr(conj K(conj T C))))).
Qed.
Theorem YiEI {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->YcOB s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
(YaR t bs tx msg fence first owns /\ Ynj t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ YIW s t tx.
Proof.
intros Cover M Copy.
split;[exact(YiEH s t rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns
Cover M(YfQy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Copy))|].
destruct Copy as(gate & ended & Here & TxGate & Exit & Name & First & Warm & Guard & Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
destruct Cases as[(Bad & _)|(end_arm & key & stop & copied & last & At & TxCopied & Tail & End & Addr & Align & Room & Group & Block & Catalog & _ & _ & Back & _)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(Yj8,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(YbM0 copied last rv(proj1 Mc)Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Warm as(hG & oG & fG & wG & _ & _ & _ & _ & TFG & FMG & MFG & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(YIX s gate t tx Fit TxGate(YIX gate copied t tx Fit TxCopied(YIX copied last t tx Fit(Yfgj copied last tx Memory)_))).
exact(Ycdb last t tx(eq_trans Exit End)).
Qed.
Theorem YjDy {F}(start h t:state 64 F)lower child bs pl rows n bo arr tx log buf cell directory floor
msg fence first rv owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->
YB QG.entry_call start(lower+1) ->
reached QG.entry_call start YjZ h ->lower<=clock h ->
YG child ->YD h child ->Ya h(strlit "msg")msg ->Yzg h ->
YaR h bs tx msg fence first owns ->
Ynj h bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(YjZ,h)=(Some(panSem.Return rv),t) ->
YaR t bs tx msg fence first owns /\
Ynj t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
YIW h t tx.
Proof.
intros Cover M B U P At Time Fr Ev Msg Snap Group Catalog Run.
assert(Reg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(YeIK start h t lower child bs tx msg fence first owns rv
M B U P At Time Fr Ev Msg Snap Reg Group Run).
- destruct(Ybhe start h t lower child msg rv YfDF cleanup_checks_catalog_pair
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof Group as(hp & old & fresh & warm & Ptr & _ & Hi & _ & _ & _ & MsgTop & FirstEnd & _).
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|intros a[In|Ha];[destruct(YaLI h bs tx msg fence first owns a 48 Group In ltac:(lia))as(Lo & Ne);exact(Words a Lo Ne)|]].
2:{ destruct(YaHF h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns a Cover Group Ha)as(Sc & Nm).
exact(Words a ltac:(lia)(Nm 48 ltac:(lia))). }
refine(YfAE h t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
Cover Mh Group Catalog Ptr Top Dom Byte(Keys _ ltac:(right;now left)) (Keys _ ltac:(right;right;now left)) (Keys _ ltac:(right;right;right;now left))_).
intros a Older Away;apply Words.
+ change(w2n hp<=scratchStart)in Hi;lia.
+ intro Eq;subst a;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc1N.

Module QbzW.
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

Import Qbm8.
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
Import QaeL QcP QbC Qabs QZp Qb7 Qem QaA QbX Qas Qo8 QLi QmN QCy Qa6 Qwf QbJ Qdy Qbt QaQ Qi9 QeM QcQ Qe4 Qbd Qan QbR Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbo QZ QbD QaW Qsw QaI.
Import Qrk.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Import QbCN QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QbzV QbYs QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66.

 

Import Qaq Qc1 QbKq Qc1L QcuI Qc1M Qc1N Qa20 QaNT.
 
Definition fresh_keep_h {F}(sys x:state 64 F)(tx:word 64):=
forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->YIW m x tx.
End QbzW.

Module QcuJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbep Qm8 Qb7 Qem QrB QbX Qas QaA QCt QbM Qa6 QqA QbR Qba QRY QMu QQg QRl QbH Qir Qdy QaZ Qbl QNI QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qsw QaI QY QalC Qdm Qbz QaWI.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import Qabs QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV.

 
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 YFr YkT)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;Yae true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qaq Qc1.
 
End QcuJ.

Module Qc1O.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbep Qm8 Qb7 Qem QrB QbX Qas QaA QCt QbM Qa6 QqA QbR Qba QRY QMu QQg QRl QbH Qir Qdy QaZ Qbl QNI QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qsw QaI QY QalC Qdm Qbz QaWI.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import Qabs QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV.

 
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 YFr YkT)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;Yae true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbpi QaNT Qad Qaq Qc1 QcuJ.
 
End Qc1O.

Module Qdw2.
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
Import Qn0 Qm8 QAp Qb7 Qem QbX Qas Qaby QI8 Qir Qc1 QuF Qe4 Qbdb Qbdc Qa0 Qan QbR QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau QqA Qa6 Qcp.
Import Qrk.
Import QsJ QchB Qb9p.
Import Qah Qba QY QchD QbSv Qu7 QdD Qcq QdR QaT QaD QeH Qbk QcD QaI QaO Qfj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (Yh guestFn_ext_code_of).
Local Abbreviation YxX := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]YkT).

Import Qbep QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs.

 

Import QchT QcXG Qbpi QaNT QsQ Qaq Qc1 QPq QfN QfW.
 
Lemma Yk1S {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
YSO s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. intros(hp & sg & rc & zn & A & B & (C & _) & E);exists hp,sg,rc,zn;exact(conj A(conj B(conj C E))). Qed.
Theorem YkRf input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y6h sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last tx log buf directory floor,
(w2n log+YH<=w2n tx /\ FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
(forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p /\Yj ready tx(record_offset spec)=Word p /\ Yd5 ready p /\Yaj ready p 24(n2w 0)) /\
FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,YA tx 72 a \/journal_header m tx a ->memory ready a=memory m a) /\
reached body sys YkT ready /\
evaluate(YkT,ready)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last /\clock fin=clock last /\
lower<=clock ready /\w2n YF<=w2n bs /\Yah bs tx /\w2n arr+128<=floor /\
w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
YaV ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YSO ready bs pl rows n bo arr tx log buf cell directory floor /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,Ya sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YkRK start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid & tx & log & buf & directory & floor & JournalName & Mid & Fresh & Rest & Time &
Prior & ArrFloor & Early & Al & BufFit & Group & Catalog & BufferName).
change(evaluate(YxX,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys YxX mid)in Mid.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target & Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in *;rewrite(Yhv _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7Y input ctxt s0 k sys target D At Origin)as(owner & Bs & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as <-.
destruct(Y4T start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n YF)by(vm_compute;discriminate);lia).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Mid Rest)
as(vs & pc & ls & rt & ev & post & last & Args & Look & Visit & Call & Next & Tail & Frame & Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in * end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(YoV input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(YuZ input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_ & _ & _ & h & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YRh true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(Ya4w start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(TgtB:w2n target+8<=w2n bs)by lia.
pose proof Group as(hM & oM & fM & HM & _ & HighM & _ & TxM & _).
assert(FitM:w2n tx+72<dimword 64)by(pose proof(w2n_lt hM);lia).
assert(Observed:
(YaV post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YSO post bs pl rows n bo arr tx log buf cell directory floor) /\
(memory post target=memory sys target /\forall a,YA tx 72 a \/journal_header mid tx a ->memory post a=memory mid a)).
{ refine(YgwI bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target /\forall a,YA tx 72 a \/journal_header mid tx a ->memory st a=memory mid a)D Out
(Yn _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame_pair bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P
(fun x y Keep Seen=>conj(eq_trans(Keep target(or_introl(conj TargetLow TgtB)))(proj1 Seen))(fun a H=>match H with or_introl In=>eq_trans(Keep a(or_intror(or_introl In)))(proj2 Seen a H) |or_intror Ha=>eq_trans(Keep a(or_intror(or_intror(Yanc x mid tx a FitM(fun b B=>proj2 Seen b(or_introl B))Ha))))(proj2 Seen a H)end)) (conj FreshWord(fun a _=>eq_refl))_ Call PostTime).
intros u finish res AtWitness(Tables & _)WTime Witness Seen.
pose proof Tables as(hp & os & fs & Hp & _ & High & BsFit & TxFit & BsG & _).
split;[exact(eq_trans(Ybaf input ctxt s0 k sys u finish hp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)(proj1 Seen))|].
intros a0 H0;rewrite <-(proj2 Seen a0 H0).
pose proof(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Visit AtWitness))as WOut.
destruct H0 as[In|Ha];[|exact(YfjE input ctxt s0 k out u finish lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)res D Out WOut Tables ltac:(lia)U P Witness WTime a0
(Yanc u mid tx a0 FitM(fun b B=>proj2 Seen b(or_introl B))Ha))].
destruct(YDr input ctxt s0 k out _ u D Out WOut)as(bs' & nib0 & Bs' & Nib0 & Nfit).
rewrite BsG in Bs';injection Bs' as <-.
pose proof(Yn _ _ _ _ _ _ Out WOut)as WRoot.
destruct In as[InL InH].
apply(YjH u finish a0 res(YN _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u finish hp nib0 a0 lower res D WRoot Hp High ltac:(lia)Nib0 ltac:(lia)ltac:(lia)U P Witness WTime). }
destruct Observed as(Done & SeenPost & TxPost).
assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(Yduy ent post _(proj1 Mm)Call).
exact(YcRp sys mid(YN _ _(proj1 M)_ _ At)Fresh). }
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ pose proof At as Root;change(reached QG.entry_call start(YRh true)sys)in Root.
rewrite checked_transaction_fresh_prefix in Root;eapply reached_child;[exact Root|apply seq_left_run]. }
pose proof Group as(groupHeap & groupOld & groupFresh & _ & _ & _ & GroupOrder & _ & _ & TxName & _).
destruct(YMe start sys mid M Base FreshSite Fresh)as(tx0 & stop & _ & Begin & Tname & _ & _ & _ & Rows0).
rewrite TxName in Tname;injection Tname as <-.
destruct(YdAY start sys mid M Base FreshSite Fresh)
as(key0 & tx0 & endp & log0 & outer0 & _ & _ & _ & _ & LogOrder & _ & _ & (Tname & _ & _ & _ & _ & _ & J0 & Cap0 & _) & _).
rewrite TxName in Tname;injection Tname as <-.
destruct journal_globals_fixed as[(_ & Fixed)_].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(Yao _ _ Fixed(_,sys)(YN _ _(proj1 M)_ _ At)
(eq_refl:keeps_key(strlit "journal")Ydm Qc1.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as <-.
exists ready,last,tx,log,buf,directory,floor.
split.
{ split;[exact LogOrder|].
split.
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(Ybrn ent post _(strlit "journal") (proj1 Mm)Call ltac:(cbn;tauto)).
exact Jmid. }
split.
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w YbC))).
rewrite(Ybrn ent post _(strlit "journal_cap") (proj1 Mm)Call ltac:(cbn;tauto));exact Cap0. }
split;[|exact Zero].
exact(YduK bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev _ stop D Out(Yn _ _ _ _ _ _ Site Visit)
(YGX bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl
(conj Group(Yk1S mid bs pl rows n bo arr tx log buf cell directory floor Catalog)))
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P ltac:(lia)ltac:(rewrite Begin;lia)
(YbNz mid ent tx _ stop tx_rows eq_refl Rows0)Call PostTime). }
split;[exact JournalName|];
split;[intros m Fm a0 In;rewrite Fresh in Fm;injection Fm as <-;exact(TxPost a0 In)|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YF<=w2n bs)by lia.
assert(Order:Yah bs tx)by(unfold Yah;lia).
destruct(active_catalog_at_frame_pair bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables & Final).
split;[exact T|].
split;[exact Front|].
split;[exact Order|].
split;[exact ArrFloor|].
split;[exact Early|].
split;[exact Al|].
split;[exact BufFit|].
split;[exact Tables|split;[exact Final|split]].
- constructor;assumption.
- exists target;exact(conj Origin(conj Lo(conj Near SeenPost))).
Qed.
End Qdw2.

Module QcuK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbep Qm8 Qb7 Qem QrB QbX Qas QaA QCt QbM Qa6 QqA QbR Qba QRY QMu QQg QRl QbH Qir Qdy QaZ Qbl QNI QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qsw QaI QY QalC Qdm Qbz QaWI.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import Qabs QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV.

 
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 YFr YkT)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;Yae true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qbpi QaNT Qad Qc1 QcuJ.
 
Import QbXl QaD QsJ QcD QaT QaO QaE1 QZ Qaq Qdw2.
Local Example system_constructor_rollback_globals_h:
forallb(fun k=>tail_key_check k 6 YFr YkT)
[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdS3 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y6h sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
(exists address,w2n tx+72<=w2n address /\w2n log+YH<=w2n tx /\
FLOOKUP(globals wrapper)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals wrapper)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals wrapper)(strlit "journal_cap")=Some(ValWord(n2w YbC)) /\
Yj wrapper tx 32=Word address /\Yaj wrapper address 24(n2w 0) /\
forall off,List.In off[16;24;48;64] ->exists p,Yj wrapper tx off=Word p /\Yd5 wrapper p) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,YA tx 72 a \/journal_header m tx a ->memory wrapper a=memory m a) /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys Yg0 wrapper /\
evaluate(Yg0,wrapper)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last /\clock fin=clock last /\
lower<=clock wrapper /\Ya wrapper(strlit "m")msg /\
w2n YF<=w2n bs /\Yah bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
YaV wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcR wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
Ynj wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj wrapper msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,Ya sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
Yj wrapper msg 24=Word target /\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkRf input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(ready & extlast & tx & log & buf & directory & floor & (LogOrder & Journal & Cap & Headers & Zero) & JournalName & TxReady & Ready & Ext & Exit & Cl & _ &
Front & KeyOrder & Floor & ArrBuf & Align & BufFit & Group & Catalog & Builder & target & Origin & TargetLow & TargetNear & TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(YafW YFr YkT Yg0 ready extlast rv
returning_system_constructor_path Ext)as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(Yd3 _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & _).
assert(FitR:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(HdHp:forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n hp).
{ intros m Fm a0 Ha.
destruct(YcSA ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a0 Group
(Yanc ready m tx a0 FitR(fun b B=>TxReady m Fm b(or_introl B))Ha))as(hp1 & Hp1 & _ & Hi1).
unfold Qad.Yo in Ptr,Hp1;rewrite Ptr in Hp1;injection Hp1 as <-;exact Hi1. }
destruct(Y05 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(YaeF start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(Yada input ctxt s0 k wrapper msg lower D Full U P Time Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbN _ _ _ _ From).
pose proof(QNI.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;Yae true] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals_keys5 as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
pose proof(Yfjd ready hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp)Catalog Ptr(N.le_refl _))as Before.
destruct(Yba6 ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
(w2n hp)Mr Group Before Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup & WCatalog).
pose proof(YaHT ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next
Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))
P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YasZ _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M)At W)as(parent & Self & Path).
pose proof(YaED sys parent(proj1 Ms)Self)as <-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(Yre _ _ _ _(strlit "target")_ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(Ybad start wrapper msg target lower M Base Full U P Time Name Target)as Address.
assert(Js:forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals_h as Checks;rewrite List.forallb_forall in Checks.
exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(Checks key In)Route). }
assert(Empty:forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p /\Yj wrapper tx(record_offset spec)=Word p /\Yd5 wrapper p /\Yaj wrapper p 24(n2w 0)).
{ intros i spec Ix Nr Nc;destruct(Headers i spec Ix Nr Nc)as(p & Pos & Slot & Root & Count).
pose proof(List.nth_error_In _ _ Ix)as Mem.
destruct(YbTo ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp spec p Group Ptr Mem Slot)as(_ & Limit).
assert(KeepField:forall off,off+8<=88 ->Yj wrapper p off=Yj ready p off).
{ intros off H;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists p;split;[exact Pos|split].
- unfold Yj in *;rewrite Keep;[exact Slot|pose proof(YLM spec Mem);rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- split;[unfold Yd5 in *;rewrite KeepField by lia;exact Root|split].
+ rewrite Dom;exact(proj1 Count).
+ rewrite KeepField by lia;exact(proj2 Count). }
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split.
{ destruct(Empty 3%nat(Build_record_table 32 20 24 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(address & Pos & Slot & _ & Count).
exists address;refine(conj Pos(conj LogOrder(conj _(conj _(conj _(conj Slot(conj Count _))))))).
- rewrite Js by(cbn;tauto);exact Zero.
- rewrite Js by(cbn;tauto);exact Journal.
- rewrite Js by(cbn;tauto);exact Cap.
- intros off[<-|[<-|[<-|[<-|[]]]]].
+ destruct(Empty 1%nat(Build_record_table 16 20 24 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 2%nat(Build_record_table 24 52 56 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 5%nat(Build_record_table 48 32 32 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 7%nat(Build_record_table 64 52 56 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1). }
split;[exact JournalName|];
split;[intros m Fm a0 H0;rewrite Keep;[exact(TxReady m Fm a0 H0)|];destruct H0 as[In|Ha];[destruct In;lia|exact(HdHp m Fm a0 Ha)]|].
split;[intros m Fm a0 Ha;pose proof(HdHp m Fm a0 Ha);lia|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End QcuK.

Module Qbil.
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
Import Qbt QEM QtI Ql8 Qi9 Qdv Qnc Qsi QzB QZp QiH Qf0 QaZ QaM QaB Qfe Qam Qbl Qad Qbo QbM QjN QaW QaQ QcE QOW QY QNI QU Qab QZ Qaw Qae QQ QG QN QT QJ Qaf Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QaBj QsJ Qah.

Example wrapper_catalog_globals_keys8:
forallb(fun k=>forallb(Qah.entry_ok k YbH9)(functions guestAst))
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;Yae true;journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem YeNv {F}(s t:state 64 F)msg ptr packet:
code s=Yi ->Ya s(strlit "msg")msg ->Yra s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame post last stop,
reached Ybe s Ycl en /\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\
reached Ybe s Yku post /\Yl post=Yl mid /\
Ya post(strlit "out")packet /\evaluate(Yku,post)=(Some(panSem.Return(ValWord packet)),last) /\
Yl t=Yl last /\Ya en(strlit "msg")msg /\w2n msg+176<=w2n packet /\
table_heap_frame s en packet stop /\w2n packet+96<=w2n stop /\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;Yae true;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(YgP _ _ _ _(proj1 Ytt)_ _ _ _ _(reached_root Ybe s)Run)
as(route & last & Path & Visit & Slots & E).
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route YqV Yjo s YdI route)in Steps.
destruct(YPy s route YdI msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & out & Out & Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(YaKp(strlit "out")YdI ltac:(vm_compute;reflexivity)route last _ out Out E). }
injection Ret as <-.
destruct(YcZ3 route last packet msg(YN _ _ C _ _ Visit)Out Arg
(YblK route last msg ptr _ Arg Read Low E)E)
as(en & mid & frame & post & Enter & Body & EnFrame & Message & At & Frame & Bind & Results).
destruct(Yjy _ _ _ _ _ Path _ _ E)as(z & Full & Final);rewrite Run in Full;injection Full as <-.
destruct(YCf s t(ValWord packet)C Run)as(base & V & Heap & _);injection V as <-.
destruct Region as(hp & fp & sp & Arena & Ordered & Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold Yo in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(YOo s route YdI packet fp sp C Arena Ordered Steps)as(Ptrs & Order & Span & Keep).
set(stop:=Yaa packet(n2w 96))in *.
pose proof(Yn _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:Yo en stop)
by(change(Yo(Yl en)stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)
by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;Yae true;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals_keys8 as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yl en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(YBn key(Reflected key In)s route YdI packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(YbN _ _ _ _ Full).
- exact(QNI.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(Yl en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(Yn _ _ _ _ _ _ Visit At)
(conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End Qbil.

Module QcuL.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaBj QatL Qf0 QaZ QaQ Qbt Qi9 Qas Qbo QcP QbC Qage QaA QrB Qsw QDw QbM QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.

Import QaeL QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc.

 

Import QalP Qaq QZ.

 
Import Qbil Q7u QsJ.
 
Theorem YeNu {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->Yra s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
YaR s bs tx msg fence first owns ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YLk s tx log address ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
YLk en tx log address /\
reached Ybe s Ycl en /\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg /\table_heap_frame s en packet stop /\w2n packet+96<=w2n stop /\
YaR en bs tx msg fence first(Yag owns packet stop) /\
Ynj en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(YaR mid bs tx msg fence first(Yag owns packet stop) ->
Ynj mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaR t bs tx msg fence first(Yag owns packet stop) /\
Ynj t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YA tx 72 a ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(YeNv s t msg ptr packet(proj1 M)Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room
& Layout & Span96 & Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(YnF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(Yba6 s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(YaKa s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YbYm s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Span96|split;[exact Reservation|split;[exact Retained|]]]]]]].
split;cycle 1.
{ intros a(Lo & Hi).
pose proof Tables as(h0 & os0 & fs0 & ws0 & H0 & _ & _ & _ & TxF & FM & MF & _).
change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros i I E;subst a;rewrite Yq in Hi,Lo by(pose proof(w2n_lt stop);lia);lia. }
rewrite(YafY post last packet a(ValWord packet)(YN _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yl post)a=memory(Yl mid)a);now rewrite Post. }
intros Mt Mc.
assert(Pt:YaR post bs tx msg fence first(Yag owns packet stop)).
{ change(YaR(Yl post)bs tx msg fence first(Yag owns packet stop));rewrite Post;exact Mt. }
pose proof(YaeP mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(Yhr8 post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yag owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia)
(path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt & Lc).
split.
- change(YaR(Yl t)bs tx msg fence first(Yag owns packet stop));rewrite Final;exact Lt.
- exact(YaeP last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End QcuL.

Module Qb3S.
Import QlT.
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
Import Qaq.
Import QaeL QcP QbC Qabs QZp Qb7 Qem QaA QbX Qas Qo8 QLi QmN QCy Qa6 Qwf QbJ Qdy Qbt QaQ Qi9 QeM QcQ Qe4 Qbd Qan QbR Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbo QZ QbD QaW Qsw QaI.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import QbaR QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28.

 

Import QcuJ Qc1 Qbo Qad.

 
Import Qc1O QaNT.
 
Import QcuK QcuL Q7u QsJ QaD.
Theorem Ye12 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y6h sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,YLk process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,YA tx 72 a \/journal_header m tx a ->memory process a=memory m a) /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys Ybe wrapper /\
evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybe wrapper Ycl process /\
evaluate(Ycl,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys YeX before /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned /\Yl fin=Yl last /\clock fin=clock last /\
lower<=clock mid /\
Ybx process msg /\Ya before(strlit "out")packet /\Ya process(strlit "msg")msg /\Yg4 process msg te /\
Yah bs tx /\w2n YF<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
YaV process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcR process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YfK process msg bs /\
Ynj process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,Ya sys(strlit "target")target /\Yj process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaR process bs tx msg fence first owns /\
(YaR mid bs tx msg fence first owns ->
Ynj mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaR returned bs tx msg fence first owns /\
Ynj returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YA tx 72 a ->memory returned a=memory mid a) /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YdS3 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & (address & AddrFit & LogFit & FZero & FJ & FCap & FSlot & FLeaf & FRoots) & JournalName & TxW & HdMsg &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
pose proof(YeAM input ctxt s0 k call msg lower D Full U P Time Msg)as WarmCall.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(Y6O input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(Yage input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeE _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(Ye4 val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YeNu wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm
(YaeP call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)
(conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)
as(process & mid & frame & top & Preserved & Process & Body & Name & Prefix & Span96 & Reservation & Pc & Finish & TxKeep).
pose proof(Y3n wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
assert(TxProcess:forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,YA tx 72 a \/journal_header m tx a ->memory process a=memory m a).
{ intros m Fm a0 In.
pose proof G as(h0 & old0 & fresh0 & Ptr0 & _ & _ & _ & TxFit0 & _).
pose proof(table_heap_before _ _ _ _ Prefix)as Pw.
assert(h0=packet)by(unfold Qad.Yo in Ptr0,Pw;change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Pw;rewrite Ptr0 in Pw;now injection Pw);subst h0.
pose proof Warm as(hW & oW & fW & wW & HW & _ & _ & _ & _ & _ & MF & FH & _).
assert(hW=packet)by(unfold Qad.Yo in Ptr0,HW;rewrite Ptr0 in HW;now injection HW);subst hW.
assert(Low0:w2n a0+8<=w2n packet)by(destruct In as[In|Ha];[destruct In;lia|pose proof(HdMsg m Fm a0 Ha);lia]).
rewrite(table_older_words _ _ _ _ Prefix a0 Low0).
exact(TxW m Fm a0 In). }
pose proof(YBJ wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YNe wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(YYP wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yaj process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yj in *;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yj process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yj in *;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:Yg4 process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in *;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaB panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaN _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
split;[exact TxProcess|split;[exact HdMsg|]].
assert(ExitFrame:Yl fin=Yl last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|split].
{ refine(YqU wrapper process msg ltac:(pose proof(w2n_lt packet);lia)_ WarmCall).
destruct Prefix as[_ _ _ _ _ _ _ _ KeepPrefix];intros a[Lw Hw];apply KeepPrefix;lia. }
assert(TargetData:exists target,Ya sys(strlit "target")target /\Yj process msg 24=Word target /\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation(conj Finish(conj TxKeep(conj Fit Span96))))))))))))))))))))).
Qed.
End Qb3S.

Module Qa29.

Import Qa9s.
Import Qa1P.
Import Qalr.
Import QaA.
Import Qafu.
Import QbA.
Import Qmc.
Import Qj4.
Import Qau.
Import QA5.
Import Qe4.
Import QjN.
Import Qkj.
Import Qbo Qae QZ.
Import Qad.
Import QOk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaF QaJ QaC QbN QaX Qf2 QcJ Qgk Qa7 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat Qav Qa8 Qc2.
Import Ql8 Qjm.
Import Qhj QZx QqR QaP.
Import QZJ Qam Qag Qcv.
Import Qbt QyS Qe7 Qaa QaM QQ QaQ QJ Qfe.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Import QBH QbF QcE.
Import QbD Qap.
Import QcQ QDD Qde QiH Qaf Qfc QdE Qaa Qaj Qai QbG QaQ QfD Qjm Qft Qac.
Import Parameters SourceSemantics.
Local Opaque Yi guestAst evaluate.
Import QmN Qre QtI QmU QaZ Qdb QY.
Import QbX QgJ QMu Qa2 Qab.
Import QaDL.
Local Opaque evaluate Yi.
Local Opaque Ybe YdI Yku evaluate Yi guestAst.
Local Opaque Yi guestAst evaluate.

 
Definition Y1A:=map strlit["bs";"ts";"heap_ptr";"bal_accounts";"bal_idx_accts";"bal_idx_stor";"journal_n";"journal";"journal_cap"].

Example opening_catalog_names_kept_jstor:forallb opening_group_key Y1A=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YdNz input ctxt s0 k lower s t frame msg hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached Ycl s Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
lower<=clock last /\Yl t=Yl last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame /\Ya after(strlit "msg")msg) /\opened_child_layout after frame /\Ylw after frame /\
Yj after frame 112=panSem.Word msg /\(forall a,w2n a<scratchStart ->memory after a=memory s a) /\table_heap_frame s after hp hp /\(forall key,List.In key Y1A ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\((forall i,i=152 \/ i=160 ->exists tab,Yj s msg i=Word tab /\w2n tab+88<=scratchStart) ->Yc8 after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized H Al Hi Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YgP _ _ _ _ process_open_site _ _ _ _ _(reached_root Ycl s)Run)as(b & z & Path & At & _ & E).
destruct(YrI _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(Yjy _ _ _ _ _ Path _ _ E)as(post2 & Same2 & Frame2);rewrite Run in Same2;injection Same2 as <-.
destruct(YeE _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec & ReturnFrame & ReturnClock).
pose proof(Yn _ _ _ _ _ _ Site At)as Root;pose proof(YN _ _ C _ _ Root)as Cb;pose proof(Yai _ _ _ _ _ _ _ _ _ Cb Y8j L)as ->.
destruct(Ye4 v(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YauT 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(YYy _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfI ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(YbCT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YBe _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Y1z input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet & Layout).
destruct(Yb67 s b msg Path Msg)as(Bm & Mem).
destruct(Y3W input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg Bm Sized)as(Link & Heap).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in *.
pose proof(Yn _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(YX9 e mid _ Body)as Spent.
pose proof(Y3X start e(lower+1)M(Yad _ _ _ D)Prior Saved AtOpen ltac:(unfold after in Tm;cbn[set_var set_locals clock]in Tm;lia))as Arena.
destruct(YFR e mid _(path_mapped _ _ _ _ M AtOpen)Arena Body Logic.I)as(h & fp & sp & (_ & _ & S) & _ & _ & Lo & Bound & ScratchHi & _).
pose proof(proj1(YamZ e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in ScratchHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y7p _ _ _ _ _ Path)as Steps;change(follows_route[seq_second;seq_second;declaration_tail;declaration_tail]Ycl s YnZ b)in Steps.
assert(Keys:forall key,List.In key Y1A ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_catalog_names_kept_jstor as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(YbD key _(Ybw key 10)YfI Open(set_locals ls(dec_clock b))mid _ Cb Body).
exact(YGQ _ _ _ _ _ _ _(YN _ _ C _ _ Site)Prefix Steps). }
assert(Name:Ya after(strlit "msg")msg)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact Tl|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[|]]]]]]]]]].
{ intros a Low;change(memory mid a=memory s a);rewrite Heap by exact Low;rewrite Mem;reflexivity. }
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold Yo;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite <-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply(f_equal(fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact Fr|split;[exact Keys|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold Y8;rewrite Mem;unfold Yj in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yj b msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Addr).
exact(Ya6K input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab Sized Bm Slot Tabs).
Qed.

Lemma YhwD input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->Yg4 s msg te ->
YaV s bs pl rows n bo arr tx log builder ->
evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached Ycl s Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(Ya after(strlit "child")frame /\Ya after(strlit "msg")msg) /\opened_child_layout after frame /\Ylw after frame /\
Yj after frame 112=panSem.Word msg /\Yg4 after msg te /\YaV after bs pl rows n bo arr tx log builder /\exists hp,table_heap_frame s after hp hp /\(forall key,List.In key Y1A ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,YcR s bs pl rows n bo arr tx log builder msg fence first ->Yc8 after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time.
pose proof G as(hp & old & fresh & H & Al & Hi & _).
destruct(YdNz input ctxt s0 k lower s t frame msg hp D Prior Saved Site Msg(proj1 Fields)H Al Hi Run Time)
as(after & last & At & Ev & Cut & Exit & Cur & Names & Layout & Packet & Link & Keep & Fr & Keys & Handles).
assert(Env:Yg4 after msg te).
{ destruct Fields as(Sized & OrderEnv & Cell & Zero);split;[exact Sized|split;[exact OrderEnv|]].
split;unfold Yj;rewrite Keep;[exact Cell|rewrite Yq by(unfold scratchStart in Sized;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite Yq by(pose proof(w2n_lt msg);lia);lia]. }
exists after,last;split;[exact At|split;[exact Ev|split;[exact Exit|split;[exact Cur|split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
split;[exact(Y3n s after bs pl rows n bo arr tx log builder hp hp G Fr)|].
exists hp;split;[exact Fr|split;[exact Keys|intros fence first Warm;apply Handles;exact(Yb3J s bs tx msg fence first _ Warm)]].
Qed.
End Qa29.

Module QcjP.
Import Base Classical.
Import words.
Import finite_map.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaDL Qem Q4B QbhQ QcP Qage QbX Qas QrB Qsw QaI QZ QaA Qad Qbo Qkj Qfc Qre QdE QmN Qft QaQ QCy QbM Qai QaB Qac QU QY Qaj QN QT QJ Qaf QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa0X QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QbzV QbYs QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66.

 

Import Qa29 Q7u QsJ.
 
Theorem YeTt input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->Yg4 s msg te ->
YaR s bs tx msg fence first owns ->
YfK s msg bs ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
YLk s tx log address ->
evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
YLk after tx log address /\
reached Ycl s Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame /\Ya after(strlit "msg")msg /\
opened_child_layout after frame /\Ylw after frame /\Yj after frame 112=panSem.Word msg /\
Yg4 after msg te /\Yc8 after frame msg /\YfK after msg bs /\
YaV after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaR after bs tx msg fence first owns /\
Ynj after bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(Yaj s msg 152 first ->Yaj after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Old Run Time.
pose proof(YnF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(YzY s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YhwD input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)D U P Site Name Empty Group Run Time)
as(after & last & At & Body & Exit & Cur & (Child & Message) & Layout & Packet & Field & Env & Active & hp & Frame & Keys & Handles).
pose proof(YNe s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(YYP s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(Yae false)=FLOOKUP(globals s)(Yae false))
by(apply Keys;cbn;tauto).
assert(IndexS:FLOOKUP(globals after)(Yae true)=FLOOKUP(globals s)(Yae true))
by(apply Keys;cbn;tauto).
pose proof(YeOe s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover Ms Tables Catalog Frame Account Index IndexS)as Owned.
destruct Frame as[Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:Yaj s msg 152 first ->Yaj after msg 152 first).
{ intros[MappedSlot W];split;[now rewrite Domain|].
unfold Yj in *;rewrite Keep;[exact W|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter & Final).
assert(MessageFields:forall i,i<=168 ->Yj after msg i=Yj s msg i).
{ intros i Offset;unfold Yj;apply Keep.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
assert(Kept:YLk after tx log address).
{ apply(YbYm s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp address Group Hp Domain Keep);[|exact Old].
intros key I;apply Keys;cbn in I|-*;tauto. }
exists after,last;split;[exact Kept|];split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm)
(conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.
Theorem YeTu input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached QG.entry_call start Ycl s ->Ya s(strlit "msg")msg ->Yg4 s msg te ->
YaR s bs tx msg fence first owns ->
YfK s msg bs ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
YLk s tx log address ->
evaluate(Ycl,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
YLk after tx log address /\
reached Ycl s Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame /\Ya after(strlit "msg")msg /\
opened_child_layout after frame /\Ylw after frame /\Yj after frame 112=panSem.Word msg /\
Yg4 after msg te /\Yc8 after frame msg /\YfK after msg bs /\
YaV after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaR after bs tx msg fence first owns /\
Ynj after bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(Yaj s msg 152 first ->Yaj after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Old Run Time.
destruct(YeTt input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address
D U P Cover Site Name Empty Tables Recipient Catalog Old Run Time)as(after & last & Kept & At & E & Exit & Cur & Child & Msg & Layout & Packet & Slot & Env & Handle & Inputs & Group & Warm & Scans & Leaf & Fields & Keep).
exists after,last;split;[exact Kept|];split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp & os & fs & ws & _ & _ & _ & L & R & Fence & _);split;[intros a Bound;apply Keep;lia|exact Keep].
Qed.
End QcjP.

Module Q6h.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem.
Import QFx QW8 QbhQ QcP QbM Qsw QaA QbX Qas Qage QaE Qbo Qad Qft QaQ QNI Qag Qaa Qac Qbl QN QT QJ Qaf QQ QG.
Open Scope N_scope.
Local Opaque evaluate.

Import QbfV Qava QaOE QaCi QaQu QaVb.
Import QeH Qah QG QbR Qaa QJ.
 
Theorem YgFZ {F}(after finish final:state 64 F)child
bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YAL false after finish final(ValWord child) ->
YD finish child ->mapped finish ->memaddrs finish=memaddrs after ->be finish=be after ->
YaR finish bs tx msg fence first owns ->
Ynj finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
exists launch,reached Yax after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),final) /\
YD launch child /\
YaR launch bs tx msg fence first owns /\
Ynj launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\memory launch=memory finish /\globals launch=globals finish.
Proof.
intros Cover(launch & At & Data & Run)Child M Domain Byte Tables Catalog.
pose proof(f_equal fst Data:memory launch=memory finish)as Mem.
pose proof(f_equal snd Data:globals launch=globals finish)as Names.
assert(Dom:memaddrs launch=memaddrs finish)by(rewrite(YbN _ _ _ _ At);symmetry;exact Domain).
assert(Order:be launch=be finish)by(rewrite(QNI.reached_byte_order _ _ _ _ At);symmetry;exact Byte).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Top:Yo launch hp)by(unfold Yo;now rewrite Names).
assert(Frame:table_heap_frame finish launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
intros;now rewrite Mem. }
destruct(YeOf finish launch hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Tables Catalog Frame
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Names)
(f_equal(fun g=>FLOOKUP g(Yae false))Names)
(f_equal(fun g=>FLOOKUP g(Yae true))Names))as(Warm & Before).
exists launch;split;[exact At|split;[exact Run|split;[unfold YD;now rewrite Names|]]].
exact(conj Warm(conj Before(conj Mem Names))).
Qed.

Lemma YQs {F}(start out x y:state 64 F)p q:
code start=Yi ->reached QG.entry_call start Yaq out ->reached Yaq out p x ->reached Yaq out q y ->
FLOOKUP(globals x)(strlit "journal")=FLOOKUP(globals y)(strlit "journal") /\FLOOKUP(globals x)(strlit "journal_cap")=FLOOKUP(globals y)(strlit "journal_cap").
Proof.
intros C Out X Y;pose proof(YN _ _ C _ _ Out)as Co.
destruct journal_globals_fixed as[(_ & CJ)(_ & CC)].
split.
- rewrite(proj2(Yam _ _ CJ Yaq out _ x Co ltac:(vm_compute;reflexivity)X)).
rewrite(proj2(Yam _ _ CJ Yaq out _ y Co ltac:(vm_compute;reflexivity)Y));reflexivity.
- rewrite(proj2(Yam _ _ CC Yaq out _ x Co ltac:(vm_compute;reflexivity)X)).
rewrite(proj2(Yam _ _ CC Yaq out _ y Co ltac:(vm_compute;reflexivity)Y));reflexivity.
Qed.
End Q6h.

Module QcID.
Import QcjO.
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
Local Opaque evaluate Yi guestAst.

Import Qbm8.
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
Import QaeL QcP QbC Qabs QZp Qb7 Qem QaA QbX Qas Qo8 QLi QmN QCy Qa6 Qwf QbJ Qdy Qbt QaQ Qi9 QeM QcQ Qe4 Qbd Qan QbR Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbo QZ QbD QaW Qsw QaI.
Import Qrk.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Import QbCN QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QbzV QbYs QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66.

 

Import Qaq Qc1 QbKq Qc1L QcuI Qc1M Qc1N Qa20 QaNT.
 
Definition fresh_keep_h {F}(sys x:state 64 F)(tx:word 64):=
forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->YIW m x tx.
Import Qb3S QcjP Q6h QaaO Qn0 QaB Qbl Q7u QsJ QaD QbR.
Theorem YgFB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(Publish:word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->word 64 ->word 64 ->state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y6h sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
(exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,YLk process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
fresh_keep_h sys process tx /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys Ybe wrapper /\
evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybe wrapper Ycl process /\
evaluate(Ycl,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys YeX before /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned /\Yl fin=Yl last /\clock fin=clock last /\
lower<=clock mid /\
Ybx process msg /\Ya before(strlit "out")packet /\Ya process(strlit "msg")msg /\Yg4 process msg te /\
Yah bs tx /\w2n YF<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
YaV process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcR process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YfK process msg bs /\
Ynj process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,Ya sys(strlit "target")target /\Yj process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaR process bs tx msg fence first owns /\
Publish tx log buf directory msg fence first floor packet stop mid returned) ->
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
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(exists mid returned,Yl mid=Yl tailfin /\Yl before=Yl returned /\Publish tx log buf directory msg fence first floor packet stop mid returned) /\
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
intros D start Out Site U P Cut Run S CellFit ProcessData.
assert(FreshRun:exists m,evaluate(Qc1.fresh_tx_call,sys)=(None,m)).
{ pose proof Run as R0;change(evaluate(YRh true,sys)=(Some(panSem.Return rv),fin))in R0;rewrite checked_transaction_fresh_prefix in R0.
destruct(YaB Qc1.fresh_tx_call _ _ _ _ eq_refl R0)as(m & Fm & _);exists m;exact Fm. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& (address & PFields) & JournalName & TxP & HdMsg & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & WarmProcess & Result & Name & Empty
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
destruct(YeTu input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns address
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C PFields Process Time)
as(after & tailfin & AFields & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock & BelowMsg).
assert(TxAfter:fresh_keep_h sys after tx).
{ intros m Fm a H0;rewrite BelowMsg;[exact(TxP m Fm a H0)|].
destruct H0 as[In|Ha];[pose proof Warm as(h0 & o0 & f0 & w0 & _ & _ & _ & _ & TF0 & FM0 & _);destruct In;lia|exact(HdMsg m Fm a Ha)]. }
pose proof G as(hG & oG & fG & HG & _ & _ & _ & TxG & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hG);lia).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:Yj after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(TargetBounds:sourceBase<=w2n target /\w2n target+24<=w2n bs).
{ destruct Recipient as(ptr & Low & High & To & _);rewrite TargetAtChild in To;injection To as <-;auto. }
pose proof AFields as(_ & _ & AZ & AJ & AC & _).
assert(WarmA:Ybx after msg).
{ change(w2n msg+176<=w2n(theWord(Yj after msg 152)) /\w2n(theWord(Yj after msg 152))+88<=w2n(theWord(Yj after msg 160))).
rewrite !MessageFields by lia;exact WarmProcess. }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop,address;split;[exact AFields|];split;[exact TxAfter|];split;[exact Msg|];split;[exact WarmA|split;[exact JournalName|]].
split;[exact(Yn _ _ _ _ _ _ Body TailAt)|split;[exact Tail|split;[exact Before|split;[exact Result|]]]].
split;[exact Remain|split;[exact Exit|split;[exact Cl|]]].
split;[exact Target|split;[exact(proj1 TargetBounds)|split;[exact(proj2 TargetBounds)|split;[exact TargetAtChild|]]]].
split;[now rewrite BeforeBlock by(pose proof(proj2 TargetBounds);lia)|split;[exact Builder|]].
split.
{ exists mid,returned;exact(conj MidFrame(conj WrapperFrame Results)). }
destruct(Ylt5 after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)
as[Skip|(raised & dispatch & ended & val & finish & (Dispatch & Eval & End & Journal & Ev & Field & Recipients & W & Group & Gr & Catalog & FirstDispatch & FinishChild & JournalStable & (depth & Prep & Depth & DepthData & DepthDispatch & DispatchFrame)) & RaisedReturn)].
{ left;split;[exact Skip|split;[exact Ga|split;[exact Ca|]]].
destruct(YgFZ after after tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Skip(proj1(proj2 Layout))Ma eq_refl eq_refl Wa Ca)
as(launch & AtLaunch & LaunchRun & ActiveChild & Tables & Bound & Memory & LNames).
assert(Fields:dispatch_startup_fields after after child msg).
{ destruct Recipient as(ptr & _ & _ & To & _ & CodeAt & Flag & _).
exact(conj Link(conj Flag(or_intror(eq_trans CodeAt(eq_sym To))))). }
assert(LJ:YbtM launch log).
{ destruct(YQs start out launch after _ _(proj1 M)Out(Yn _ _ _ _ _ _ After AtLaunch)After)as(EJ & EC).
unfold YbtM;rewrite EJ,EC;split;[rewrite LNames;exact AZ|exact(conj AJ AC)]. }
assert(KL:fresh_keep_h sys launch tx)by(intros m Fm a In;rewrite Memory;exact(TxAfter m Fm a In)).
assert(LS:YFl launch tx log address).
{ destruct FreshRun as(m0 & Fm0).
exact(YdVP m0 after launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns address Cover Wa Ga AFields(TxAfter m0 Fm0)(KL m0 Fm0)(YbN _ _ _ _ AtLaunch)LJ). }
exists launch;split;[exact AtLaunch|split;[exact LS|split;[intros m Fm a In;rewrite Memory;exact(TxAfter m Fm a In)|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact Tables|split;[exact Bound|]]]]]]].
split.
- unfold dispatch_startup_fields,Yj in *;now rewrite Memory.
- right;now rewrite Memory. }
right.
pose proof S as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaN _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaN _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(Yn _ _ _ _ _ _ Body TailAt)as AtTail.
pose proof(Yn _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->Yf0 dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaN _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(Yue start after depth dispatch lower child _ M
(Yad _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ After Prep))
ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(YsU child(proj1 Layout))as(High & Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.
destruct(Ylth input ctxt s0 k out sys dispatch ended raised val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out(Yn _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout)Ev Field Recipients W SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)
Cover Gr Catalog(FirstDispatch(FirstChild First))U P Eval DispatchTime)
as(post & end_ & YHB & Post & Continue & Return & Message & Code & New & NewCatalog & FirstPost & HandlePost & WarmPost & KeepOrder & TxRecip).
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ Dispatch Post))as MapPost.
assert(TxPost:fresh_keep_h sys post tx).
{ intros m Fm.
refine(YIX m after post tx Fit(TxAfter m Fm)(YIX after dispatch post tx Fit(Yfgj after dispatch tx _)TxRecip)).
rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),(f_equal fst DepthData:memory depth=memory after);reflexivity. }
pose proof(Yiw3 post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Message(proj1 Layout)HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
assert(Finished:raised=false ->
YaR finish bs tx msg fence first owns /\
Ynj finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached Yax after prepared launch /\YFl launch tx log address /\fresh_keep_h sys launch tx /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
YD launch child /\
YaR launch bs tx msg fence first owns /\
Ynj launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ intro Normal;subst raised.
destruct(YjON input ctxt s0 k out sys dispatch ended post end_ lower val
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ltac:(lia)ltac:(lia)Front Order D Out Site AtDispatch Post U P
ltac:(rewrite Run;exact Cut)DispatchTime(proj1 Layout)Ev Field Eval Return Cover Copy)as(Tables & Final & TxEnded).
assert(TablesFinish:YaR finish bs tx msg fence first owns).
{ change(YaR(Yl finish)bs tx msg fence first owns).
now rewrite End. }
pose proof(YaeP ended finish bs pl rows n bo arr tx log buf cell directory floor _ End Final)as CatalogFinish.
split;[exact TablesFinish|split;[exact CatalogFinish|]].
pose proof(path_mapped _ _ _ _ Ma Dispatch)as Md.
assert(Mf:mapped finish)by(change(mapped(Yl finish));rewrite End;exact(YP _ _ _ _ Eval Md)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Domain & _ & Byte & _).
assert(Dom:memaddrs finish=memaddrs after).
{ change(memaddrs(Yl finish)=memaddrs after);rewrite End;change(memaddrs ended=memaddrs after);rewrite Domain;exact(YbN _ _ _ _ Dispatch). }
assert(Bytes:be finish=be after).
{ change(be(Yl finish)=be after);rewrite End;change(be ended=be after);rewrite Byte;exact(QNI.reached_byte_order _ _ _ _ Dispatch). }
destruct(YgFZ after finish tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Journal FinishChild Mf Dom Bytes TablesFinish CatalogFinish)
as(launch & AtLaunch & LaunchRun & ActiveChild & LaunchTables & LaunchCatalog & Memory & LNames).
assert(Cells:YdJ child).
{ apply YkS;rewrite <-(proj2 Md);apply(Yca dispatch child _ Md(proj1 Layout));[lia|reflexivity|lia|reflexivity]. }
pose proof(YzY dispatch bs tx msg fence first owns _ Cover Gr)as WarmDispatch.
assert(LinkSlot:Yaj dispatch child 112 msg).
{ split;[exact(Yca dispatch child 112 Md(proj1 Layout)ltac:(lia)eq_refl)|exact Field]. }
destruct(Yd0W input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first D(Yn _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)
Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval)
as(ChildPtr & Transfer & CodeField).
assert(SameOperand:Yj dispatch msg 104=Yj after msg 24).
{ destruct Recipient as(ptr & _ & _ & To & _ & CodeAt & _).
unfold Yj in *.
rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after).
exact(eq_trans CodeAt(eq_sym To)). }
assert(Fields:dispatch_startup_fields after ended child msg).
{ destruct Recipients as(ptr & _ & _ & _ & _ & _ & Flag & _).
split;[exact ChildPtr|split;[exact(eq_trans Transfer Flag)|now rewrite <-SameOperand]]. }
assert(LJ:YbtM launch log).
{ destruct(YQs start out launch after _ _(proj1 M)Out(Yn _ _ _ _ _ _ After AtLaunch)After)as(EJ & EC).
unfold YbtM;rewrite EJ,EC;split;[rewrite LNames;change(FLOOKUP(globals finish)(strlit "journal_n")=Some(ValWord(n2w 0)));rewrite JournalStable;exact AZ|exact(conj AJ AC)]. }
assert(KL:fresh_keep_h sys launch tx)by(intros m Fm a H0;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact(YIX m post ended tx Fit(TxPost m Fm)TxEnded a H0)).
assert(LS:YFl launch tx log address).
{ destruct FreshRun as(m0 & Fm0).
exact(YdVP m0 after launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns address Cover Wa Ga AFields(TxAfter m0 Fm0)(KL m0 Fm0)(YbN _ _ _ _ AtLaunch)LJ). }
exists launch;split;[exact AtLaunch|split;[exact LS|split;[intros m Fm a H0;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact(YIX m post ended tx Fit(TxPost m Fm)TxEnded a H0)|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact LaunchTables|split;[exact LaunchCatalog|]]]]]]].
split.
- unfold dispatch_startup_fields,Yj in *;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended);exact Fields.
- assert(DispatchTarget:Yj dispatch msg 104=Word target)by(now rewrite SameOperand).
pose proof(Yd0V input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first target D(Yn _ _ _ _ _ _ Out Site)AtDispatch U P ltac:(rewrite Run;exact Cut)
Cells(proj1 Layout)LinkSlot W Recipients WarmDispatch Order Front SlotOrder(DispatchSlots 112 ltac:(lia))Eval Target DispatchTarget)as Operand.
unfold Yj in *;rewrite Memory,(f_equal(@memory _ _)End:memory finish=memory ended).
destruct Operand as[Disabled|Preserved];[now left|right].
rewrite Preserved,(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after);reflexivity. }
assert(Exceptional:raised=true ->
YaR tailfin bs tx msg fence first owns /\
Ynj tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Ybx tailfin msg /\fresh_keep_h sys tailfin tx).
{ intro Exn;subst raised.
destruct(YiEI post end_ val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Copy)as((Tables & Bound) & TxE).
pose proof(eq_trans End Return)as ToFinish.
destruct Journal as(handler & done_ & H & HandlerFrame & Handler & EndTail & Names & Snap).
pose proof(eq_trans HandlerFrame ToFinish)as FromCode.
assert(HandlerGroup:YaR handler bs tx msg fence first owns).
{ change(YaR(Yl handler)bs tx msg fence first owns).
now rewrite FromCode. }
pose proof(YaeP end_ handler bs pl rows n bo arr tx log buf cell directory floor _
FromCode Bound)as HandlerCatalog.
assert(HandlerChild:YD handler child)
by(change(YD(Yl handler)child);now rewrite HandlerFrame).
assert(HandlerMsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Names).
pose proof(Yn _ _ _ _ _ _ AtTail H)as AtHandler.
pose proof(YaN _ _ _ _ AtHandler)as Clock;rewrite Run,Handler in Clock;cbn[snd]in Clock.
pose proof(evaluate_clock _ _ _ _ Handler)as BeforeHandler.
destruct(YjDy start handler done_ lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first
(ValWord child)owns Cover M(Yad _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site AtHandler))
ltac:(lia) (proj1 Layout)HandlerChild HandlerMsg(Snap JournalStable)HandlerGroup HandlerCatalog Handler)
as(AfterHandler & AfterCatalog & TxH).
split.
- change(YaR(Yl tailfin)bs tx msg fence first owns).
now rewrite EndTail.
- split;[exact(YaeP done_ tailfin bs pl rows n bo arr tx log buf cell directory floor _ EndTail AfterCatalog)|].
split.
{ assert(OrderD:Ybx dispatch msg).
{ apply(Ycdz after dispatch msg);[|exact WarmA].
intros i _;unfold Yj;rewrite(f_equal(@memory _ _)DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after);reflexivity. }
pose proof(YiEJ post end_ val bs tx msg fence first owns MapPost Message WarmPost Continue
(KeepOrder OrderD))as OrderE.
assert(OrderH:Ybx handler msg).
{ change(Ybx(Yl handler)msg);now rewrite FromCode. }
change(Ybx(Yl tailfin)msg);rewrite EndTail.
exact(YiZW start handler done_ lower child msg(ValWord child)bs tx fence first owns
M(Yad _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site AtHandler))
ltac:(lia) (proj1 Layout)HandlerChild HandlerMsg(Snap JournalStable)HandlerGroup Handler OrderH). }
intros m Fm;exact(YIX m post tailfin tx Fit(TxPost m Fm)(YIX post end_ tailfin tx Fit TxE
(YIX end_ handler tailfin tx Fit(Ycdb end_ handler tx FromCode)(YIX handler done_ tailfin tx Fit TxH(Ycdb done_ tailfin tx EndTail))))). }
exists raised,dispatch,ended,val,finish,post,end_,YHB;split;[exact RaisedReturn|].
split;[exact Dispatch|split;[exact Catalog|split;[exact(FirstDispatch(FirstChild First))|]]].
split;[exact Post|split;[exact Continue|split;[exact Return|split;[exact End|split;[exact Journal|]]]]].
split;[exact Message|].
split;[exact Code|].
split;[exact New|].
split;[exact NewCatalog|].
split;[exact FirstPost|].
split;[exact HandlePost|].
split;[exact WarmPost|].
exact(conj(YfQy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Copy)(conj Finished Exceptional)).
Qed.
End QcID.

Module QcIE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaBj QatL Qf0 QaZ QaQ Qbt Qi9 Qas Qbo QcP QbC Qage QaA QrB Qsw QDw QbM QY QU Qac Qab QZ QQ QG Qaf QJ.
Open Scope N_scope.

Import QaeL QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc.

 

Import QalP Qaq QZ.

 
Import Qbil Q7u QsJ.
 
Import panProps.
Import finite_map.
Import QatL QEJ Qa2 Ql8.

 
Theorem YjWd {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address:
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->Ya s(strlit "msg")msg ->Yra s msg ->
Yj s msg 24=Word ptr ->sourceBase<=w2n ptr ->
YaR s bs tx msg fence first owns ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YLk s tx log address ->
evaluate(Ybe,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
YLk en tx log address /\
reached Ybe s Ycl en /\evaluate(Ycl,en)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya en(strlit "msg")msg /\table_heap_frame s en packet stop /\
YaR en bs tx msg fence first(Yag owns packet stop) /\
Ynj en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(YaR mid bs tx msg fence first(Yag owns packet stop) ->
Ynj mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaR t bs tx msg fence first(Yag owns packet stop) /\
Ynj t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YA tx 72 a ->memory t a=memory mid a) /\
memaddrs t=memaddrs mid /\be t=be mid /\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a) /\
(forall k,List.In k YqA ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(YeNv s t msg ptr packet(proj1 M)Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room
& Layout & Span96 & Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(YnF s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(Yba6 s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence)M Group Catalog Heap Top Align Span Dom Byte(fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(YaKa s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia)Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(YbYm s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet address Group Heap Dom Keep(fun key In=>Keys key ltac:(cbn in In|-*;tauto))Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
assert(AllKeep:forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a).
{ intros a Away.
change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(YafY post last packet a(ValWord packet)(YN _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yl post)a=memory(Yl mid)a);now rewrite Post. }
assert(DomT:memaddrs t=memaddrs mid /\be t=be mid).
{ destruct(evaluate_invariants _ _ _ _ Result)as(D1 & _ & E1 & _);split.
- change(memaddrs(Yl t)=memaddrs(Yl mid));rewrite Final;first[rewrite<-Post|rewrite Post];
change(memaddrs last=memaddrs post);first[exact D1|exact(eq_sym D1)].
- change(be(Yl t)=be(Yl mid));rewrite Final;first[rewrite<-Post|rewrite Post];
change(be last=be post);first[exact E1|exact(eq_sym E1)]. }
assert(KeysT:(forall k,List.In k YqA ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k)).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals(Yl mid))k);rewrite Final;first[rewrite<-Post|rewrite Post];
change(FLOOKUP(globals last)k=FLOOKUP(globals post)k).
exact(YbD k _(Ybw k 5)Yku(Check k K)post last _(YN _ _(proj1 M)_ _ ResultAt)Result). }
split;cycle 1.
{ split;[|exact(conj(proj1 DomT)(conj(proj2 DomT)(conj AllKeep KeysT)))].
intros a(Lo & Hi).
pose proof Tables as(h0 & os0 & fs0 & ws0 & H0 & _ & _ & _ & TxF & FM & MF & _).
change(memory(Yl t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros i I E;subst a;rewrite Yq in Hi,Lo by(pose proof(w2n_lt stop);lia);lia. }
rewrite(YafY post last packet a(ValWord packet)(YN _ _(proj1 M)_ _ ResultAt)Out Away Result).
change(memory(Yl post)a=memory(Yl mid)a);now rewrite Post. }
intros Mt Mc.
assert(Pt:YaR post bs tx msg fence first(Yag owns packet stop)).
{ change(YaR(Yl post)bs tx msg fence first(Yag owns packet stop));rewrite Post;exact Mt. }
pose proof(YaeP mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(Yhr8 post last packet(ValWord packet)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yag owns packet stop)packet(w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _)ltac:(lia)
(path_mapped _ _ _ _ M ResultAt)Out Room Pt Pc Result)as(Lt & Lc).
split.
- change(YaR(Yl t)bs tx msg fence first(Yag owns packet stop));rewrite Final;exact Lt.
- exact(YaeP last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End QcIE.

Module Qc1P.
Import QlT.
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
Import Qaq.
Import QaeL QcP QbC Qabs QZp Qb7 Qem QaA QbX Qas Qo8 QLi QmN QCy Qa6 Qwf QbJ Qdy Qbt QaQ Qi9 QeM QcQ Qe4 Qbd Qan QbR Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbo QZ QbD QaW Qsw QaI.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import QbaR QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28.

 

Import QcuJ Qc1 Qbo Qad.

 
Import Qc1O QaNT.
 
Import QcuK QcuL Q7u QsJ QaD.
Import Qb3S QcIE.
Import finite_map.
Import QEJ.

 
Theorem YkRl input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y6h sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,YLk process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,YA tx 72 a \/journal_header m tx a ->memory process a=memory m a) /\
(forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys Ybe wrapper /\
evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached Ybe wrapper Ycl process /\
evaluate(Ycl,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys YeX before /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\
Yl before=Yl returned /\Yl fin=Yl last /\clock fin=clock last /\
lower<=clock mid /\
Ybx process msg /\Ya before(strlit "out")packet /\Ya process(strlit "msg")msg /\Yg4 process msg te /\
Yah bs tx /\w2n YF<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
YaV process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcR process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
YfK process msg bs /\
Ynj process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yaj process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,Ya sys(strlit "target")target /\Yj process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YaR process bs tx msg fence first owns /\
(YaR mid bs tx msg fence first owns ->
Ynj mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaR returned bs tx msg fence first owns /\
Ynj returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YA tx 72 a ->memory returned a=memory mid a) /\
memaddrs returned=memaddrs mid /\be returned=be mid /\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory returned a=memory mid a) /\
(forall k,List.In k YqA ->FLOOKUP(globals returned)k=FLOOKUP(globals mid)k).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YdS3 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & (address & AddrFit & LogFit & FZero & FJ & FCap & FSlot & FLeaf & FRoots) & JournalName & TxW & HdMsg &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
pose proof(YeAM input ctxt s0 k call msg lower D Full U P Time Msg)as WarmCall.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(Y6O input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(Yage input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeE _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(Ye4 val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(YjWd wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm
(YaeP call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)
(conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)
as(process & mid & frame & top & Preserved & Process & Body & Name & Prefix & Reservation & Pc & Finish & TxKeep & KeepAll).
pose proof(Y3n wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
assert(TxProcess:forall m,evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->forall a,YA tx 72 a \/journal_header m tx a ->memory process a=memory m a).
{ intros m Fm a0 In.
pose proof G as(h0 & old0 & fresh0 & Ptr0 & _ & _ & _ & TxFit0 & _).
pose proof(table_heap_before _ _ _ _ Prefix)as Pw.
assert(h0=packet)by(unfold Qad.Yo in Ptr0,Pw;change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Pw;rewrite Ptr0 in Pw;now injection Pw);subst h0.
pose proof Warm as(hW & oW & fW & wW & HW & _ & _ & _ & _ & _ & MF & FH & _).
assert(hW=packet)by(unfold Qad.Yo in Ptr0,HW;rewrite Ptr0 in HW;now injection HW);subst hW.
assert(Low0:w2n a0+8<=w2n packet)by(destruct In as[In|Ha];[destruct In;lia|pose proof(HdMsg m Fm a0 Ha);lia]).
rewrite(table_older_words _ _ _ _ Prefix a0 Low0).
exact(TxW m Fm a0 In). }
pose proof(YBJ wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(YNe wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(YYP wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:Yaj process msg 152 first).
{ destruct Prefix as[_ _ _ _ _ _ Domain _ Keep].
destruct First as[DomainOld CellOld];split;[now rewrite Domain|].
unfold Yj in *;rewrite Keep;[exact CellOld|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:Yj process msg 24=Word target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
unfold Yj in *;rewrite Keep;[exact TargetWord|].
rewrite Yq by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:Yg4 process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in *;rewrite Keep;first[assumption|rewrite Yq by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(YaB panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaN _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
split;[exact TxProcess|split;[exact HdMsg|]].
assert(ExitFrame:Yl fin=Yl last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|split].
{ refine(YqU wrapper process msg ltac:(pose proof(w2n_lt packet);lia)_ WarmCall).
destruct Prefix as[_ _ _ _ _ _ _ _ KeepPrefix];intros a[Lw Hw];apply KeepPrefix;lia. }
assert(TargetData:exists target,Ya sys(strlit "target")target /\Yj process msg 24=Word target /\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(YaS _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation(conj Finish(conj TxKeep KeepAll)))))))))))))))))))).
Qed.
End Qc1P.

Module QbKr.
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

Import Qc1P QcIE.
Import finite_map.
Import QEJ.

 
Theorem Yb7k input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y6h sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists after tailfin child before packet,
reached body sys Yax after /\evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys YeX before /\Ya before(strlit "out")packet /\
memaddrs before=memaddrs tailfin /\be before=be tailfin /\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\
(forall k,List.In k YqA ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(YaR mid bs tx msg fence first owns ->
Ynj mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
YaR returned bs tx msg fence first owns /\
Ynj returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,YA tx 72 a ->memory returned a=memory mid a) /\
memaddrs returned=memaddrs mid /\be returned=be mid /\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory returned a=memory mid a) /\
(forall k,List.In k YqA ->FLOOKUP(globals returned)k=FLOOKUP(globals mid)k)).
destruct(YgFB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit
(YkRl input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))
as(after & tailfin & child & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & address & AF & TA & MsgA & WarmA & Journal & A & T & B & OutWord & R & Ef & Cl & Target & Lo & Hi & Op & Saved & Geo & (mid & returned & Mid & Frame & Result & _ & Dom & Byte & Keep & KeysR) & Cases).
exists after,tailfin,child,before,packet.
refine(conj A(conj T(conj B(conj OutWord _)))).
split;[|split;[|split]].
- change(memaddrs(Yl before)=memaddrs(Yl tailfin));rewrite Frame,<-Mid;exact Dom.
- change(be(Yl before)=be(Yl tailfin));rewrite Frame,<-Mid;exact Byte.
- intros a0 A0;change(memory(Yl before)a0=memory(Yl tailfin)a0);rewrite Frame,<-Mid;exact(Keep a0 A0).
- intros key K;change(FLOOKUP(globals(Yl before))key=FLOOKUP(globals(Yl tailfin))key);rewrite Frame,<-Mid;exact(KeysR key K).
Qed.
End QbKr.

Module Q5X.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.
Import words.
Import panProps.
Import Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Import asm.
Import QcR QhL Qak QbD QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QeA.
Import QbB.
Import QQ Qaw QbP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Import asm.
Import QcR QhL Qak QbD QU.
Import QhG QaU QfD Qc2 QaM.
Import QbB.
Import QaP.
Import Qbz Qax Qdb Qdy QaZ Qbi.

 
Import QKt QbJ QJp.

 
Example inc_closed:forallb(YaE YH7 sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint inc_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],Seq a b=>YH7 p &&excludes_site YH7 sys_allowed a &&excludes_site YH7 sys_allowed b
|seq_first::r,Seq a b=>negb(YH7 p) &&excludes_site YH7 sys_allowed b &&inc_check r a
|seq_second::r,Seq a b=>negb(YH7 p) &&excludes_site YH7 sys_allowed a &&inc_check r b
|declaration_tail::r,Dec _ _ _ b=>negb(YH7 p) &&inc_check r b
|binding_tail::r,DecCall _ _ f _ b=>negb(YH7 p) &&sys_allowed f &&inc_check r b
|_,_=>false end.
Definition YcTP:=spine_route YH7(Yh guestFn_process_unchecked_system_transaction).
Example inc_route_checked:inc_check YcTP(Yh guestFn_process_unchecked_system_transaction)=true /\
route_distinct YcTP(Yh guestFn_process_unchecked_system_transaction)=true /\YH7 YeX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yf8L {F} ds:forall p(s w:state 64 F)q,inc_check ds p=true ->code s=Yi ->reached p s q w ->YH7 q=true ->
follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[inc_check]in Chk;try discriminate Chk.
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2]end.
destruct(Ya5 _ _ _ _ R)as[(-> & ->)|(a & t & Step & More)];[split;reflexivity|exfalso].
pose proof(Ye5 _ _ _ _ C Step)as Ct.
inversion Step;subst;
match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(YaT _ _ inc_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(a & t & Step & More)].
{ exfalso;destruct d,p;cbn[inc_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];
repeat match type of Chk with(_ && _)%bool=true=>apply andb_true_iff in Chk as[Chk _]end;
apply negb_true_iff in Chk;congruence. }
pose proof(Ye5 _ _ _ _ C Step)as Ct.
destruct d,p;cbn[inc_check]in Chk;try discriminate Chk;
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2]end;
inversion Step;subst;
try(exfalso;match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ inc_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;
pose proof(YaT _ _ inc_closed _ _ _ _ Ct Ex More)as Bad;congruence end);
try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(YaT _ _ inc_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);
eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Theorem YGy {F}(sys w1 w2:state 64 F):code sys=Yi ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YeX w1 ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YeX w2 ->w1=w2.
Proof.
intros C R1 R2;destruct inc_route_checked as(Chk & Dst & Mk).
exact(YdvZ _ _ _ _ _ _ C Dst(Yf8L _ _ _ _ _ Chk C R1 Mk)(Yf8L _ _ _ _ _ Chk C R2 Mk)).
Qed.
End Q5X.

Module QbKs.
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

Import Qc1P QcIE.

Import Q5X QU5 QagQ.
Import finite_map.
Import QEJ.

 
Theorem Yb7j {F}(sys after tailfin before after2 tailfin2 before2:state 64 F)(child child2 packet packet2:word 64):
code sys=Yi ->
reached body sys Yax after ->evaluate(Yax,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
reached body sys YeX before ->Ya before(strlit "out")packet ->
reached body sys Yax after2 ->evaluate(Yax,after2)=(Some(panSem.Return(ValWord child2)),tailfin2) ->
reached body sys YeX before2 ->Ya before2(strlit "out")packet2 ->
memaddrs before2=memaddrs tailfin2 ->be before2=be tailfin2 ->
(forall a,(forall i,i<96 ->a<>(packet2+n2w i)%w) ->memory before2 a=memory tailfin2 a) ->
(forall k,List.In k YqA ->FLOOKUP(globals before2)k=FLOOKUP(globals tailfin2)k) ->
memaddrs before=memaddrs tailfin /\be before=be tailfin /\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\
(forall k,List.In k YqA ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros Code A T B O A2 T2 B2 O2 D2 E2 K2 G2.
assert(Ea:after2=after)by exact(YLP sys after2 after Code
(Yn _ _ _ _ _ _ A2(YpP after2))(Yn _ _ _ _ _ _ A(YpP after))).
subst after2;rewrite T in T2;injection T2 as Ec Et;subst tailfin2.
assert(Eb:before2=before)by exact(YGy sys before2 before Code B2 B);subst before2.
unfold Ya in O,O2;rewrite O in O2;injection O2 as Ep;subst packet2.
exact(conj D2(conj E2(conj K2 G2))).
Qed.
End QbKs.

Module QPc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qn8 Quz Q5q QbM Qas Qd2 QbC QavT QwY Qzi Qix QaR Qaq Qar Qad.
Open Scope N_scope.
Import alignment.

Import Parameters.

 
Definition Yc72 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item :=
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall p k,Ydz msg item p k ->
(forall b len,YuO s sources b len ->YS b len p k) /\
forall h ix,Yo s h ->FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s h ix ->forall b len,YV ix b len ->YS b len p k) /\
YZ s bs tx msg fence first(Ydz msg item) /\
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>Yld X s dir packet h ps rs zs /\
forall p k,Ydz msg item p k ->Ycr ps rs zs p k).

Lemma Yg1y {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
Ykf s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
YgI s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
((exists p k,Ydz msg item p k) ->
Yc72 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item) ->
Ycgh s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Loop Data Name Check.
refine(Yk09 s ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item Loop Data Name _ _).
- intros b len H;exact(proj1(Check(ex_intro _ b(ex_intro _ len H)))b len H).
- intros Hit;exact(proj2(Check Hit)).
Qed.
End QPc.

Module QbzX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qn8 Quz QbM Qvd QU QQ QJ QDZ QaR QN Qaq Qar QG QaA5 Qi4 QajU Qad Qa4 Qae QcX.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem YdVd {F}(initial s t:state 64 F)hp buf ret bs msg ix ws pl X item:
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yhh true)s ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n hp ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->w2n msg+176<=w2n hp ->
aligned 3 buf ->Ya s(strlit "kb")buf ->
YgI s ws bs pl msg X item ->YbR s hp ws item ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->
Yas ix=60 ->Yay s hp ix ->
(forall b len,YV ix b len ->w2n bs<=w2n b /\ YS buf 64 b len) ->
Yat(YV ix)item ->
evaluate(Yhh true,s)=(Some(panSem.Return ret),t) ->
YgI t ws bs pl msg X item /\ (forall top,Yo t top ->w2n hp<=w2n top).
Proof.
intros M Base Root H Al Limit Low L PL B T MH Align K Data Cache Named Size Live Floor Gap Run.
set(Z:=fun(b:word 64)len=>(b=n2w 88 /\len=w2n bs-88) \/Ydz msg item b len).
assert(Valid:forall b n,Z b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n[(-> & ->)|(J & _)];[change(w2n(n2w 88:word 64))with 88;lia|].
destruct Cache as(_ & _ & _ & _ & Start & _ & Str & R).
exact(YgU s hp _ _ _ _ R Start Str b n J). }
assert(Work:forall b n,Z b n ->YS b n buf 64).
{ intros b n[(-> & ->)|(_ & A)];[left;change(w2n(n2w 88:word 64))with 88;lia|right;lia]. }
assert(Index:YCY s hp buf Z).
{ exists ix;refine(conj Named(conj Size(conj Live _))).
intros b len c w[[(-> & ->)|(J & _)]|(-> & ->)]S.
- left;change(w2n(n2w 88:word 64))with 88;pose proof(proj1(Floor c w S));lia.
- exact(YCx _ _ Gap b len c w J S).
- exact(proj2(Floor c w S)). }
assert(Entry:YaHM hp buf Z s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Index)))).
destruct(YdEm initial(Yhh true)s hp buf Z M Base Root Valid Work ltac:(lia)ltac:(lia)Align Low s t ret(reached_root _ _)K Entry Run)as(Final & Keep).
split.
2:{ intros top Ptr;destruct Final as(q & Q & _ & Grow & _).
unfold Yo in Ptr,Q;rewrite Ptr in Q;injection Q as <-;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Early:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a A E;apply(Keep(n2w 88)(w2n bs-88)a);[left;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;lia]. }
destruct Data as(PW & Placed & Slot & Width & Older & Ready & Loc & High).
assert(Dz:YgI s ws bs pl msg Z item).
{ refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Ready(conj Loc _))))))).
intros b len J;now right. }
destruct(Y82 s t ws bs pl msg Z item L D Byte Keep Early Dz)
as(_ & New & S1 & _ & _ & R1 & _).
exact(conj PW(conj New(conj S1(conj Width(conj Older(conj R1(conj Loc High))))))).
Qed.
End QbzX.

Module QbzY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbny QaP2 Qn8 Quz Qaq Qad QaAi Qae QcX.
Open Scope N_scope.

Lemma YaZR {F}(s t:state 64 F)ws bs pl msg X item h top:
88<=w2n pl ->w2n ws+40<=w2n bs ->
Yo s h ->Yo t top ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
YgI s ws bs pl msg X item ->YbR s h ws item ->
scan_words s t bs msg item ->
YgI t ws bs pl msg X item /\YbR t top ws item.
Proof.
intros L End Ptr Now G Data Cache(Dom & Byte & Early & Words & Grow).
pose proof Data as(PW & _ & _ & _ & _ & _ & Loc & High).
split.
- refine(Yv1 t ws bs pl msg(Ydz msg item)X item _(fun b len J _=>High b len J)).
refine(Y82 s t ws bs pl msg _ item L Dom Byte _ Early
(Yv1 s ws bs pl msg X(Ydz msg item)item Data(fun b len J _=>J))).
intros b len a(J & A);exact(Words b len a J A).
- refine(YbSG s t h top ws item Cache(Grow h top Ptr Now)Dom Byte G _).
intros b len a[(-> & ->)|J]C.
+ unfold YA in C;apply Early;lia.
+ destruct(Loc b len J)as[(P & E)|A].
* unfold YA in C;apply Early;lia.
* exact(Words b len a J A C).
Qed.
End QbzY.

Module Qbim.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QbpK QbM Qvd Qas QcA QT Qah Qau QbC Qan Qaj QfE QQ Qcs Qab Qai QXN Qao QJ Qac Qcm Qaa Qaq Qar QG Qanc QaRN Qamo Qad Qae.
Open Scope N_scope.

Import QaUy Qcn Qazk QbKp Qn8 Quz QaZ5 Q6F Qa4 Q8L QcX.

Theorem YdVk input ctxt s0 k sys s t bs pl msg hp nib lower ret ws item X st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yo s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YF<=w2n bs ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv st)) ->
Yay s hp st ->(forall b len,YV st b len ->w2n bs<=w2n b) ->
Yba start ws ->YbR s hp ws item ->
YgI s ws bs pl msg X item ->Yat(YV st)item ->
evaluate(Yck,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv st)) /\
Yay t top st /\Yat(YV st)next /\
YbR t top ws next /\YgI t ws bs pl msg(Ygy s t X)next.
Proof.
intros Decl start Sys At U Pair H Al Low Limit Nib NB SB Bs BM MH Named Live Floor Work Ready
(PW & Placed & _ & _ & _ & _ & Loc & High)Gap Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(Yad _ _ _ Decl)as Base.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Yhk Yck s t(w2n hp)ret(proj1 Ms)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
assert(Range:Yf4 s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(Yck,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr & _ & _ & Al').
unfold Yo in P;rewrite P in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(Yk0L input ctxt s0 k sys s t lower hp ws item ret pl bs msg X Decl Sys At U Pair Work H Ready Bs Limit PW BM MH Placed Loc High Run Time)
as(Pt & h & next & Hp & New & Locations & Carry & Updated).
unfold Yo in Hp;rewrite P in Hp;injection Hp as <-.
destruct Live as(BaseSt & W & Wide & Live).
pose proof(YgU s hp _ _ _ _ Live BaseSt Wide)as Bounds.
exists top,next;refine(conj P(conj Al'(conj Span(conj _(conj _(conj(Carry _ Gap Bounds)(conj New _))))))).
- rewrite(Yao _ _(proj1 storage_index_global_closed)(Yck,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- refine(conj BaseSt(conj W(conj Wide _))).
refine(Yfr s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl D Byte _).
pose proof(YFb input ctxt s0 k sys s hp ws item lower _ Decl Sys At U Pair H Limit Work Ready Gap ltac:(rewrite Run;exact Time))as Sites.
intros b len a Part C;pose proof(Bounds b len Part);pose proof(Floor b len Part);pose proof C as(L & E).
apply(YatZ input ctxt s0 k sys s t ret nib hp a lower(YV st)Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Sites|exact Run|exact Time].
- destruct New as(_ & Slot & Width & Older & R).
exact(conj PW(conj Pt(conj Slot(conj Width(conj Older(conj(ex_intro _ top R)(conj Locations Updated))))))).
Qed.
End Qbim.

Module Qbui.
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
Import Qn8 QaP2 QbzX QbzY Qbim QaIS Qbug Qbny Qew QT Qah Q6F QU Qau Qan Qaj QapK Qlj QQ Qab Qai QXN QJ QaW Qcn Qac Qaa QN Qaq Qar QG Qmd QaAi QajU Qad QdZ QcX.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Theorem Yk1b input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya9 start pl ->w2n YF<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
aligned 3 buf ->FLOOKUP(globals en)Ybz=Some(ValWord buf) ->
Ya en(strlit "addr")addr ->YmU en tx addr ->
Yalf en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
YgI en ws bs pl msg X item ->Yo en hp ->YbR en hp ws item ->
w2n ws+40<=w2n bs ->Yba start ws ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
exists next,YgI t ws bs pl msg(Ygy en t X)next.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K Align KB Key ArgIx R Data Ptr Cache End Work Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(Yad _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n YF)with 2701132496 in Front;lia).
assert(BM:w2n buf+64<=w2n msg).
{ destruct R as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _) & _);lia. }
refine(Yk0Y en t ws bs pl msg X item addr buf rv Me L ltac:(lia)BM Data Key KB Run _).
intros u last Hit LocalK Ev E Cl.
pose proof(Yn _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->Yo z h ->scan_words en z bs msg item ->
YgI z ws bs pl msg X item /\YbR z h ws item).
{ intros p z h Site H Words.
refine(YaZR en z ws bs pl msg X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(Yam _ _(proj1 decoder_keeps_ws)index_body en p z(proj1 Me)ltac:(vm_compute;reflexivity)Site)). }
destruct(YdSb en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx R Hit)
as[(R1 & Words)|(before & mid & val & Seen & (R1 & Words) & Mark & Exit)];
destruct R1 as(Named & Size & Live & Loc & Gap & Order & (h & os & fs & ws0 & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & Bs & _) & _);
assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n YF)with 2701132496 in Front;lia);
assert(Floor:forall b len,YV st b len ->w2n bs<=w2n b /\YS buf 64 b len)
by(intros b len J;destruct(Order b len(or_introl J))as(A0 & _ & _ & Away);split;[lia|exact Away]).
- destruct(Prefix _ _ _ Hit H Words)as(DataU & CacheU).
destruct(YdVd start u last h buf rv bs msg st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia)BM ltac:(lia)
Align LocalK DataU CacheU Named Size(Live h H)Floor Gap Ev)as(Final & _).
exists item;exact(Yv1 last ws bs pl msg X _ item Final(fun b len _ J=>or_introl J)).
- destruct(Prefix _ _ _ Seen H Words)as(DataB & CacheB).
pose proof(Yn _ _ _ _ _ _ At Seen)as Site.
pose proof(YjS input ctxt s0 k sys Yck before D Sys Site)as Eq.
pose proof Work as(_ & _ & _ & nib & N & _).
pose proof(Nib nib N).
pose proof(YaN _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(YdVk input ctxt s0 k sys before mid bs pl msg h nib lower val ws item X st D Sys Site U Pair H Al Low Lim
ltac:(now rewrite Eq)ltac:(lia)ltac:(lia)Bs ltac:(lia)ltac:(lia)Named(Live h H) (fun b len J=>proj1(Floor b len J))
Work CacheB DataB Gap Mark ltac:(lia))as(top & next & P & Al' & Grow & Name' & Live' & Gap' & WC & DM).
assert(Pu:Yo u top)by(change(Yo(Yl u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite <-Gu in Name'.
destruct(YdVd start u last top buf rv bs msg st ws pl(Ygy before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)BM ltac:(lia)
Align LocalK(YNv mid u ws bs pl msg _ next L Exit DM)(Yv3 mid u top ws next Exit WC)
Name' Size(QajU.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final & G).
exists next;refine(Yv1 last ws bs pl msg _ _ next Final _).
intros b len _[J|(J & Wide & From & To)];[now left|right].
split;[exact J|split;[exact Wide|split]].
+ intros q Q;exact(N.le_trans _ _ _(proj2(proj2(proj2(proj2 Words)))q h Q H)(From h H)).
+ intros q Q;apply(N.le_trans _ _ _(To top P));apply G.
change(Yo(Yl last)q);rewrite <-E;exact Q.
Qed.
End Qbui.

Module Qbw2.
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
Import QaA Qn8 Qbui QbpJ Q5q QE4 Qbnz QbpL Qew Qas Qyv QT Q6F QU QbC Qan Qagz QwY QapK Qa6 Qai QJ QbW QN QG QsV QwS QrX Qcb QdZ QcX.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Lemma Yk1a {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
YgI en ws bs pl msg X item ->
Ycgh en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
Ye4G en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.
Proof.
intros Name(_ & _ & (_ & Slot) & _ & _ & (h & Live) & _) (w & r & Geometry).
assert(Ready:exists top,YbR en top w r).
{ destruct Geometry as[(_ & W)|( (top & _ & W) & _)];[exists bs|exists top];exact W. }
destruct Ready as(top & N & (_ & SlotR) & _ & _ & R).
rewrite Name in N;injection N as <-.
assert(item=r).
{ apply(Ya6 en h top item r(YaO _ _ _ Live)(YaO _ _ _ R)).
rewrite Slot in SlotR;now injection SlotR. }
now subst r.
Qed.
End Qbw2.

Module QRO.
Import list.
Import pan_commonProps.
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
Import QaA QbM Qeb QY QaIn Qa9 QbW QbA Qes QOr QTr Qbf QaG Qac0 QaR QMP Qaq Qar Qa1X QwS QbwZ Qba1 QaO Qad Qcb QF9.
Open Scope N_scope.
Import QE4 QwY QsV Qi4 Qix Qac QZ QdL QK0 QlT.
Import QXp.
Lemma YaD0 {F}(s t:state 64 F)msg:
Yl t=Yl s ->Yl6 s msg ->Yl6 t msg.
Proof.
intros E H hp ix P N R.
change(Yo(Yl t)hp)in P;change(Yay(Yl t)hp ix)in R.
change(FLOOKUP(globals(Yl t))(Yae true)=Some(ValWord(Yv ix)))in N.
rewrite E in P,N,R;destruct(H hp ix P N R)as(A & M & W).
split;[change(YeTY(Yl t)msg ix);rewrite E;exact A|split;[exact M|]].
intros ws q Bind J Q.
change(List.Forall2(YaP(Yl t)msg)message_access_rows ws)in Bind.
rewrite E in Bind;exact(W ws q Bind J(YGK t s hp q(eq_sym E)Q)).
Qed.

Lemma YaDZ {F}(s:state 64 F)msg dir buf:
YLt s dir buf ->w2n buf<=w2n msg ->Ybx s msg ->Yl6 s msg.
Proof.
intros Span B(M & K)hp ix H N R;split;split.
- intros p w S;right;pose proof(Span hp ix H N R p w S);lia.
- intros ws q Bind J p w S;right;pose proof(Span hp ix H N R p w S).
pose proof(YH9 s msg ws Bind M K q J);lia.
- intros p w S;right;pose proof(Span hp ix H N R p w S);lia.
- intros ws q Bind J Q b n p w I S;right;pose proof(Span hp ix H N R p w S).
pose proof(YH9 s msg ws Bind M K q J);pose proof(YqX s hp q b n Q I);lia.
Qed.

Lemma YaKH {F}(s t:state 64 F)msg:
w2n msg+176<=dimword 64 ->
(forall a,YA msg 176 a ->memory t a=memory s a) ->
forall spec,List.In spec message_access_rows ->Yj t msg(record_offset spec)=Yj s msg(record_offset spec).
Proof.
intros Fit W spec[<-|[<-|[]]];unfold Yj;apply W;unfold YA;cbn[record_offset];rewrite Yq by lia;lia.
Qed.

Lemma Ya9a {F}(u v:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
Yb0 X u v ->
Ykf u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
Ydc u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(Yae true)=FLOOKUP(globals u)(Yae true) ->
Yl6 u msg ->Yl6 v msg.
Proof.
intros Keep(Initial & Cov & _ & _)(_ & _ & _ & _ & Cover)Nt P hp' ix H' G' I'.
destruct Initial as(Runtime & hu & parts & records & zones & o0 & f0 & ix0 & Hu & Dir & B0 & T0 & G0 & Strong & Span & Name & Width & Start & Ready & Rest).
destruct Rest as(_ & _ & _ & _ & _ & _ & (_ & _ & st & Nx & Size & Rst & Cst) & _).
assert(Eix:ix=st).
{ apply(YE0 u v hu hp' st ix(YaO u hu st Rst)(YaO v hp' ix I')).
- rewrite Nt,Nx in G';unfold ValWord in G';congruence.
- intros a C;exact(Keep _ _ a(Cov hu st Hu Nx Rst _ _(or_introl(conj eq_refl eq_refl)))C). }
subst ix.
destruct(P hu st Hu Nx Rst)as((M & W) & _ & Whole).
destruct(YyX u bs tx msg fence first hu owns Runtime Hu)as(os & fs & ws & Bl & Tr & Warm & Gr & _).
pose proof Runtime as(h1 & o1 & f1 & w1 & Ph1 & _ & Max & BsFit & TxFit & FM & MF & FH & _).
assert(WordEq:forall a,YA msg 176 a ->memory v a=memory u a).
{ intros a C;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a(or_intror(or_intror(or_introl C))))as(b & n & Xb & D);exact(Keep b n a Xb D). }
split;split;[exact M| |exact M|].
intros warm q Bind J b len S.
destruct(Y9Q u v msg _ _ _ Warm Bind
(YaKH u v msg ltac:(pose proof(w2n_lt h1);lia)WordEq)q J)as(r & I & E).
rewrite E;exact(W ws r Warm I b len S).
intros warm q Bind J Q b len p w Iq S.
destruct(Y9Q u v msg _ _ _ Warm Bind
(YaKH u v msg ltac:(pose proof(w2n_lt h1);lia)WordEq)q J)as(r & I & E).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;now right).
pose proof(proj1(proj1 Gr r InR))as R.
assert(q=r).
{ apply(YE0 u v hu hp' r q R Q E).
intros a C;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a
(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _(Yv r)(ex_intro _ 88
(conj InR(conj(or_introl(conj eq_refl eq_refl))C)))))))))as(z & k & Jz & D).
exact(Keep z k a Jz D). }
subst q;exact(Whole ws r Warm I R b len p w Iq S).
Qed.
End QRO.

Module Qc1Q.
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
Import Qaht QHw QazL QaEI Qamx Qas QT Qel QaK QZ Qap QaE QaD QQ Qbp Qab Qcf Qao QJ QaW Qac QN Qa3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>YmK s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

Definition YfsP main(start:state 64 F)lower ws:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YLi ->lreach opcode h site x ->YJ site f args ->Step x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yqz x z ws bs.

Theorem YitN main(start t:state 64 F)lower ev rec ws:
mapped start ->Ya0 s ev rec ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs<=scratchStart ->lower<=clock(snd(evaluate(main,start))) ->
YfPu s bs pl rows n bo arr tx log buf address msg fence first lo kb main start lower ->
YfsP main start lower ws ->
evaluate(Yz,s)=(None,t) ->Yqz s t ws bs.
Proof.
intros Map Live Site Fetch Fe Gap Lo Roof Time Writers Keep Call q Lq Hq.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Outside:Yen ev rec q).
{ pose proof Fe as(Base & End & _).
change(w2n ev+280<=2965299200)in End.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;try cbn in I;lia);
[cbn in I|];lia. }
refine(proj2(YbQb 255(or_intror(or_introl eq_refl))main start s t ev rec q
Live Site Fetch M Fe Gap Outside _ Call)).
intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
set(P:=fun x:state 64 F=>Step x /\memory x q=memory s q).
enough(Done:P y)by exact(proj2 Done).
refine(YbdW h y ev P r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _ Move(Old & Q);split.
+ exact(Y5P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
+ exact(eq_trans(proj2(proj2(proj2 Move))q ltac:(lia))Q).
- intros site f args x p ls rt v z Name At Here(Old & Q)En Eval Bound;split.
+ exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Old En Eval Bound).
+ exact(eq_trans(Keep h site f args x p ls rt v z Hit Eq Name At Here Old En Eval Bound q Lq Hq)Q).
- split;[|exact(f_equal(fun x:state 64 F=>memory x q)Eq)].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq).
intros w item L _ _ Rows Cache;exact(conj Rows Cache).
Qed.
End Layout.
End Qc1Q.

Module QcuM.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QcH Qqx Qaht QbpG Qbib Qh0 QauF Qf3 Q1H QiF Q4v Qvg Qas QT Qan QaK QaE QuH QaD Qpb QQ QaQ Qai QJ Qaa QN QG.
Import QaDT QaSC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition Yefn {F}(s t:state 64 F)bs:=
forall ws item,YaA s ws item ->Yb7 s ws bs ->Yb7 t ws bs.

Theorem YitL input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Yefn s t bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders(Loc & Marks & _)Good Keep Layout.

destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(YcOk s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))) (Loc ev E)Order Fetch Call)as Step.
destruct(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good E)
as(ws & item & items & Placed & Gap0 & Common & Prefix).
destruct(Step ws item items Placed Gap0 Common Prefix)as(PostRows & PostCache).
destruct Layout as(w & row & _ & Work & PW & _ & Position & Original & _).
destruct(live_cache_unique s ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
exists ws,item,items;exact(conj Work(conj PW(conj(Keep ws item(proj1 Prefix)Placed)
(conj Position(conj PostCache(conj(proj1 Gap0)PostRows)))))).
Qed.
End QcuM.

Module Qdw3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qcjc Qc1Q Qaht Qcjl Qcjk Qcjd Qcjj QcuM Qcje QauF Qf3 Q1H QvN QeD Qvg Quw Qas QY QT Qfq Qan QaK Qaj QaD QQ Qa6 QbS Qab Qai QJ Qcn QN QG.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>YmK s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem Yitq input ctxt s0 k sys t lower root stack ev rec tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yq4 msg tx s ->YfO s tx ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->
eval s Yan=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->
(forall ws,88<=w2n ws ->w2n ws+40<=w2n bs ->Yba start ws ->
YfsP s bs pl rows n bo arr tx log buf address msg fence first lo kb main sys lower ws) ->
Yefn s t bs.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run Band ws item Live Placed.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
pose proof Layout as(w & row & _ & Work & _ & _ & _ & Prefix & _).
destruct(live_cache_unique s ws item w row Live(proj1 Prefix))as(-> & ->).
apply(YgX s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
assert(Bounds:88<=w2n ws /\w2n ws+40<=w2n bs).
{ destruct Live as(hp & _ & _ & _ & Base & _ & (_ & Sl) & _ & A & _).
destruct Placed as(u & v & _ & tab & _ & _ & _ & _ & SlotWs & Bound & _).
unfold Yj in Sl;rewrite SlotWs in Sl;injection Sl as Id;rewrite Id in Bound.
change sourceBase with 2701131776 in Base;lia. }
assert(Roof:w2n bs<=scratchStart).
{ destruct Prefix as(_ & _ & _ & h & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n h<=scratchStart)in Max;lia. }
intros q Lq Hq.
refine(YitN s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After main sys t lower ev rec ws
M(proj1 St)Site Fetch Fr Gap(Ycz s ev rec St)Roof Time _(Band ws(proj1 Bounds)(proj2 Bounds)Work)Run q ltac:(lia)Hq).
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Y5C start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init & Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(YdrY s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(YdrO input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(YdrT input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(YdrV input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(YdrQ input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(YdrP input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End Qdw3.

Module Qdw4.
Import asm.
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
Import QjY Qaht QaCM Qamx Qas QY QT QU QcK QZ QaD QQ QbS Qab Qbq Qao QJ QbW QnA QN Qaq Qar Qa3 QbTl Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>YmK o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

Lemma YitP ws(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yqz x z ws bs.
Proof.
intros M B At Here En Run Low End.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N & Ix & LF & LH).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(Yxf y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj y ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj y msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & _ & Warm & Gr & _).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_ & Slot) & _).
change(Yj y msg 152=Word(Yv peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(Ya6 y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
assert(Away:Yat(fun c len=>c=(n2w 88:word 64) /\len=w2n bs+80-88)a).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
left;left;right;right;right;right;right;split;reflexivity. }
intros q L U.
refine(YcFe y z ev hp a _ v(n2w 88)(w2n bs+80-88)Mx Act
(conj(Yca y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run
ltac:(now change(w2n(n2w 88:word 64))with 88)
ltac:(lia)ltac:(change(w2n(n2w 88:word 64))with 88;lia)
(proj1(YeZ _ _)Away _ _(conj eq_refl eq_refl))q _).
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Warm.
End Qdw4.

Module Qdw5.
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
Import QJn QjY Qaht QE0 QTC QS3 QeD Qb9 Qamx Qvg Qcjv Qiw Qht QeH Qas QT Qah QU Qau Qan QaK QaU Qaj Qba Qnl QaD Qzu Qb4 Qbk QQ Qa6 Qab Qai Qc8 Qaf Qao Qs2 QJ Qcn Qac Qag Qaa QN QdY Qa3 QG Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YjJI ws input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Ycv bs tx msg fence first en sender ->YcL bs recipient ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Yba start ws ->Yqz en t ws bs.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Low Top Work.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlI;lia).
assert(Order:Yah block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(proj2(proj2(Yhjv ws sys input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient
D Sys Site Low Top Work Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0))).
Qed.

Theorem Yis9 ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
88<=w2n ws ->w2n ws+40<=w2n bs ->Yba boot ws ->Yqz x z ws bs.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Low Top Work.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yeb s h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YasQ input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
exact(YjJI ws input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Layout U P Call Bound
(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl(YgF x y bs tx msg fence first key(Ya1 x y bs tx msg fence first eq_refl)SR)RR
Low Top Work).
Qed.
End Qdw5.

Module Qdw6.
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
Import QjY Qaht QHw QayS QbzR QaCL Qax4 Q1H QaA9 QeD Qamx Qvg Qiw Qas QY QT Qah Qce Qan QaK Qf7 QaE Qaj QaD QQ Qa6 QbS Qab Qai Qao QJ Qac Qaa QN QdY Qa3 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YisI ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Yqz x z ws bs.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YIK input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.

destruct(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo boot ev kb Layout Good Ev)
as(w & item & L0 & Placed & Gap0 & Seed & Pref0).
destruct(Old w item L0 Placed Gap0 Seed Pref0)as(_ & _ & _ & _ & hp & old & fresh & warm & (H & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q Low Top.
refine(YXr input ctxt initial k y z ev hp v q D M0
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex H Max ltac:(lia)_ Call).
refine(YbPI s y ev rec l q Packet Fr Slot Header _ _).
- change(w2n hp<=scratchStart)in Max;lia.
- intros data cap Data Size Small Heap.
destruct(proj1(proj1 Good)ev Ev l data cap Slot Data Size Small Heap)as(Above & _);left;lia.
Qed.
End Qdw6.

Module Qdw7.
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
Import QjY Qay7 QaEg QaH2 QbYl Qaht QHw QayS QaE7 Qax4 QauF Q1H Qa8v QaA9 QaFF QeD Qb9 Qa8w Qamx Qvg Quw Qiw QdP Qas QcA QY QT Qah QBm Qce Qan QaK Qap Qf7 QaE Qaj QaD QBT QQ Qh3 Qa6 QbS Qab Qai Qbq Qao QJ Qac QeX Qaa QmP QN QdY Qa3 QG QcZ Qhz Qad Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YipQ {F} ws(start s h x t:state 64 F)pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:
let Q:=fun u=>YmK s u bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YD s ev ->Yb1 s x bs tx msg fence first ->Q x ->
mapped h ->YD h ev ->YG ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Ycp s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->
forall a,Yxm s tab ev a ->memory x a=memory s a) ->
Yf4 x ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
Yqz x t ws bs.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx(tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here(vs & Args & Look & Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs At))Ev)as Eu.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(YYK _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(Yfo _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QdP.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yf3 136)=Some(ValWord d))in Arg.
rewrite(YeC x ev 136 tab Eu(Yca x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YFd s x y tx msg Step(YLg x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:Yo y cursor)by exact P.
destruct(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet Es)
as(w & item & L0 & Placed & Gap0 & Seed & Prefix).
destruct(Old w item L0 Placed Gap0 Seed Prefix)as(_ & _ & _ & _ & ptr & old & fresh & warm & (Now & _ & _ & BT & TF & FM & MF & FH & _) & _).
intros a Low Top.
refine(YbFv s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run
_ _).
- exists ptr;split;[exact Now|lia].
-
intros base len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own & Above);left;lia.
Qed.

Theorem YisF ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
Yq4 msg tx s ->YfO s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Yqz x z ws bs.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb1 s x bs tx msg fence first).
{ refine(YazO h x site args(fun u=>Yb1 s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yiz u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(YacG input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YIK input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).

pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(Yayg input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header
(YeA s u y _ _ _ _ _ Pre(Ya1 u y _ _ _ _ _ eq_refl))R). }
destruct(Ybjh input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>YYt input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(YipQ ws boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v
Before After Layout Good Ev Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End Qdw7.

Module Qc1R.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qcjc Qc1Q Qaht Qcjl Qcjk Qcjd Qcjj QcuM Qcje QauF Qf3 Q1H QvN QeD Qvg Quw Qas QY QT Qfq Qan QaK Qaj QaD QQ Qa6 QbS Qab Qai QJ Qcn QN QG.
Import Qdw3 Qdw4 Qcju Qdw5 Qdw6 Qdw7.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>YmK s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem Yitp input ctxt s0 k sys t lower root stack ev rec tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yq4 msg tx s ->YfO s tx ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->
eval s Yan=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->
Yefn s t bs.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run.
refine(Yitq s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l a b D Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run _).
intros ws Low Top Work.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Y5C start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init & Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(YitP s bs pl rows n bo arr tx log buf msg fence first Before After ws
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low Top).
- exact(Yist ws input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Low Top Work).
- exact(YisP ws input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Low Top Work).
- exact(Yis9 ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Low Top Work).
- exact(YisI ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(YisF ws input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End Qc1R.

Module QaFG.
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
Import QaA QGw QY QT QU QEb QZ QaD Qge QQ QbW Qjo Qmy Qbf QaG QN Qaq Qar Qatu QaO Qad Qbm QaT.
Import Qa9 Qac Qbb Qcd QeE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Definition YWu(bs tx msg base:word 64)off:Prop:=
(base=bs /\off=72) \/ (base=tx /\ (off=8 \/off=40)) \/
(base=msg /\ (off=152 \/off=160)).

Definition Y8J {F}(s t:state 64 F)bs tx msg:Prop:=
forall base off,YWu bs tx msg base off ->
Yj t base off=Yj s base off /\
forall h r,Yj s base off=Word(Yv r) ->YaM s h r ->YaM t h r.

Lemma YakT {F}(s u t:state 64 F)bs tx msg:
Y8J s u bs tx msg ->Y8J u t bs tx msg ->Y8J s t bs tx msg.
Proof.
intros A B b i P;destruct(A b i P)as(E & H);destruct(B b i P)as(D & G).
split;[now rewrite D|intros h r Slot R;apply G;[now rewrite E|exact(H h r Slot R)]].
Qed.

Lemma Yc3Z {F}(s t:state 64 F)bs tx msg:
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->Y8J s t bs tx msg.
Proof.
intros E D B b i _;split;[unfold Yj;now rewrite E|].
intros h r _;exact(Yhs s t h r E D B).
Qed.

Lemma YaoB {F}(s t:state 64 F)bs tx msg:
Yl t=Yl s ->Y8J s t bs tx msg.
Proof.
intro E;apply Yc3Z;[exact(f_equal(@memory _ _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)].
Qed.

Lemma YaX2 {F}(s:state 64 F)bs tx msg old fresh warm base off h r hp owns:
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->
List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns((old++fresh)++warm) ->
YWu bs tx msg base off ->Yj s base off=Word(Yv r) ->YaM s h r ->
List.In r old \/ (List.In r fresh /\exists spec,List.In spec tx_rows /\record_offset spec=off /\base=tx) \/List.In r warm.
Proof.
intros B T W G P Slot Tr.
assert(Find:forall specs items spec,
List.Forall2(YaP s base)specs items ->List.In spec specs ->record_offset spec=off ->
(forall q,List.In q items ->List.In q((old++fresh)++warm)) ->List.In r items).
{ intros specs items spec Bind Member Off Inc.
destruct(Ybg _ _ _ _ spec Bind Member)as(pre & q & rest & Eq & Binding).
assert(I:List.In q items)by(rewrite Eq;apply in_elt).
pose proof(proj2(proj1 Binding))as Read;rewrite Off,Slot in Read;injection Read as Same.
now rewrite(Ya6 s h hp r q(proj1 Tr) (proj1(proj1 G q(Inc q I)))Same). }
destruct P as[(-> & ->)|[(-> & D)|(-> & D)]].
- left;apply(Find _ _ YaC B);[apply in_or_app;right;now left|reflexivity|].
intros;apply in_or_app;left;apply in_or_app;auto.
- right;left.
assert(Spec:exists spec,List.In spec tx_rows /\record_offset spec=off).
{ destruct D as[->| ->];[exists(Build_record_table 8 20 24 32)|exists(Build_record_table 40 52 56 8)];split;[cbn;auto 10|reflexivity|cbn;auto 10|reflexivity]. }
destruct Spec as(spec & I & E);split;[|exists spec;auto].
apply(Find _ _ spec T I E);intros;apply in_or_app;left;apply in_or_app;auto.
- right;right;destruct D as[->| ->];
[apply(Find _ _(Build_record_table 152 20 24 4)W)|apply(Find _ _(Build_record_table 160 52 56 4)W)];
[cbn;auto|reflexivity|intros;apply in_or_app;auto|cbn;auto|reflexivity|intros;apply in_or_app;auto].
Qed.
End QaFG.

Module QaJW.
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
Import QaA QGw QY QT QU QEb QZ QaD Qge QbW Qjo Qmy QaG Qaq Qar Qatu QaO Qbm QaT.
Import QaFG Qf8 Qbc Qaz Qa9 Qbb Qcd QeE.
Import Qd6 QaLU QPb Qas QeL Qap Qbr QQ Qer Qcf Qac Qbf QN QBl Qad.
Import QaOF Qbzv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.


Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:= (fun s:state 64 F=>Yak s bs pl rows n bo arr tx log builder msg fence first).
Definition YaJi(s t:state 64 F):=RM t /\Y8J s t bs tx msg.
Lemma YaX3(s t:state 64 F):RM s ->Yl t=Yl s ->YaJi s t.
Proof. intros R E;exact(conj(proj1(YaQw bs pl rows n bo arr tx log builder msg fence first s t R E))(YaoB s t bs tx msg E)). Qed.
Lemma YcvB(s u t:state 64 F):YaJi s u ->YaJi u t ->YaJi s t.
Proof. intros(_ & A)(B & C);exact(conj B(YakT s u t bs tx msg A C)). Qed.

Lemma Yabc(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YaJi s t.
Proof.
intros(top & old & fresh & warm & Ptr & _ & _ & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & W & Group & _)R
H D B Keep;split;[exact R|intros base off P].
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold Yj;apply Keep;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]];
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(Yed s t h r Tr D B).
pose proof(YaX2 s bs tx msg old fresh warm base off h r hp _ Bl Tx W Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b size Seg)as(_ & _ & End).

pose proof(YaoZ s bs pl rows n bo arr tx log builder fence first hp _ r b size Group I Seg)as Low.
unfold YA in Cell;apply Keep;lia.
Qed.
End Steps.

Import ListNotations.
Section Steps.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation E:=(@YaJi F bs pl rows n bo arr tx log builder msg fence first).

Lemma YeRn(o s t:state 64 F):
Yl t=Yl s ->E o s ->E o t.
Proof.
intros Frame A.
exact(YcvB bs pl rows n bo arr tx log builder msg fence first o s t A
(YaX3 bs pl rows n bo arr tx log builder msg fence first s t(proj1 A)Frame)).
Qed.

Lemma YcvA(o s t:state 64 F):
E o s ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k(map strlit["heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->E o t.
Proof.
intros A D B K W.
pose proof(proj1 A)as(hp & _ & _ & _ & H & Al & Max & _).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply W;change(w2n hp<=scratchStart)in Max;lia).
pose proof(YTM s t bs pl rows n bo arr tx log builder msg fence first hp hp(proj1 A)H
ltac:(unfold Yo;rewrite K by(cbn;tauto);exact H)Al(conj(N.le_refl _)Max)
(K(strlit "bs")ltac:(cbn;tauto)) (K(strlit "ts")ltac:(cbn;tauto))D B Keep)as R.
refine(YcvB bs pl rows n bo arr tx log builder msg fence first o s t A
(Yabc bs pl rows n bo arr tx log builder msg fence first s t hp(proj1 A)R H D B _)).
intros a _;exact(Keep a).
Qed.

Lemma YgCX(o s t:state 64 F):Yk5 s t ->E o s ->E o t.
Proof.
intros(G & D & B & W)A;refine(YcvA o s t A D B _ W);intros;now rewrite G.
Qed.

End Steps.
End QaJW.

Module Qbuj.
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
Import QaA QGw QY QT QU QEb QZ QaD Qge QQ QbW Qjo Qmy Qbf QaG QN Qaq Qar Qatu QaO Qad Qbm QaT.
Import Qa9 Qac Qbb Qcd QeE.
Import QaFG QaJW Qgf QaI QbA.
Import Qazm QmD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.



Lemma Yj8Y {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Y8J s t bs tx msg ->memaddrs t=memaddrs s ->
YI3 s bs tx msg ->YI3 t bs tx msg.
Proof.
intros(h0 & _ & _ & _ & H0 & _)R P Dom
((hc & c & _ & Sc & Rc & Wc) & ((ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & Aa & Ak).
pose proof R as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Group & _).

assert(Move:forall base off h r,YWu bs tx msg base off ->
Yj s base off=Word(Yv r) ->YaM s h r ->
Yj t base off=Word(Yv r) /\YaM t hp r).
{ intros base off h r Kind Slot Tr.
destruct(P base off Kind)as(E & Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite <-E in Slot.
pose proof(YaX2 t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }

exact(conj Slot(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,YWu bs tx msg msg off ->Yjr s msg off ->Yjr t msg off).
{ intros off K L stop Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(L h0 H0)as(r & Slot & Tr);exists r;exact(Move msg off h0 r K Slot Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold YWu;auto 6) (proj2 Sc)Rc)as(S & T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+ destruct(Move tx 8 ha a ltac:(unfold YWu;auto 6) (proj2 Sa)Ra)as(S & T).
exists hp,a;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|exact(conj T Wa)]].
+ destruct(Move bs 72 hb b ltac:(unfold YWu;auto 6) (proj2 Sb)Rb)as(S & T).
exists hp,b;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|exact(conj T Wb)]].
- apply Link;[unfold YWu;auto 6|exact Aa].
- apply Link;[unfold YWu;auto 6|exact Ak].
Qed.
End Qbuj.

Module QaCo.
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
Import QaA QGw QY QT QU QEb QZ QaD Qge QQ QbW Qjo Qmy Qbf QaG QN Qaq Qar Qatu QaO Qad Qbm QaT.
Import Qa9 Qac Qbb Qcd QeE.
Import QaFG QaJW Qgf QaI QbA.
Import Qazm QmD.
Import Qbuj QbJC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Definition YnO {F}(origin x:state 64 F)bs tx msg:Prop:=
YI3 x bs tx msg /\
forall off,off=152 \/off=160 ->Yj x msg off=Yj origin msg off.

Lemma pinned_frame {F}(origin x y:state 64 F)bs tx msg:
Yl y=Yl x ->YnO origin x bs tx msg ->YnO origin y bs tx msg.
Proof.
intros E(R & K);split;[exact(Ydjg x y bs tx msg E R)|].
intros off I;change(Yj(Yl y)msg off=Yj origin msg off);rewrite E;exact(K off I).
Qed.

Lemma Y34 {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Y8J s t bs tx msg ->memaddrs t=memaddrs s ->
YnO origin s bs tx msg ->YnO origin t bs tx msg.
Proof.
intros A B P D(R & K);split;[exact(Qbuj.Yj8Y s t bs pl rows n bo arr tx log builder msg fence first A B P D R)|].
intros off I;rewrite(proj1(P msg off(or_intror(or_intror(conj eq_refl I)))));exact(K off I).
Qed.
End QaCo.

Module Qc1S.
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
Import QaA Qb9 Qa63 QT Qah QU QRN QeO Qce QaK QbF Qap QaE QaV QQ Qbp QaH Qcf QJ QfY Qac Qni QiU QaG QmP QN QEZ Qatl Qay QhH.
Import QaCo QaJW.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.


Lemma Yg7p {F} (op:N) (Kind:List.In op Yapf)main(start a out:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
Ya0 a ev rec ->reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
let Q:=fun y=>(Yak y bs pl rows n bo arr tx log builder msg fence first /\YnO a y bs tx msg) /\YD y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybd y in
(forall h y r,reached main start(Yh(Yt8 op))h ->
Yl h=Yl a ->evaluate(Yh(Yt8 op),h)=(r,y) ->Yaf r ->
(Yak y bs pl rows n bo arr tx log builder msg fence first /\YnO a y bs tx msg)) ->
evaluate(Yz,a)=(None,out) ->YnO a out bs tx msg /\YD out ev /\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros Live Site Fetch M Fe Gap Low Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(I & St).
split.
{ exact(conj(Ycd x y bs pl rows n bo arr tx log builder msg fence first SF(proj1 I))
(pinned_frame a x y bs tx msg SF(proj2 I))). }
unfold YD,Ybd in *;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yt8 op))h ->
Yl h=Yl a ->evaluate(Yh(Yt8 op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YD in *.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow(Yh(Yt8 op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Yt8 op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en z op _ _ ret(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en z op _ _ exn(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))as(I & E & C & _);exact(conj(proj2 I)(conj E C)).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YsT entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D & _ & B & _).
assert(Qu:Q u).
{ split.
- destruct(YcvA bs pl rows n bo arr tx log builder msg fence first z z u
(YaX3 bs pl rows n bo arr tx log builder msg fence first z z(proj1 Qz)eq_refl)D B
ltac:(intros name I;apply Keys;cbn in I;cbn;tauto)ltac:(intros p H0;apply Words;lia))as(Ru & Peers).
exact(conj Ru(Y34 a z u bs pl rows n bo arr tx log builder msg fence first(proj1 Qz)Ru Peers D(proj2 Qz))).
- destruct(Ynl entry u ev rec err v[strlit "ev";strlit "cur_cont";strlit "evm_empty"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(K & _).
split;[unfold YD;rewrite K by(cbn;auto);exact Ez|].
split;[rewrite K by(cbn;auto);exact Cz|].
destruct Bz as(w & W0);exists w;rewrite K by(cbn;auto);exact W0. }
destruct(Pcl u out End Qu)as(I & E & C & _);exact(conj(proj2 I)(conj E C)).
Qed.
End Qc1S.

Module Qdw8.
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
Import QaLP Qaht QHw QazL Qtj Qpa QbM Qas QT Qah QU QRN QeO QfF Qce QaK QbF Qap QaE QaD QaV QQ Qbp Qab QaH Qcf Qao QJ QaW Qac Qni QiU QN QEZ Qatl Qa3 Qay.
Import Qazm QaCo QaJW Qc1S QaG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>YmK s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

Context(head:state 64 F)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation Inv:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(F:=F)).
Local Abbreviation Both:=(fun x=>Inv x /\Step x).

Definition YisB main(start:state 64 F)lower:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YLi ->lreach opcode h site x ->YJ site f args ->Both x ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Both z /\Yqj x z bs tx msg.

Theorem Yisz main(start t:state 64 F)lower ev rec:
mapped start ->Ya0 s ev rec ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
lower<=clock(snd(evaluate(main,start))) ->YisB main start lower ->
(forall x,Step x ->Yak x bs pl rows n bo arr tx log builder msg fence first) ->
Inv s ->evaluate(Yz,s)=(None,t) ->Inv t /\Yqj s t bs tx msg.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Writers Tables Initial Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,y) ->Yaf r ->Both y /\Yqj s y bs tx msg).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YbdW h y ev(fun u=>Both u /\Yqj s u bs tx msg)r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z Mx Move((Gx & Old) & Re);split.
2:{ refine(YyU s x z bs tx msg Re _).
pose proof(YgCX bs pl rows n bo arr tx log builder msg fence first x x z Move
(YaX3 bs pl rows n bo arr tx log builder msg fence first x x(Tables x Old)eq_refl))as(Rz & Peers).
intros Rx;exact(Y34 x x z bs pl rows n bo arr tx log builder msg fence first
(Tables x Old)Rz Peers(proj1(proj2 Move)) (conj Rx(fun _ _=>eq_refl))). }
split.
+ exact(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Move Gx).
+ exact(Y5P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
- intros site f args x p ls rt v z Name At Here(Px & Re)En Call0 Bound.
destruct(Writers h site f args x p ls rt v z Hit Eq Name At Here Px En Call0 Bound)as(Pz & Ext).
exact(conj Pz(YyU s x z bs tx msg Re Ext)).
- split;[|exact(Yx8 s h bs tx msg Eq)].
split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Initial)|].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq);intros ws item L _ _ Rows Cache;exact(conj Rows Cache). }
set(op:=255)in Fetch.
assert(Kind:List.In op Yapf)by(right;now left).
split.
2:{ intros Rs.
refine(proj1(Yg7p op Kind main start s t ev rec bs pl rows n bo arr tx log builder msg fence first
Live Site Fetch M Fe Gap Lo _ Call)).
intros h y r Hit Eq Run Good.
destruct(Body h y r Hit Eq Run Good)as((_ & Old) & Ext).
exact(conj(Tables y Old)(Ext Rs)). }
set(Q:=fun y:state 64 F=>Inv y /\YD y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybd y).
set(en:=YaY s(n2w op)).
pose proof(Yis main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W & St).
split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y SF W)|].
unfold YD,Ybd in *;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yt8 op))h ->
Yl h=Yl s ->evaluate(Yh(Yt8 op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(proj1(proj1(Body h y r Visit Eq Eval Good)))|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YD in *.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow(Yh(Yt8 op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Yt8 op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en z op _ _ ret(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en z op _ _ exn(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & _);exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(set_locals(locals s)z)eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Exec & Fin).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YsT entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom & _ & Be & _).
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last t Fin).
refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z last Mz Dom Be Keys _ _ Qz).
+ set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao(Yae true)allow _(Ymd,entry)(proj1 Mz)_ _ _ Exec);vm_compute;reflexivity.
+ intros q Bound;apply Words;lia.
Qed.
End Layout.
End Qdw8.

Module QcIF.
Import asm.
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
Import Qnr QaB QjY Qtj Qpa QcsT Qasz Qas QY QT QU QE7 QcK QZ Qap QaE QQ QbS Qbq Qac QbA Qbs QnA QN Qar QcZ Qhz Qad Qcd Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Lemma Yhnh {F}(head s t:state 64 F)ev r hp addr ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
YG ev ->mapped s ->YD s ev ->Yj s ev 168=Word(Yv r) ->
YaM s hp r ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
Yj s msg 152=Word(Yv r) ->w2n Yy<=w2n addr ->w2n addr+Yas r<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr Run S152 High Fit Before Low O After Init.
set(tab:=Yv r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybo.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s ev 168(Y8(memory s)ev 168)Ev D(Ybo s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t(eq_trans EndFrame Inner)).
exact(Ydji head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp addr(n2w 1)rv Men
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)Before Low O After(or_introl S152)
(Yhs s en hp r eq_refl eq_refl eq_refl Row)Hp(or_intror(conj High Fit))eq_refl eq_refl eq_refl SetCall).
Qed.

Lemma YlJn {F}(head s t:state 64 F)ev r hp addr c ret bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
YG ev ->mapped s ->YD s ev ->Yj s ev 168=Word(Yv r) ->
YaM s hp r ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->
evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
Yj s msg 152=Word(Yv r) ->w2n Yy<=w2n addr ->w2n addr+Yas r<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros Fr M Ev S168 Row Hp Lim Addr C Run S152 High Fit Before Low O After Init.
change(evaluate(Seq(If YId YXa panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaB(If YId YXa panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:Yl t=Yl u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t EndFrame).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YId eval]in Guard;unfold Ya in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(YcW s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin u Inner).
exact(Yhnh head en fin ev r hp addr rv bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Ev S168(Yhs s en hp r eq_refl eq_refl eq_refl Row)
Hp Lim eq_refl WCall S152 High Fit Before Low O After(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact Init.
Qed.

Lemma Yfsn {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b c ck head buf cell dir floor packet stop:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YK3 ck,s)=(None,t) ->
w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros M(N & Ix & LF & LH)Addr C E Before Low O After Init.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(Yxf s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YcW s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z t Ft).
exact(YlJn head en z ev a hp(ev+n2w 240)%w c rv bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Fr M Act S168
(Yhs s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body S152 Hi ltac:(now rewrite Bytes)
Before Low O After(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl Init)).
Qed.
End QcIF.

Module Qdw9.
Import asm.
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
Import QjY QaCM Qtj Qpa QcIF Qas QY QT QU QcK QZ QaD QQ QbS Qab Qao QJ QnA QN Qar Qa3 Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.

Lemma YitQ(head h x z:state 64 F)cell dir floor packet stop root stack ev rec tail l a b site args body ls rt v:
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
w2n log<=floor ->w2n log<=w2n arr+128 ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros M B At Here En Run Low Ord Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N & Ix & LF & LH).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(Yxf y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj y ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj y msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
exact(Yhnh head y z ev a hp _ v bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)Before Low Ord ltac:(lia)
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Old)).
Qed.
End Warm.
End Qdw9.

Module Qdxa.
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
Import Qi7 QjY QhC Qaht QazL QaZ8 QbOU Q1H QJ3 Qtj QeD Qb9 QbYi Qpa Qvg Qiw Qas QT QU Qan QaE Qaj QaD Qhk QQ Qa6 Qab Qai Qao QJ Qac Qaa QN Qa3 QG QdZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem YisQ input ctxt s0 k sys head cell dir floor packet stop(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>YmK o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yl h=Yl o ->Ycx bs tx msg fence first o ev ->Yah bs tx ->
lreach opcode h site x ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->
Yfj o bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(Y8K input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
intros Packet PL O BA Low SP Nib OriginHead Gx.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
destruct(Y5n o bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet
ltac:(unfold YD;rewrite <-(f_equal(@globals 64 _)Eq:globals h=globals o);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))))as(ws & item & items & Placed & Gap & Seed & Prefix).
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old
ws item items Placed Gap Seed Prefix)as(Rows & Cache).
destruct Key as[Sep|New].
- assert(Mode:YdQ y bs tx key).
{ destruct Sep as[LowKey|Hi];[exact(Yog y bs pl rows n bo arr tx log builder msg fence first key I LowKey)|now left]. }
destruct(YfL y bs tx key(proj2(proj2 I))Mode)as(Kp & Kb).
exact(YbbC input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key v
D M0 Sys Path U P Gy PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb A Run Bound).
- destruct(YkJ y bs tx msg fence first key
(Yb2 x y _ _ _ _ _ _(Ya1 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I)))as(Tx & Bl).
refine(proj1(YbOl input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key v
D M0 Sys Path U P Gy _ PL Before After O BA Low SP Nib OriginHead Tx Bl A Run Bound)).
destruct Rows as(prior & (rn & State) & Floor);exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End Qdxa.

Module Qc1T.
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
Import Qi7 Qbe QjY QjB QaLP Qaht QazL QaCM Qh0 Q1H QbS3 Qtj Qpa Qvg Qiw Qas QT QU Qan Qp7 QZ QaE Qaj QaD Qhk QQ QbS Qab Qai Qao QJ QaW Qac Qaa QN Qa3 QG QdZ Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Theorem Yfo8 input ctxt s0 k sys head cell dir floor packet stop(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun x:S=>YmK o x bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YdG en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->(w2n Yy<=w2n target /\w2n target+20<=dimword 64) ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->
(exists ws item items,Yb7 o ws bs /\YcOi o bs pl bo tx log msg fence items item /\
Ybs o bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items /\
YbB o ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(YaN _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(Yh2 en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfL x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp & Kb).
intros(ws & item & items & Placed & Gap & Seed & Prefix)PL O BA Low SP Nib OriginHead Init.
assert(Mid:Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y).
{
destruct(layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After en x eq_refl Live
ws item items Placed Gap Seed Prefix)as(Rows & Cache).
exact(proj1(YbnT input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first(n2w 0)address lo items target _
D M0 Sys At U P(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en x eq_refl Init)
Rows PL Before After O BA Low SP Nib OriginHead Kp Kb eq_refl B ltac:(lia))). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
apply(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y _ My);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.

Theorem Yisu input ctxt s0 k sys head cell dir floor packet stop(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=fun y:S=>YmK o y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yl h=Yl o ->lreach opcode h site x ->YJ site(strlit "is_account_alive")args ->
QJ.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->
Yfj o bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq At Here En Run Old Packet PL O BA Low SP Nib OriginHead Init.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(YaJ _ _ _(proj1 B))as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(Yfo8 input ctxt s0 k sys head cell dir floor packet stop y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout
(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)
eq_refl(conj Hi Fit) (layout_same o bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Run
(Y5n o bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet
ltac:(unfold YD;rewrite <-(f_equal(@globals 64 _)Eq:globals h=globals o);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))))
PL O BA Low SP Nib OriginHead(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Init)).
Qed.
End Qc1T.

Module QbDp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QaO Qad QaI Qaq QZ QY.
Import Qcuk Qpa QdL.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qaq.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qaz.
Import Qar Qbm.
Import Qcd QaA.

Import QrT.
Import Qjc QbW QeE.
Import Qbb.
Import Qa9.
Import QeR.
Import QdL Qaq.
Import QmD.
Import Qazm Qbf QaG Qcb Qac0.
Lemma Yb2p {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
Yo t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->
Yqj s t bs tx msg.
Proof.
intros Lay Pt Grow D B K Reads;split.
- refine(YfEj s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Pt Grow D B Reads _).
intros a[I|[I|[I|(r & b & len & In & Peer & Seg & C)]]];apply K;
[now left|right;now left|right;right;now left|right;right;right;exists r,b,len;auto].
- pose proof Lay as(_ & _ & _ & _ & _ & _ & Fit & Top & _).
pose proof(w2n_lt hp).
intros i I;unfold Yj;apply K;right;right;left;unfold YA.
destruct I as[->| ->];rewrite Yq by lia;lia.
Qed.
End QbDp.

Module Qdxb.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qig QcH Qaht Qcur QbeE QaFT QcaT QbOX QbzR QaBF Q1H Qa63 Qvg Qas QY QT Qah Qa2 Qap Qf7 QaE QaD QdL QQ Qab QJ QmP QN Qaq QG Qad.
Import QZ Qtj Qbt0 QaCL QbM QlT Qeu QtA.
Import QbDp Qpa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

Theorem YizP input ctxt s0 k head cell dir floor packet stop s x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->
YG ev ->YD s ev ->YD x ev ->Ycp s ev rec ->
Yj s ev 88=panSem.Word l ->Yadw s x ev ->
w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YYk s x bs pl rows n bo arr tx log builder msg fence first ->
Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\Yqj x t bs tx msg.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Layout Packet Pres Old Run PL BO(Pair & (Warm & Fields) & Early).
destruct(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet E)
as(ws & item & L & Placed & Gap & Seed & Prefix).
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
pose proof Cache as(Cx & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(H & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(Y9r x t _ hp ret(or_introl eq_refl)Mx H Align Lim Run)as(top & Pt & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))
by exact(YbD _ _(Ybw(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))
by exact(YbD _ _(Ybw(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Keep:forall a,Y5W bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(YcO9 input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm
D M Visit Fr E Ex Live Slot Head After(proj1(proj1 Packet)ev E) (Pres(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))))Lay Cell Run). }
assert(Low:forall a,w2n a+8<=w2n fence ->memory t a=memory x a).
{ intros a Small;refine(YXr input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Lim ltac:(lia)_ Run).
refine(YbPI s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Lim;lia.
- intros data cap Data Size SmallCap Heap.
pose proof(proj1(proj1 Packet)ev E l data cap Slot Data Size SmallCap Heap)as(Above & _);left;lia. }
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory x a)
by(intros a I;exact(Keep a(or_introl I))).
split;[|exact(Yb2p x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt(proj1 Span)Dom Byte LK)].
split.
- refine(YbbD x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span Bs Ts _ _ Dom Byte Low LK).
+ exact(YbD _ _(Ybw(strlit "bal_accounts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
+ intros[].
* exact(YbD _ _(Ybw(strlit "bal_idx_stor")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
* exact(YbD _ _(Ybw(strlit "bal_idx_accts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
- pose proof(w2n_lt hp);split.
+ split.
* apply(YqU x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(Yhg x t tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply LK;right;left;unfold YA;rewrite Yq by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.
End Qdxb.

Module Qdxc.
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
Import QjY Qaht QHw QazL QayS QaE7 Qdxb Qtj Qax4 Q1H QaA9 QeD Qb9 Qvg Qiw Qas QY QT Qah Qce Qan QaK Qf7 QaE Qaj QaD QQ Qa6 QbS Qab Qai Qao QJ Qac Qaa QN QdY Qa3 QG.
Import QbDp Qpa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YisJ input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->
QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x -> Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\Yqj x z bs tx msg.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old PL BO Gx.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YIK input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.

pose proof(YacG input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YBH h x site args At Here))as Rel.
refine((fun result=>conj(proj1 result)(YyU x y z bs tx msg(Yx8 x y bs tx msg eq_refl)(proj2 result)))
(YizP input ctxt initial k head cell dir floor packet stop s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb
D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Layout Good _
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Call PL BO(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))).
intros _ owns Rt;exact(Ya1 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
Qed.
End Qdxc.

Module Qc1U.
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
Import alignment.
Import SourceSemantics Parameters.
Import QcH Qaht QbOX Qf3 QaBF Q1H QGm Qvg QDP Qas QoU QaE QaD Qj8 QdL QeX QaG QmP QaR QN Qaq Qad.
Import QY QZ Qtj Qbt0 QbM QlT Qeu QtA QQ.
Import QbDp Qpa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.

 
Theorem Ygzf {F} head cell dir floor packet stop(start s x t:state 64 F)ev bs pl rows n bo arr tx log buf address msg fence first lo kb
(X:word 64->N->Prop)cursor top:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
YD s ev ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
Step x ->Yo x cursor ->Yo t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->
memaddrs t=memaddrs x ->be t=be x ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae true;Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
(forall base len,X base len ->YcJ s ev base len /\w2n msg+176<=w2n base /\
exists owns,YZ x bs tx msg fence first owns /\owns base len) ->
(forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->
memory t a=memory x a) ->mapped x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\Yqj x t bs tx msg.
Proof.
intros builder Step E After Layout Packet Old Ptr Pt Al Span Dom Byte Keys Owned Frame Mx PL BO(Pair & (Warm & Fields) & Early).
destruct(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet E)
as(ws & item & L & Placed & Gap & Seed & Prefix).
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
pose proof Cache as(Cx & Apart & KeyBuf & hp & old & fresh & warm & Lay & Sep).
pose proof Lay as(Hp & Align & Lim & BT & TF & FM & F4 & F5 & BG & TG & L1 & L2 & L3 & Gr & _).
assert(cursor=hp)by(unfold Yo in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs")ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts")ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,Y5W bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(Ysq x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold YA in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_ & Above & owns & Rt & O).
destruct A as[A|J];[|unfold YA in J;lia].
destruct(YaZf x bs tx msg fence first owns data _ Rt O Above)as(h & old' & fresh' & warm' & H & B1 & B2 & B3 & Ready & Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybb x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(YZk x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(YZk x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(YZk x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
assert(Low:forall a,w2n a+8<=w2n fence ->memory t a=memory x a).
{ intros a Small;apply Frame;[lia|intros b k Seg;destruct(Owned b k Seg)as(_ & Above & _);left;lia]. }
assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory x a)
by(intros a I;exact(Keep a(or_introl I))).
split;[|exact(Yb2p x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm
Lay Pt(proj1 Span)Dom Byte LK)].
split.
- refine(YbbD x t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm
Mx Pair Lay Pt Al Span Bs Ts _ _ Dom Byte Low LK).
+ apply Keys;cbn;tauto.
+ intros[];apply Keys;cbn;tauto.
- pose proof(w2n_lt hp);split.
+ split.
* apply(YqU x t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
* apply(Yhg x t tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply LK;right;left;unfold YA;rewrite Yq by lia;lia.
+ intros a Hit;rewrite <-(Early a Hit);apply Low.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.
End Qc1U.

Module Qdxd.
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
Import Qay7 QaEg QbYl Qaht QHw QazL Q1H Qc1U Qtj Qb9 Qvg QdP QcA QY QT Qa2 QBm Qce Qap Qf7 QaE QaD QBT QQ Qh3 Qab Qbq Qao QJ QeX QjA QN QhU Qa3 QcZ Qhz Qad Qam.
Import QbDp Qpa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YipR {F} head cell dir floor packet stop(start s h x t:state 64 F)pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:
let Q:=fun u=>YmK s u bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
YD s ev ->Yb1 s x bs tx msg fence first ->Q x ->
mapped h ->YD h ev ->YG ev ->
Ycn s bs tx msg fence first((ev,rec)::tail) ->
Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
Ycp s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->
forall a,Yxm s tab ev a ->memory x a=memory s a) ->
Yf4 x ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x -> Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\Yqj x t bs tx msg.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx(tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here(vs & Args & Look & Tick)Run PL BO Gx.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs At))Ev)as Eu.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(YYK _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(Yfo _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QdP.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yf3 136)=Some(ValWord d))in Arg.
rewrite(YeC x ev 136 tab Eu(Yca x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YFd s x y tx msg Step(YLg x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:Yo y cursor)by exact P.
destruct(YF6(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top & Pt & More & Cap).
destruct(YYJ y t _ My(ex_intro _ cursor(conj Py A))Run Logic.I)as(q & Qp & Al);rewrite Pt in Qp;injection Qp as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
refine((fun result=>conj(proj1 result)(YyU x y t bs tx msg(Yx8 x y bs tx msg eq_refl)(proj2 result)))
(Ygzf head cell dir floor packet stop start s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb(Yef s ev)cursor top
Es After Layout Packet(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
Py Pt Al(conj More Cap)D Byte _ _ _ My PL BO(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(YbD _ _(Ybw(strlit "bs")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "ts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "bal_accounts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "bal_idx_stor")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+ exact(YbD _ _(Ybw(strlit "bal_idx_accts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
- intros base len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own & Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(Ya1 x y _ _ _ _ _ eq_refl owns(Pres owns Rt))Own).
- intros a Low Clear.
exact(YbFv s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret
H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run
(ex_intro _ cursor(conj Py Low))Clear).
Qed.
End Qdxd.

Module Qdxe.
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
Import QjY Qdxd Qtj QaH2 Qaht QHw QayS QaE7 Qax4 QauF Q1H Qa8v QaA9 QaFF QeD Qb9 Qa8w Qvg Quw Qiw Qas QY QT Qah Qce Qan QaK Qf7 QaE Qaj QaD QQ Qa6 QbS Qab Qai Qao QJ Qac Qaa QmP QN QdY Qa3 QG.
Import QbDp Qpa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YisG input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
Yq4 msg tx s ->YfO s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x -> Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\Yqj x z bs tx msg.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old PL BO Gx.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).

pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Yb1 s x bs tx msg fence first).
{ refine(YazO h x site args(fun u=>Yb1 s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yiz u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(YacG input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YIK input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).

pose proof(Yac _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yam _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvs Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(Yayg input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header
(YeA s u y _ _ _ _ _ Pre(Ya1 u y _ _ _ _ _ eq_refl))R). }
destruct(Ybjh input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>YYt input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(YipR head cell dir floor packet stop boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v
Before After Layout Good Ev Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call PL BO Gx).
Qed.
End Qdxe.

Module Qa8y.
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
Import QaA QGw QY QT QU QEb QZ QaD Qge QQ QbW Qjo Qmy Qbf QaG QN Qaq Qar Qatu QaO Qad Qbm QaT.
Import QaFG Qcd QeE.
Import Qbb Qa9 Qac QlY QfY QaI.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.






Lemma YfvD {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
forall base off, (base=tx /\ (off=8 \/off=40)) \/ (base=msg /\ (off=152 \/off=160)) ->
Yj t base off=Yj s base off /\
forall h r,Yj s base off=Word(Yv r) ->YaM s h r ->YaM t h r.
Proof.
intros R M Run base off Peer.
pose proof R as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & BG & _ & Bl & _).
assert(Mem:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ os YaC Bl Mem)as(pre0 & item0 & post0 & _ & (Slot & _)).
destruct(Yoj s t bs _ ret(proj1 M)BG Slot Run)
as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
pose proof(Ycd s en bs pl rows n bo arr tx log builder msg fence first Entry R)
as(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & Fit & Bs & Ts & Block & Tx & Warm & Group & ND & Bounds).
destruct(Ybg en bs _ old YaC Block Mem)as(pre & item & post & Eo & ((_ & Cell) & _)).
unfold Yj in Cell;rewrite(f_equal(@memory _ _)Entry:memory en=memory s)in Cell.
pose proof(proj2 Slot)as Field;unfold Yj in Field;rewrite Field in Cell;injection Cell as Id.
unfold Ya in T;rewrite Id in T.
assert(It:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Group item It)as(Ready & Away).
pose proof(YjU en fin hp item key(n2w 1)rv Ready H Lim Me T K V Body)as W.
assert(Keep:forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->memory t a=memory s a).
{ intros b len a Own C;destruct(Bounds b len Own)as(L & Size & End).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<- (f_equal(@memory _ _)Entry:memory en=memory s).
exact(W b len a L Size End(proj1(YeZ _ _)Away b len Own)C). }
split.
- unfold Yj;destruct Peer as[(-> & [->| ->])|(-> & [->| ->])].
+ apply(Keep tx 72);[left;right;split;reflexivity|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+ apply(Keep tx 72);[left;right;split;reflexivity|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+ apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros floor r S Tr.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(Yed s t floor r Tr D B).
assert(Bind:Yj en base off=Word(Yv r)).
{ unfold Yj;rewrite(f_equal(@memory _ _)Entry:memory en=memory s);exact S. }
assert(Side:List.In r fresh \/List.In r warm).
{
 
assert(Side:exists spec items,
(items=fresh \/items=warm) /\record_offset spec=off /\
exists specs,List.In spec specs /\List.Forall2(YaP en base)specs items).
{ destruct Peer as[(-> & [->| ->])|(-> & [->| ->])].
- exists(Build_record_table 8 20 24 32),fresh;split;[auto|split;[reflexivity|exists tx_rows;split;[now left|exact Tx]]].
- exists(Build_record_table 40 52 56 8),fresh;split;[auto|split;[reflexivity|exists tx_rows;split;[cbn;auto 10|exact Tx]]].
- exists(Build_record_table 152 20 24 4),warm;split;[auto|split;[reflexivity|exists message_access_rows;split;[now left|exact Warm]]].
- exists(Build_record_table 160 52 56 4),warm;split;[auto|split;[reflexivity|exists message_access_rows;split;[right;now left|exact Warm]]]. }
destruct Side as(sp & items & Which & Off & specs & Member & Rows).
destruct(Ybg _ _ _ _ sp Rows Member)as(p & q & rest & E & ((_ & Read) & _)).
assert(I:List.In q fresh \/List.In q warm)by(destruct Which as[->| ->];[left|right];rewrite E;apply in_elt).
assert(Iq:List.In q((old++fresh)++warm))by(destruct I;apply in_or_app;[left;apply in_or_app;auto|auto]).
rewrite Off,Bind in Read;injection Read as Eq.
rewrite(Ya6 en floor hp r q(proj1(YhL s en _ _ Entry Tr)) (proj1(proj1 Group q Iq))Eq);exact I. }
assert(Ir:List.In r((old++fresh)++warm))by(destruct Side;apply in_or_app;[left;apply in_or_app;auto|auto]).
assert(Ne:Yv item<>Yv r).
{ intro Same.
assert(Cut:(old++fresh)++warm=pre++item::(post++fresh++warm))by(rewrite Eo;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv pre)(map Yv(post++fresh++warm))(Yv item)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;right;apply in_or_app;auto. }
intros b len x Seg C.
destruct(proj1(proj1 Group r Ir))as(L & _ & St & Rep).
destruct(Ycu en hp _ _ _ _ Rep L St b len Seg)as(Low & Size & End).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<- (f_equal(@memory _ _)Entry:memory en=memory s).
exact(W b len x Low Size End(proj1(YeZ _ _)(proj2 Group item r It Ir Ne)b len Seg)C).
Qed.
End Qa8y.

Module QaYW.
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
Import QaA QGw QY QT QU QEb QZ QaD Qge QQ QbW Qjo Qmy Qbf QaG QN Qaq Qar Qatu QaO Qad Qbm QaT.
Import QaFG Qcd QeE.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.





 
Lemma YeND {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->
Yj s tx(record_offset sp)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key /\Ya s(strlit "value")value /\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
forall base off,YWu bs tx msg base off ->(off=8 \/off=40 ->record_offset sp<>off) ->
Yj t base off=Yj s base off /\
forall h r,Yj s base off=Word(Yv r) ->YaM s h r ->YaM t h r.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & Top & Fit & BG & TG & Block & Tx & Warm & Group & ND & Bounds)
Sp Field M T Body.
destruct(Ybg _ _ _ _ sp Tx Sp)as(pre0 & item & rest0 & Eq0 & Sl & _).
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;injection Read0 as ->.
assert(It:List.In item fresh)by(rewrite Eq0;apply in_elt).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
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

intros base off P Apart;split.
- unfold Yj;destruct P as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
+ apply(Owned bs 80);[left;left;left;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ apply(Owned tx 72);[left;right;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ apply(Owned fence(w2n first-w2n fence));[right;split;reflexivity|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros h r Slot Tr;apply(Yed s t h r Tr D B).
pose proof(YaX2 s bs tx msg old fresh warm base off h r hp _ Block Tx Warm Group P Slot Tr)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
assert(Ne:Yv item<>Yv r).
{ destruct Loc as[Old|[(Fresh & spec & Member & E & ->)|Hot]].
- rewrite map_app in ND;pose proof(proj1(YNg _ _ ND))as Dist.
rewrite Eq0,app_assoc,map_app in Dist;cbn[map]in Dist.
intro Same;apply(List.NoDup_remove_2(map Yv(old++pre0))(map Yv rest0)(Yv item)Dist).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(Diff:record_offset sp<>record_offset spec).
{ rewrite E;apply Apart;destruct P as[(Q & _)|[(_ & A)|(Q & _)]];try rewrite Q in *;lia. }
destruct(Ybg _ _ _ _ spec Tx Member)as(pre & q & rest & Eq & Binding).
rewrite map_app in ND;pose proof(proj1(YNg _ _ ND))as Dist;rewrite map_app in Dist.
apply(Yaqj s tx _ _ Tx(proj2(YNg _ _ Dist))sp spec _ _ Sp Member Diff Sl).
split;[exact(proj1(proj1 Binding))|now rewrite E].
- assert(Cut:(old++fresh)++warm=(old++pre0)++item::(rest0++warm))by(rewrite Eq0;repeat rewrite <-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
intro Same;apply(List.NoDup_remove_2(map Yv(old++pre0))(map Yv(rest0++warm))(Yv item)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto. }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End(fun c k=>Peer b len c k Seg)Cell).
Qed.

Lemma YdHZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->record_offset sp<>8 ->record_offset sp<>40 ->
Yj s tx(record_offset sp)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key /\Ya s(strlit "value")value /\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
Y8J s t bs tx msg.
Proof.
intros R Sp Not8 Not40 Field M T Body base off Peer.
refine(YeND s t bs pl rows n bo arr tx log builder msg fence first sp tab ret R Sp Field M T Body base off Peer _).
intros[->| ->];assumption.
Qed.

Lemma YhjL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
List.In sp tx_rows ->record_offset sp=64 ->
Yj s tx(record_offset sp)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->
((exists key value,Ya s(strlit "key")key /\Ya s(strlit "value")value /\
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->
Y8J s t bs tx msg.
Proof.
intros R _ Sp Off.
exact(YdHZ s t bs pl rows n bo arr tx log builder msg fence first sp tab ret R Sp ltac:(lia)ltac:(lia)).
Qed.
End QaYW.

Module QbpO.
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
Import QaA QGw QY QT QU QEb QZ QaD Qge QQ QbW Qjo Qmy Qbf QaG QN Qaq Qar Qatu QaO Qad Qbm QaT.
Import Qa9 Qac Qbb Qcd QeE.
Import QaFG QaJW Qgf QaI QbA.
Import Qazm QmD.
Import Qa8y QaW1 Q84.
Import QaCo.
Import QaYW QdV QKh QN1 Qn5 QfY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Lemma Yfl9 {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr phase:
let RM:=fun x=>Yak x bs pl rows n bo arr tx log builder msg fence first in
RM s ->account_key_phase phase s tx addr ->mapped s ->Ya s(strlit "addr")addr ->
evaluate(YdR 8 "addr",s)=(None,t) ->
YnO origin s bs tx msg ->
(RM t /\YnO origin t bs tx msg) /\(phase=true ->account_key_phase false t tx addr).
Proof.
intros RM R0 Ready M K Run(Reads & Pins).
assert(Post:RM t /\YXW t tx /\(phase=true ->account_key_phase false t tx addr)).
{ destruct Ready as[(A & Hi & Fit)|Heap].
- destruct(Yarr s t bs pl rows n bo arr tx log builder msg fence first addr R0 A Hi Fit M K Run)as(Rt & At).
exact(conj Rt(conj At(fun _=>or_introl(conj At(conj Hi Fit))))).
- destruct(Yang phase s t bs pl rows n bo arr tx log builder msg fence first addr R0 Heap M K Run)as(Rt & At).
split;[exact Rt|destruct phase].
+ split;[|intro E;right;exact At]. destruct At as(h & r & H & S & Tr & W & _);exists h,r;auto.
+ split;[exact At|discriminate]. }
destruct Post as(R & PostIndex & Repeat).
refine(conj(conj R _)Repeat).
pose proof R0 as(h0 & os & fs & ws & H0 & _ & _ & _ & _ & _ & _ & _ & _ & TG & _ & Tx0 & _).
destruct(Ybg s tx tx_rows fs(Build_record_table 8 20 24 32)Tx0(or_introl eq_refl))as(pre & item & post & Eq & (Slot & _)).
destruct(YkP s t 8 "addr" tx(Yv item)addr(proj1 M)TG Slot K Run)
as(en & fin & rv & Tab & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Cell:Yj en tx 8=Word(Yv item)).
{ change(Yj(Yl en)tx 8=Word(Yv item));rewrite Entry;exact(proj2 Slot). }
pose proof(YeND en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)_ rv
(Ycd s en bs pl rows n bo arr tx log builder msg fence first Entry R0) (or_introl eq_refl)
Cell Me Tab(or_introl(ex_intro _ addr(ex_intro _(n2w 1)(conj Key(conj V Body))))))as Keep.
assert(P:forall base off,YWu bs tx msg base off ->off<>8 ->
Yj t base off=Yj s base off /\
forall h r,Yj s base off=Word(Yv r) ->YaM s h r ->YaM t h r).
{ intros base off Kind N.
destruct(YaoB s en bs tx msg Entry base off Kind)as(E & A).
destruct(Keep base off Kind ltac:(cbn[record_offset];intros;lia))as(B & C).
destruct(YaoB fin t bs tx msg Exit base off Kind)as(D & F0).
split;[now rewrite D,B,E|].
intros h r Sl Tr;apply(F0 h r);[now rewrite B,E|apply(C h r);[now rewrite E|exact(A h r Sl Tr)]]. }
split.
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
destruct Reads as
((hc & c & _ & Sc & Rc & Wc) & ((ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & Aa & Ak).
pose proof R as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Group & _).

assert(Move:forall base off h r,YWu bs tx msg base off ->off<>8 ->
Yj s base off=Word(Yv r) ->YaM s h r ->
Yj t base off=Word(Yv r) /\YaM t hp r).
{ intros base off h r Kind Ne Sl Tr.
destruct(P base off Kind Ne)as(E & Transfer).
pose proof(Transfer h r Sl Tr)as Post.
rewrite <-E in Sl.
pose proof(YaX2 t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group Kind Sl Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }

exact(conj Sl(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,(off=152 \/off=160) ->Yjr s msg off ->Yjr t msg off).
{ intros off Km L stop Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(L h0 H0)as(r & Sl & Tr);exists r;exact(Move msg off h0 r(or_intror(or_intror(conj eq_refl Km)))ltac:(destruct Km;lia)Sl Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold YWu;auto 7)ltac:(lia) (proj2 Sc)Rc)as(S & T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+ exact PostIndex.
+ destruct(Move bs 72 hb b ltac:(unfold YWu;auto 6)ltac:(lia) (proj2 Sb)Rb)as(S & T).
exists hp,b;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|exact(conj T Wb)]].
- apply Link;[auto 6|exact Aa].
- apply Link;[auto 6|exact Ak]. }
intros off I;rewrite(proj1(P msg off(or_intror(or_intror(conj eq_refl I)))ltac:(destruct I;lia)));exact(Pins off I).
Qed.
End QbpO.

Module Qbin.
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
Import QaA QGw QY QT QU QEb QZ QaD Qge QQ QbW Qjo Qmy Qbf QaG QN Qaq Qar Qatu QaO Qad Qbm QaT.
Import Qa9 Qac Qbb Qcd QeE.
Import QaFG QaJW Qgf QaI QbA.
Import Qazm QmD.
Import Qa8y QaW1 Q84.
Import QaCo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Lemma YdjR {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yak t bs pl rows n bo arr tx log builder msg fence first ->
Ygi s bs addr ->mapped s ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YnO origin s bs tx msg ->YnO origin t bs tx msg.
Proof.
intros R0 R Ready M K Run(Reads & Pins).
pose proof(YfvD s t bs pl rows n bo arr tx log builder msg fence first ret R0 M Run)as P.
split.
{ pose proof(YdPD s t bs pl rows n bo arr tx log builder msg fence first addr ret R0 Ready M K Run)as PostIndex.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
pose proof R0 as(h0 & _ & _ & _ & H0 & _).
destruct Reads as
((hc & c & _ & Sc & Rc & Wc) & ((ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & Aa & Ak).
pose proof R as(hp & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Group & _).

assert(Move:forall base off h r,((base=tx /\ (off=8 \/off=40)) \/ (base=msg /\ (off=152 \/off=160))) ->
Yj s base off=Word(Yv r) ->YaM s h r ->
Yj t base off=Word(Yv r) /\YaM t hp r).
{ intros base off h r Kind Slot Tr.
destruct(P base off Kind)as(E & Transfer).
pose proof(Transfer h r Slot Tr)as Post.
rewrite <-E in Slot.
pose proof(YaX2 t bs tx msg old fresh warm base off h r hp _ Bl Tx W Group(or_intror Kind)Slot Post)as Loc.
assert(I:List.In r((old++fresh)++warm)).
{ destruct Loc as[I|[(I & _)|I]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }

exact(conj Slot(conj(proj1(proj1 Group r I))(proj2 Post))). }
assert(Link:forall off,(off=152 \/off=160) ->Yjr s msg off ->Yjr t msg off).
{ intros off Km L stop Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(L h0 H0)as(r & Slot & Tr);exists r;exact(Move msg off h0 r(or_intror(conj eq_refl Km))Slot Tr). }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(auto 6) (proj2 Sc)Rc)as(S & T).
exists hp,c;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|exact(conj T Wc)]].
- split.
+ destruct(Move tx 8 ha a ltac:(auto 6) (proj2 Sa)Ra)as(S & T).
exists hp,a;split;[exact H|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|exact(conj T Wa)]].
+ exact PostIndex.
- apply Link;[auto 6|exact Aa].
- apply Link;[auto 6|exact Ak]. }
intros off I;rewrite(proj1(P msg off(or_intror(conj eq_refl I))));exact(Pins off I).
Qed.
End Qbin.

Module Qbgq.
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
Import QdV QaB QaBH Qcp Qas QRr Qg6 QKg Qip Qac.
Import Qi7 QbeD QaBn Quw Qeu QT QU Qan Qp7 Qaj QaD QMX QQ QbZ Qsk Qn5 Q0P Qab Qai QJ Qaa Qbf QaG QKO QN QG.
Import QbpO Qbin QaCo QaJW QaV5 QbW Q84 QfY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:state 64 F.
Local Abbreviation Pin:=(fun x:state 64 F=>YnO origin x bs tx msg).
Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->RM en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->Pin en ->RM t /\Pin t.

Lemma Yj9B(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->RM s ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(pinned_frame origin s t bs tx msg Frame Init).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycd s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:RM marked).
{ destruct(YhW s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- exact(proj1(Y5F mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write)).
- exact(Yanh mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write). }
pose proof(pinned_frame origin s mark bs tx msg Entry Init)as Pm.
assert(Ready:Ygi mark bs key).
{ pose proof(proj1(proj2(proj1 Pm)))as Reads.
pose proof Tm as(hp & _ & _ & _ & H & Al & _).
destruct(Ybn9 mark bs key hp H Al(YhW s mark bs key Entry Phase))
as(tab & Slot & h & r & Ph & Addr0 & Row & K).
destruct(proj2 Reads)as(h0 & r0 & P0 & Slot0 & Row0 & Size).
assert(r=r0)by(apply(Ya6 mark h h0 r r0(proj1 Row)(proj1 Row0));
pose proof(proj2 Slot);pose proof(proj2 Slot0);congruence).
subst tab r0;exists h,r;auto 7.
}
pose proof(YdjR origin mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Tz Ready Mm Key Write Pm)as Pz.
destruct(Witness before done_ ret AtWitness(Ycd marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)
Read(pinned_frame origin marked before bs tx msg Next Pz))as(_ & End).
exact(pinned_frame origin done_ t bs tx msg Exit End).
Qed.

Lemma Yj9I(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->RM s ->
account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->Pin s ->Pin t.
Proof.
intros Visit Tables Phase Block Addr Run Init.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=Ymp(Yh guestFn_get_account_optional)).
destruct(YaB(YdR 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(Yfl9 origin s u bs pl rows n bo arr tx log builder msg fence first key true Tables Phase Ms Addr Mark Init)as(A & PhaseU).
pose proof(proj1 A)as Ru.
pose proof(YX0 s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(pinned_frame origin u t bs tx msg Same(proj2 A)).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycd u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(Yfl9 origin mark marked bs pl rows n bo arr tx log builder msg fence first key false
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM(pinned_frame origin u mark bs tx msg Entry(proj2 A)))as(C & _).
pose proof(YX0 mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(YhW u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(Yj9B marked last key value AtBlock(proj1 C)BlockZ
(YCw mark marked key AddrM MarkM)Read(proj2 C))as D.
exact(pinned_frame origin last t bs tx msg Exit D).
Qed.
End Account.

Theorem YcWJ origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YnO origin s bs tx msg ->YnO origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(Yj9I bs pl rows n bo arr tx log builder msg fence first origin
(Yh guestFn_get_account_optional)s Ms _ s t key ret(reached_root _ _)RM Kp Kb Ka Run Init).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(Y34 origin x y bs pl rows n bo arr tx log builder msg fence first Rm Ry
(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x y hp Rm Ry H Dom Be Keep))Dom I).
Qed.
End Qbgq.

Module Qdxf.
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
Import Qbe Qbgq QaCo QaFG QaAE QAs QT QU Qan Qaj QQ QbZ Qsk Qn5 Q0P Qab Qai QJ Qaa QUA QaG QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Theorem YhAb origin input ctxt initial k en t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,account_key_phase true en tx key ->YeJ en bs key ->Ya en(strlit "addr")key ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
YnO origin en bs tx msg ->YnO origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Addr RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Mid:Yrk en y bs tx msg fence first).
{ refine(Ypv en x y bs tx msg fence first(Yu6 en x _ _ _ _ _ eq_refl)_).
pose proof(Ya4 _ _ _ _ _ _ _ _ At Whole B)as Tl.
exact(YbKW input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P B ltac:(lia)Sponge key
(account_key_phase_frame true en x tx key eq_refl Kp)
(YhW en x bs key eq_refl Kb)eq_refl
(YPP en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
intros Pins.
pose proof(proj1(Mid _ RM))as Ry.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YcWJ origin input ctxt initial k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Qaa.Yn _ _ _ _ _ _ Visit At)U P B ltac:(lia)Sponge key
(account_key_phase_frame true en x tx key eq_refl Kp)
(YhW en x bs key eq_refl Kb)eq_refl
(YPP en x bs pl rows n bo arr tx log builder msg fence first RM eq_refl eq_refl eq_refl)
(pinned_frame origin en x bs tx msg eq_refl Pins))as Py.
lazymatch goal with |- YnO _ ?fin _ _ _ =>
exact(Y34 origin y fin bs pl rows n bo arr tx log builder msg fence first Ry
(YPP y fin bs pl rows n bo arr tx log builder msg fence first Ry Data Dom Byte)
(Yc3Z y fin bs tx msg(f_equal fst Data)Dom Byte)Dom Py)end.
Qed.
End Qdxf.

Module Qbuk.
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
Import QaA QGw QY QT QU QEb QZ QaD Qge QQ QbW Qjo Qmy Qbf QaG QN Qaq Qar Qatu QaO Qad Qbm QaT.
Import Qa9 Qac Qbb Qcd QeE.
Import QaFG QaJW Qgf QaI QbA.
Import Qazm QmD.
Import Qa4 QazE QNi Qli QdL.
Import QaCo.
Import Qa9x Qcug.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma YeU0 {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r((old++fresh)++warm) ->YaM s hp r ->
YWv hp r key ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YnO origin s bs tx msg ->YnO origin t bs tx msg.
Proof.
intros(H & Al & Lim & BT & TF & FM & MF & FH & _ & _ & Bl & Tx & W & Gr & _ & Bnd)IrG Tr RQ M T K V Run
(((hc & c & _ & Sc & Rc & Wc) & ((ha & a & _ & Sa & Ra & Wa) & (hb & b & _ & Sb & Rb & Wb)) & Aa & Ak) & Pins).
set(owns:=YR bs pl rows n bo arr tx log builder fence first)in *.
set(G:=(old++fresh)++warm)in *.
destruct(YgJn s t r hp key value ret Tr H Al Lim RQ M T K V Run)as(stop & r' & Pt & At' & Span & Ea & Eb & Es & Tr' & ApT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
assert(Rq:forall q,List.In q G ->forall segbase k,YV q segbase k ->88<=w2n segbase /\24<=k /\w2n segbase+k<=w2n hp).
{ intros q I segbase k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(Ycu s hp _ _ _ _ Rep Bq Wide segbase k Sg). }
assert(SF:forall segb len x,88<=w2n segb ->24<=len ->w2n segb+len<=w2n hp ->Yat(fun segbase k=>segbase=segb /\k=len)r ->YA segb len x ->memory t x=memory s x).
{ intros segb len x B1 B2 B3 Ap C.
exact(YjU s t hp r key value ret(proj1 Tr)H Lim M T K V Run segb len x B1 B2 B3(proj1(YeZ _ _)Ap segb len(conj eq_refl eq_refl))C). }
assert(OwnK:forall segb len x,owns segb len ->YA segb len x ->memory t x=memory s x).
{ intros segb len x Ow C;destruct(Bnd segb len Ow)as(B1 & B2 & B3);apply(SF segb len x B1 B2 B3);[|exact C].
intros segbase k c0 k0[-> ->]Sr;exact(proj2(proj1 Gr r IrG)segb len c0 k0 Ow Sr). }
assert(RowK:forall q segb len x,List.In q G ->Yv q<>Yv r ->YV q segb len ->YA segb len x ->memory t x=memory s x).
{ intros q segb len x Iq Nq Sg C;destruct(Rq q Iq segb len Sg)as(B1 & B2 & B3);apply(SF segb len x B1 B2 B3);[|exact C].
intros segbase k c0 k0[-> ->]Sr;exact(proj2 Gr r q IrG Iq(fun E0=>Nq(eq_sym E0))segb len c0 k0 Sg Sr). }
split.
2:{ intros off I;rewrite <-(Pins off I);unfold Yj;apply(OwnK fence(w2n first-w2n fence));[right;auto|].
unfold YA;destruct I as[->| ->];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Move:forall base off h q,YWu bs tx msg base off ->
Yj s base off=Word(Yv q) ->YaM s h q ->
exists z,Yj t base off=Word(Yv z) /\YaM t stop z /\
Yv z=Yv q /\Yas z=Yas q).
{ intros base off h q Kind Slot Row.
assert(Cell:Yj t base off=Yj s base off).
{ unfold Yj;pose proof(w2n_lt hp);destruct Kind as[(-> & ->)|[(-> & [->| ->])|(-> & [->| ->])]].
- apply(OwnK bs 80);[left;left;left;auto|unfold YA;rewrite Yq by lia;lia].
- apply(OwnK tx 72);[left;right;auto|unfold YA;rewrite Yq by lia;lia].
- apply(OwnK tx 72);[left;right;auto|unfold YA;rewrite Yq by lia;lia].
- apply(OwnK fence(w2n first-w2n fence));[right;auto|unfold YA;rewrite Yq by lia;lia].
- apply(OwnK fence(w2n first-w2n fence));[right;auto|unfold YA;rewrite Yq by lia;lia]. }
pose proof(YaX2 s bs tx msg old fresh warm base off h q hp _ Bl Tx W Gr Kind Slot Row)as Loc.
assert(Iq:List.In q G).
{ destruct Loc as[J|[(J & _)|J]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto]. }
destruct(classic(Yv q=Yv r))as[E|Ne].
- assert(q=r)by exact(Ya6 s h hp q r(proj1 Row)(proj1 Tr)E).
subst q;exists r';rewrite Cell,Slot,Ea;auto.
- exists q;split;[now rewrite Cell|split;[|auto]].
apply(YVi t hp stop q);[|exact(proj1 Span)].
apply(Yed s t hp q(conj(proj1(proj1 Gr q Iq))(proj2 Row))Dom Byt).
intros x len y Seg C;exact(RowK q x len y Iq Ne Seg C). }
assert(Link:forall off,YWu bs tx msg msg off ->Yjr s msg off ->Yjr t msg off).
{ intros off Kind L top Ptr;unfold Yo in Ptr,Pt;rewrite Pt in Ptr;injection Ptr as <-.
destruct(L hp H)as(z & Slot & R);destruct(Move msg off hp z Kind Slot R)as(q & S & P & _);exists q;auto. }
split;[|split;[|split]].
- destruct(Move tx 40 hc c ltac:(unfold YWu;auto 6) (proj2 Sc)Rc)as(q & S & P & E & D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sc)|exact S]|split;[exact P|]]].
rewrite D,E;exact Wc.
- split.
+ destruct(Move tx 8 ha a ltac:(unfold YWu;auto 6) (proj2 Sa)Ra)as(q & S & P & E & D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sa)|exact S]|split;[exact P|]]].
rewrite D;exact Wa.
+ destruct(Move bs 72 hb b ltac:(unfold YWu;auto 6) (proj2 Sb)Rb)as(q & S & P & E & D).
exists stop,q;split;[exact Pt|split;[split;[rewrite Dom;exact(proj1 Sb)|exact S]|split;[exact P|]]].
rewrite D;exact Wb.
- apply Link;[unfold YWu;auto 6|exact Aa].
- apply Link;[unfold YWu;auto 6|exact Ak].
Qed.

Lemma YgUd {F}(origin s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r((old++fresh)++warm) ->YaM s hp r ->
Yoi(Yv r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcT(table_arrays_at r))(table_stride r)key(Yas r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YnO origin s bs tx msg ->YnO origin t bs tx msg.
Proof.
intros Lay Member Tr Key.
exact(YeU0 origin s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r key value ret
Lay Member Tr(or_intror Key)).
Qed.
End Qbuk.

Module Qc1V.
Import asm.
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
Import QaA QjY QAs Qb9 Qbgi QaCK Qas QY QT QU QcK QZ QQ QbS QOR Qac Qh5 QnA QN Qar Qad Qcd Qae.
Import QaFG QaCo Qbuk QaG FirstDirectRows.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.

Import alignment.



Lemma YfPx {F}(origin s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b rv:
mapped s ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ya s(strlit "addr")(ev+n2w 240)%w ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return rv),t) ->
YnO origin s bs tx msg ->YnO origin t bs tx msg.
Proof.
intros M(N & Ix & LF & LH)Addr E.
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(Yxf s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:Yj s ev 168=Word(Yv a))by(rewrite TA;apply Ybo).
assert(S152:Yj s msg 152=Word(Yv a))by(rewrite TA,(proj1 Links);apply Ybo).
destruct(YbAW s t ev a _ rv Fr M Act S168 Addr E)
as[Frame|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- exact(pinned_frame origin s t bs tx msg Frame).
- intros Pins;apply(pinned_frame origin fin t bs tx msg End).
assert(Me:mapped entry)by(change(mapped(Yl entry));rewrite Start;exact M).
assert(Pe:Yo entry hp)by(change(Yo(Yl entry)hp);rewrite Start;exact Hp).
assert(Slot:Yj entry msg 152=Word(Yv a))by(change(Yj(Yl entry)msg 152=Word(Yv a));rewrite Start;exact S152).
pose proof(Yhs s entry hp a(f_equal(@memory 64 _)Start)(f_equal(@memaddrs 64 _)Start)(f_equal(@be 64 _)Start)Row)as Re.
assert(Width:w2n(ev+n2w 240)%w+Yas a<=dimword 64)by(now rewrite Bytes).
assert(Rt:Yak entry bs pl rows n bo arr tx log builder msg fence first)
by(exact(Yhy s entry _ _ _ _ _ _ _ _ _ _ _ _ RM(f_equal(@memory 64 _)Start)(f_equal(@globals 64 _)Start)(f_equal(@memaddrs 64 _)Start)(f_equal(@be 64 _)Start))).
destruct Rt as(h & u & v & w & L).
pose proof L as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & W & Gr & _).
unfold Yo in Pe,H;rewrite Pe in H;injection H as <-.
refine(YeU0 origin entry fin bs pl rows n bo arr tx log builder msg fence first hp u v w a _ _ ret L _ Re
(or_introl(conj Hi Width))Me T K V SetCall(pinned_frame origin s entry bs tx msg Start Pins)).
destruct(YaX2 entry bs tx msg u v w msg 152 hp a hp _ Bl Tx W Gr
(or_intror(or_intror(conj eq_refl(or_introl eq_refl))))Slot Re)as[I|[(I & _)|I]];
apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto].
Qed.
End Qc1V.

Module Qbio.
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
Import QdV QaBH QaOH QT QU Qan Qaj QMX QQ QbZ Qab Qai QJ Qnu Qaa QaG QKO QN Qar QG QaO Qbm QaT.
Import QY Qad QaFG QaJW Qbin QaCo Qbuk QfY Qac Qbf QEb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem Ye0A origin input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account_optional)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n YF<=w2n bs ->
forall key,YeR s tx 8 20 key ->YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YnO origin s bs tx msg ->YnO origin t bs tx msg.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM Init.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(proj2(Y6t bs pl rows n bo arr tx log builder msg fence first
(Yh guestFn_get_account_optional)s Ms(fun x=>YnO origin x bs tx msg)_ _ _ _ s t key ret
(reached_root _ _)RM Kp Kb Ka Run Init)).
- intros x y R E I;exact(pinned_frame origin x y bs tx msg E I).
- intros x y addr R T Mx Kx A Mark I.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TG & _).
pose proof Kx as(_ & item & _ & Slot & _).
destruct(YkP x y 8 "addr" tx(Yv item)addr(proj1 Mx)TG Slot A Mark)
as(en & fin & ret0 & Tab & Key & V & Entry & Body & Exit).
destruct(Ycd x en bs pl rows n bo arr tx log builder msg fence first Entry R)as(hp & old & fresh & warm & Lay).
destruct(Ynf x en tx 8 20 addr Entry Kx)as(h & q & H & Sq & Tr & Wq & Q).
pose proof Lay as(Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & Wa & Gr & _).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
pose proof(proj2 Sq)as Fld;change(Yj(Yl en)tx 8=Word(Yv q))in Fld.
rewrite Entry in Fld;change(Yj x tx 8=Word(Yv q))in Fld.
rewrite(proj2 Slot)in Fld;injection Fld as Same;rewrite Same in Tab.
apply(pinned_frame origin fin y bs tx msg Exit).
refine(YgUd origin en fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm q addr(n2w 1)ret0
Lay _ Tr Q _ Tab Key V Body(pinned_frame origin x en bs tx msg Entry I)).
+ pose proof(YaX2 en bs tx msg old fresh warm tx 8 hp q hp _ Bl Tx Wa Gr
(or_intror(or_introl(conj eq_refl(or_introl eq_refl)))) (proj2 Sq)Tr)as L.
destruct L as[L|[(L & _)|L]];apply in_or_app;[left;apply in_or_app;auto|left;apply in_or_app;auto|auto].
+ change(mapped(Yl en));now rewrite Entry.
- intros x y addr v R T Mx(hp & q & H & Sq & Tr & Wq & Q)A Mark I.
refine(YdjR origin x y bs pl rows n bo arr tx log builder msg fence first addr v R T _ Mx A Mark I).
exists hp,q;exact(conj H(conj Sq(conj Tr(conj Wq(or_intror Q))))).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' & nib & B & Nib & Before).
pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
rewrite Bs in B;injection B as <-.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
pose proof(YTK input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)as Ry.
split;[exact Ry|].
exact(Y34 origin x y bs pl rows n bo arr tx log builder msg fence first Rm Ry
(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x y hp Rm Ry H Dom Be Keep))Dom I).
Qed.
End Qbio.

Module QbTu.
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
Import Qi7 QhC Qbgq QJ3 QaJW QaCo QeD QaAE QAs Qa5B Qbio QT QU Qan Qhk QbZ Qai QJ Qaa Qbf QaG QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YbZT(origin:S)input ctxt initial k(s t:S)key lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in
let Tables:=fun u:S=>Yak u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
Tables s ->Ya s(strlit "addr")key ->Ycv bs tx msg fence first s key ->
w2n YF<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YnO origin s bs tx msg ->Tables t /\YnO origin t bs tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time Pins.
set(R:=fun u:S=>Tables u /\YnO origin u bs tx msg).
refine(YKR input ctxt initial k getter s s t ret R D Site
(reached_root _ _)(conj I Pins)_ _ _ _ Call).
- intros u w Frame(L & Read).
exact(conj(proj1(YaX3 bs pl rows n bo arr tx log builder msg fence first u w L Frame))
(pinned_frame origin u w bs tx msg Frame Read)).
- intros u((hp & _ & _ & _ & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _) & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next(Live & Read)F.
pose proof(YHi u w bs pl rows n bo arr tx log builder msg fence first hp next Live F)as Post.
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
split;[exact Post|].
exact(Y34 origin u w bs pl rows n bo arr tx log builder msg fence first Live Post
(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first u w hp Live Post Before Dom Byte
(fun a _=>Keep a)))Dom Read).
- intros en last rv At Fr Ad(L & Read)Opt.
pose proof(Ya4 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
pose proof(proj1 Read)as(Cache & Ix & _).
destruct Key as[Key|Created].
+ assert(Mode:YdQ en bs tx key).
{ destruct Key as[Low|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first key
(conj L(conj Cache Ix))Low)|now left]. }
destruct(YfL en bs tx key Ix Mode)as(Tx & Bl).
split.
* exact(proj1(YbKW input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L _ L)).
* exact(YcWJ origin input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L Read).
+ destruct(YkJ en bs tx msg fence first key
(Yb2 s en _ _ _ _ _ _(fun X V=>proj1(Yu6 s en bs tx msg fence first Fr X V))Created)
Ix)as(Tx & Bl).
split.
* exact(proj1(Yczb input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L _ L)).
* exact(Ye0A origin input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor key Tx Bl(Ad key Addr)L Read).
Qed.
End QbTu.

Module Qdxg.
Import asm.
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
Import alignment.
Import Ast HostMemory.
Import Qi7 QjY Qdxf QaCM QE0 QaZ8 Qc1V QbTu QaCo QeD Qb9 Qiw Qas QT QU Qan QZ Qhk QQ Qa6 QbS Qab Qai Qao QJ Qac Qaa QN Qa3 QG Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

Section WarmRead.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma YitR origin(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YnO origin x bs tx msg ->YnO origin z bs tx msg.
Proof.
intros M B At Here En Run Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
exact(YfPx origin y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx
(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Run(pinned_frame origin x y bs tx msg eq_refl Old)).
Qed.
End WarmRead.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yisv origin input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->YJ site(strlit "is_account_alive")args ->
QJ.entry_call x(strlit "is_account_alive")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YnO origin x bs tx msg ->YnO origin z bs tx msg.
Proof.
intros D start main builder Sys Hit U P Sponge M B At Here En Run Bound Old.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(YaJ _ _ _(proj1 B))as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YfL y bs tx(ev+n2w 240)%w(proj2(proj2 I))(or_introl(conj Hi Fit)))as(Tx & Bl).
exact(YhAb origin input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))U P Run Bound Sponge _
Tx Bl eq_refl(proj1 I) (pinned_frame origin x y bs tx msg eq_refl Old)).
Qed.
Theorem YisS origin input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys opcode h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n bs ->mapped h ->Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yl h=Yl o ->Ycx bs tx msg fence first o ev ->Yah bs tx ->
lreach opcode h site x ->YJ site(strlit "get_account")args ->
QJ.entry_call x(strlit "get_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YnO origin x bs tx msg ->YnO origin z bs tx msg.
Proof.
intros D start main builder Sys Hit U P Sponge M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Into.
destruct(Y8K input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)
as(key & Key & Ix & Addr & ->).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(Yn _ _ _ _ _ _ Hit Into)as Path.
pose proof(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
exact(proj2(YbZT origin input ctxt s0 k y z key lower bs pl rows n bo arr tx log builder msg fence first v
D(Yn _ _ _ _ _ _ Sys Path)U P(proj1 I)A
(YgF x y bs tx msg fence first key(Ya1 x y bs tx msg fence first eq_refl)Key)
Sponge Run Bound(pinned_frame origin x y bs tx msg eq_refl Old))).
Qed.
End Qdxg.

Module Qdxh.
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
Import QjY Qa9L Qcjc Qcjd QazL Qcje QeD Qvg Qas QT Qfq Qan QaK Qaj QaD QQ Qa6 QbS Qab Qai Qao QJ Qac QN Qa3 QG.
Import Qcjj Quw QauF.
Import Qaht.
Import Qcjk Q1H.
Import Qcjl.
Import Qdw8 Qdw9 Qdxa Qc1T Qtj QdZ.
Import Qdxc Qdxe.
Import Qdxg Qpa QaCo.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>YmK s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Context(head:S)(cell dir:word 64)(floor:N)(packet stop:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).

Definition destruct_move_site sys lower:Prop:=
forall h site args x body ls rt v z,
reached(Yh guestFn_process_unchecked_system_transaction)sys opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "move_ether")args ->G x ->Step x ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->G z /\Yqj x z bs tx msg.

Theorem YisA input ctxt s0 k sys t lower root stack ev rec tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yq4 msg tx s ->YfO s tx ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->
eval s Yan=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G s ->destruct_move_site sys lower ->G t /\Yqj s t bs tx msg.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run PL O BA Low SP Nib OriginHead FP FB Gs Mut.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
refine(Yisz s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After head cell dir floor packet stop main sys t lower ev rec
M(proj1 St)Site Fetch Fr Gap(Ycz s ev rec St)Time _ _ Gs Run).
2:{ intros x Old.
destruct(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet(proj1(proj1 St)))
as(ws & item & items & Placed & Gap0 & Seed & Prefix).
destruct(Old ws item items Placed Gap0 Seed Prefix)as(_ & _ & _ & _ & hp & o & f & w & Lay & _).
exists hp,o,f,w;exact Lay. }
intros h site f args x body ls rt v z Hit Eq Name At Here(Gx & Old)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Y5C start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init & Journal).
assert(Post:G z /\Yqj x z bs tx msg).
{ destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- split.
2:{ intros R;exact(YitR s bs pl rows n bo arr tx log buf msg fence first x h x z root stack ev rec tail l a b site args body ls rt v
Mh Bh At Here En Call(conj R(fun _ _=>eq_refl))). }
exact(YitQ s bs pl rows n bo arr tx log buf msg fence first Before After head h x z cell dir floor packet stop
root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low ltac:(lia)Gx).
- split.
2:{ intros R;exact(Yisv x input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first D Sys Hit U P Floor Mh Bh At Here En Call Bound
(conj R(fun _ _=>eq_refl))). }
exact(Yisu input ctxt s0 k sys head cell dir floor packet stop h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq At Here En Call Old Packet PL O BA Low SP Nib OriginHead Gx).
- split.
2:{ intros R;exact(YisS x input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower
bs pl rows n bo arr tx log buf msg fence first D Sys Hit U P Floor Mh Bh Eq Loc Order At Here En Call Bound
(conj R(fun _ _=>eq_refl))). }
exact(YisQ input ctxt s0 k sys head cell dir floor packet stop h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old Packet PL O BA Low SP Nib OriginHead Gx).
- exact(Mut h site args x body ls rt v z Hit Eq At Here Gx Old En Call Bound).
- exact(YisJ input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old FP FB Gx).
- exact(YisG input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old FP FB Gx). }
split;[split;[exact(proj1 Post)|]|exact(proj2 Post)].
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(YdrY s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(YdrO input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(YdrT input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(YdrV input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(YdrQ input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(YdrP input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End Qdxh.

Module QcIG.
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
Import Qi7 QaA QaCJ QjB QhC QaBY QeD QbGS QbOV Qbb Qas QT QU Qan Qp7 Qaj QaD Qhk QaI QQ Qa9 Qai Qbn QJ Qcn QeR QbW Qaa Qaf3 QaG QN QdY Qar QG QaO Qad Qbm QaT Qcd.
Import QaeT Qtj QbOU QbYi QdZ.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Theorem Yffc input ctxt s0 k head cell dir floor packet stop sys y z v lower bs pl rows n bo arr tx log buf address msg fence first lo items key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let R:=fun x=>Ybs x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)y ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,y)=(Some(panSem.Return v),z) ->lower<=clock z ->
w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ybu y bs pl rows n bo arr tx log builder msg fence first ->
Ya y(strlit "addr")key ->Ycv bs tx msg fence first y key ->
R y ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros D start main builder R Sys Path U P Run Bound Sponge Before After(Tables & Ix & _)A Key Rows PL O BA Low SP Nib OriginHead Gy.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct Key as[Sep|New].
- assert(Mode:YdQ y bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first key(conj Tables Ix)Small)|now left]. }
destruct(YfL y bs tx key Ix Mode)as(Kp & Kb).
exact(YbbC input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key v
D M0 Sys Path U P Gy PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb A Run Bound).
- destruct(YkJ y bs tx msg fence first key New Ix)as(Tx & Bl).
refine(proj1(YbOl input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key v
D M0 Sys Path U P Gy _ PL Before After O BA Low SP Nib OriginHead Tx Bl A Run Bound)).
destruct Rows as(prior & (rn & State) & Floor);exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End QcIG.

Module QbYt.
Import Qcs Qdj.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.

Import QjB QaTf Qavl Qay7 Qbci QhC Qbnt Qau2 QaNt Qa9L QawR QazL QPl Qf3 QeD Qa1U QaAE QAs Qb9 Qvg QaeT QbrH QNR QDP Qas QT QBZ QU Qc5 Qan Qaj Qvz Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Qaf QJ Qcn Qaa QN QdY QG Qaz Qby Qam QAy QaJe Q1m.
Import Qaht.
Import Qag QaE Qtj QcIG Qc1U Q1H Qpa QdZ QbM QY.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Local Example get_declaration:
FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\Yeu get=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate Yi guestAst.

Import Parameters.
Import Qpa QaFG QaCo QaJW QbTu Qbf QaG Qac.

Lemma YeZR {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yak x bs pl rows n bo arr tx log builder msg fence first ->
Yak y bs pl rows n bo arr tx log builder msg fence first ->
Y8J x y bs tx msg ->memaddrs y=memaddrs x ->Yqj x y bs tx msg.
Proof.
intros Rx Ry Peers D R.
exact(Y34 x x y bs pl rows n bo arr tx log builder msg fence first Rx Ry Peers D(conj R(fun _ _=>eq_refl))).
Qed.

Theorem Yhjn head cell dir floor packet stop ev input ctxt initial k sys origin en fin value lower buf address lo kb
bs pl rows n bo arr tx log msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->Step en ->R en ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
w2n YF<=w2n bs ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Yb4 en bs tx msg fence first sender) ->
(YcL bs recipient \/Yb4 en bs tx msg fence first recipient) ->
Yah bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YD origin ev ->Yfj origin bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G en ->
(forall u last rv key,reached move en(Yh guestFn_modify_state_commit)u ->
Step u ->R u ->G u ->Ya u(strlit "addr")key ->Ycv bs tx msg fence first u key ->
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return rv),last) ->G last /\Yqj u last bs tx msg) ->
G fin /\Yqj en fin bs tx msg.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap G Ev Packet PL O BA LowFloor SP Nib OriginHead FP FB Ge Commit.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(Yn _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(Q:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yx y=Yx x ->
memaddrs y=memaddrs x ->be y=be x ->G y).
assert(LiftG:forall x,mapped x ->G x ->Q x).
{ intros x Mx Gx y Same Dom Byte.
refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte _ _ _ Gx).
- intros;now rewrite(f_equal snd Same:globals y=globals x).
- now rewrite(f_equal snd Same:globals y=globals x).
- intros;now rewrite(f_equal fst Same:memory y=memory x). }
set(P:=fun x=>Yqj en x bs tx msg /\ Q x /\ Step x /\ R x /\ YKi en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->Yol tx addr).
{ pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & Al & Max & BsTx & _).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,QjB.YbB origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Qcn.Yba start ws).
{ intros ws item Prefix;destruct Layout as(w & row & _ & W & _ & _ & _ & C & _).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
assert(Done:P fin ->G fin /\Yqj en fin bs tx msg)by(intros(E & Qf & _);exact(conj(Qf fin eq_refl eq_refl eq_refl)E)).
apply Done.
apply(Yd2B en fin P value M(conj(Yx8 en en bs tx msg eq_refl)(conj(LiftG _ M Ge)(conj Initial(conj Live(YuU en en bs tx msg fence first eq_refl eq_refl eq_refl))))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Replay & Qx & Old & Tables & Word);split.
{ refine(YyU en x y bs tx msg Replay _).
exact(YeZR x y bs pl rows n bo arr tx log builder msg fence first(proj1 Tables)
(proj1(Yeb x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables))
(Yc3Z x y bs tx msg(f_equal fst Same)Domain Byte)Domain). }
split.
{ intros z A B C;exact(Qx z(eq_trans A Same)(eq_trans B Domain)(eq_trans C Byte)). }
split.
{ apply(Y5P origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+ exact(Yeb x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+ exact(YCu en x y bs tx msg fence first Word(YuU x y bs tx msg fence first Same Domain Byte)).
- intros x(_ & _ & _ & (Tables & _) & _);destruct Tables as(hp & old & fresh & warm & Ptr & Al & Max & _);exists hp;auto.
- intros x y hp top Mx My(Replay & Qx & Old & (Tables & Idx & Floor & Links) & Word)Frame Upper Keys;split.
{ pose proof(YHi x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Frame)as Post.
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(YyU en x y bs tx msg Replay
(YeZR x y bs pl rows n bo arr tx log builder msg fence first Tables Post
(proj2(Yabc bs pl rows n bo arr tx log builder msg fence first x y hp Tables Post Ptr Dom Byte
(fun a _=>Below a)))Dom)). }
split.
{ apply(LiftG _ My).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
refine(proj1(Ygzf head cell dir floor packet stop start origin x y ev bs pl rows n bo arr tx log buf address msg fence first lo kb
(fun _ _=>False)hp top Ev After Layout Packet Old Ptr Pt Al Span Dom Byte _ _ _ Mx FP FB(Qx x eq_refl eq_refl eq_refl))).
- intros name Hit;apply Keys;destruct Hit as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- intros b len Bad;contradiction.
- intros a Small _;exact(Below a Small). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb
(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)
Sponge(proj1(Work ws item Prefix))Before After Rows Cache). }
split.
+ exact(YrL x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+ pose proof(YrL x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YCu en x y bs tx msg fence first Word(conj _(Yxg x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(Y20 x y tx msg hp top Ptr Pt(proj1 Span)
Dom Byte(marked_links x tx Links)_).
exact(Ybjv x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)
Ptr Dom Byte(fun a _=>Early a)).
- intros site args Here x body ls rt r y At(Replay & Qx & Old & Tables & Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcG x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs & _ & Lookup & _);pose proof(Yai x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yeb x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb1 en z bs tx msg fence first).
{ intros X V;exact(Ya1 x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,Ya z(strlit "addr")key /\
(YcL bs key \/Yb4 z bs tx msg fence first key)).
{ destruct(YSL en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yb2 en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yb2 en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key & Addr & Safe).
assert(Out:R y /\YKi z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+ exact(proj1(Y0m input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+ exact(conj(Ybdb input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)
(Yaf3 input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(YbEL input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ refine(YyU en x y bs tx msg Replay _).
intros Rx.
exact(proj2(YbZT x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved(proj1 Tz)Addr Safe Sponge Run Time
(pinned_frame x x z bs tx msg eq_refl(conj Rx(fun _ _=>eq_refl))))). }
split.
{ pose proof(path_mapped _ _ _ _ Map Visit)as Mz.
apply(LiftG _(YP _ _ _ _ Run Mz)).
destruct(Y5n origin bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet Ev)
as(ws & item & items & Placed & Gap & Seed & Prefix).
exact(Yffc input ctxt initial k head cell dir floor packet stop sys z y v lower bs pl rows n bo arr tx log buf address msg fence first lo items key
D Sys(Yn _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time Sponge Before After Tz Addr Safe
(proj1(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item items Placed Gap Seed Prefix))PL O BA LowFloor SP Nib OriginHead(Qx z eq_refl eq_refl eq_refl)). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
exact(Yffd input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key
D Sys(Yn _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time(Work ws item Prefix)Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(YCu en x y bs tx msg fence first Word
(YCu x z y bs tx msg fence first(YuU x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen(Replay & Qu & Old & Ready & Word)Run.
assert(Lift:forall key,YcL bs key \/Yb4 en bs tx msg fence first key ->
Yol tx key \/Yb4 u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yb2 en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K)]. }
destruct(Yc38 en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)
Order Buffer Before After Log Cap Seen Run)as(New & Upper).
assert(Addr:exists key,Ya u(strlit "addr")key /\Ycv bs tx msg fence first u key).
{ destruct(YND en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Yb2 en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Yb2 en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)]. }
destruct Addr as(key & A & Read).
pose proof(path_mapped _ _ _ _ M Seen)as Mu.
destruct(Commit u last rv key Seen Old Ready(Qu u eq_refl eq_refl eq_refl)A Read Run)as(Gl & Repl).
split;[exact(YyU en u last bs tx msg Replay Repl)|].
split.
{ exact(LiftG _(YP _ _ _ _ Run Mu)Gl). }
split.
{ pose proof(Ym2 en u move(Yh guestFn_modify_state_commit)
(or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))
by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows & Cache).
destruct(YkR origin ws bs item(proj1 Prefix)Placed)as(Base & Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb
Map(Yn _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run). }
exact(conj New(YCu en u last bs tx msg fence first Word Upper)).
Qed.
End QbYt.

Module QcjQ.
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
Import QY Qr2 QbGR Qtj Qa9K Qa4q Q9Y QT QU Qan Qap Qnl QaD QbY QQ Qa6 Qai QJ Qaa QN QG QdZ.
Import QbwS Qb3F QGw Qb9.
Import QaAp.
Import QhC.
Import QbKl Qb3G Qb3H Qab Qcuj.
Import Qpa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Theorem Ydc7 input ctxt s0 k head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address key rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@YgG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
mapped start ->reached QG.entry_call start(Yh guestFn_modify_state_commit)en ->
G en ->Live en ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
Yah bs tx ->
(YcL bs key \/Yb4 en bs tx msg fence first key) ->
Ya en(strlit "addr")key ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return rv),fin) ->G fin /\Yqj en fin bs tx msg.
Proof.
intros D start G Live Map Site Ge Le PL Before After Output Array Floor Order Sep Ke Run.
pose proof(path_mapped _ _ _ _ Map Site)as Me.
refine((fun result=>conj(proj1(proj1 result))(proj2(proj2(proj2(proj2(proj2(proj1 result))))))) (commit_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)en fin key rv Me Ge Le Ke Run _ _)).
- intros x y v tab value Hit Mx Sx Slot T K V Eval.
pose proof Sx as(Gx & Lx & _ & ToJournal & _).
assert(Ready:YcL bs key \/Yb4 x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right;exact(Yb2 en x bs tx msg fence first key ToJournal K0)]. }
pose proof(Yn _ _ _ _ _ _ Site Hit)as Here.
destruct(YcGy start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V Here Eval)as(Gy & Ly & Regions & Records).
destruct(Ybvw start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto)Slot T K V Here Eval)as(Safe & Replay & Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(YKg x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx & Lx & _).
refine(Yeh7 input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v
D Mx(Yn _ _ _ _ _ _ Site Hit)Gx Lx PL Before After ltac:(lia)Array ltac:(lia)Order Eval _ _).
+ intros a b Ma Ga La K Ev.
exact(clear_mark head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Ma Ga La After Order K Ev).
+ intros a b r tab q Visit _ Ga La Sl T K Ev.
exact(Ycih start head a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab q r
Map Ga La PL Before After Output Array Floor Sl T K Visit Ev).
Qed.
End QcjQ.

Module Qdxi.
Import Qcs Qdj.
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
Import QJn QjY Qa9L QazL QE0 QTC QS3 QeD Qb9 Qvg QbYt QcjQ Qtj Q1H QaE QdZ Qiw Qht QeH Qas QT Qah QU Qau Qan QaK QaU Qaj Qba Qnl QaD Qzu Qb4 Qbk QQ Qa6 Qab Qai Qc8 Qaf Qao Qs2 QJ Qac Qag Qaa QN QdY Qa3 QG Qaz Qby.
Import Qaht.
Import Qpa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move := (Yh guestFn_move_ether).
Theorem YjJJ input ctxt s0 k head cell dir floor packet stop ev sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached QG.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
Ycv bs tx msg fence first en sender ->YcL bs recipient ->
Step en ->YD origin ev ->Yfj origin bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\Yqj en t bs tx msg.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old Ev Packet L0 PL Out BA Low SP Nib OriginHead FP FB Ge.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & limit & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlI;lia).
assert(Order:Yah block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap).
refine(Yhjn head cell dir floor packet stop ev input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0
Ev Packet PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead FP FB Ge _).
intros u last rv key Seen Su Ready Gu A Read Run.
destruct(Y5n origin block pl rows n bo arr tx j buf address msg fence first lo start ev kb Layout Packet Ev)
as(ws & item & items & Placed & Gap & Seed & Prefix).
destruct(Su ws item items Placed Gap Seed Prefix)as((prior & (rn & State) & Fl) & _).
refine(Ydc7 input ctxt s0 k head u last block pl rows n bo arr tx j buf cell dir floor packet stop msg fence first address key rv
D M(Yn _ _ _ _ _ _ Pro Seen)Gu _ PL Before BeforeTx Out BA Low Order Read A Run).
subst lo;exists prior;split;[exists rn,items;exact State|exact Fl].
Qed.

Theorem Yita input ctxt initial k head cell dir floor packet stop address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->Yl h=Yl s ->
lreach opcode h site x ->YJ site(strlit "move_ether")args ->
QJ.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n YF<=w2n pl ->Ya9 boot pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA boot))YaD ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z /\Yqj x z bs tx msg.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Packet L0 PL Out BA Low SP Nib OriginHead FP FB Gx.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yeb s h bs pl rows n bo arr tx log builder msg fence first
(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YasQ input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(YjJJ input ctxt initial k head cell dir floor packet stop ev start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w
D Sys(Yn _ _ _ _ _ _ Hit Into)Layout U P Call Bound
(Yeb x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl(YgF x y bs tx msg fence first key(Ya1 x y bs tx msg fence first eq_refl)SR)RR
(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)
(proj1(proj1(proj1(proj2(proj2 B)))))Packet L0 PL Out BA Low SP Nib OriginHead FP FB
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx))as(Gz & E).
exact(conj Gz(YyU x y z bs tx msg(Yx8 x y bs tx msg eq_refl)E)).
Qed.
End Qdxi.

Module QcIH.
Import Qlj.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QcH Qqx Qaht QbpG Qbib Qh0 QauF Qf3 Q1H QiF Q4v Qvg Qas QT Qan QaK QaE QuH QaD Qpb QQ QaQ Qai QJ Qaa QN QG.
Import Qc1R QcuM.
Import Qdxh Qdxi Qtj Quw QdZ.
Import QaDT QaSC.
Import Qpa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YfO7 cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t /\Yqj s t bs tx msg.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.

intros L0 PL Out BA Low SP Nib FP FB Gs.
destruct Read as(Loc & Marks & _).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(B:QjY.Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))). }
refine(YisA s bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
B(Loc ev E)Order Fetch Call PL ltac:(lia)BA ltac:(lia)SP Nib(YjS input ctxt s0 k sys driver head D Root Path)FP FB Gs _).
intros h site args x body ls rt v z Hit Eq A Here Gx Old En Run Bound.
destruct(Y5C start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init & Journal).
exact(Yita input ctxt s0 k head cell dir floor packet stop address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first aa ak lower D Layout Root U P Before After(Qab.path_mapped _ _ _ _ M Root)Site Fetch B(Loc ev E)Order Floor Time
Init Journal Hit Eq A Here En Run Bound Old Good L0 PL Out BA Low SP Nib(YjS input ctxt s0 k sys driver head D Root Path)FP FB Gx).
Qed.

Theorem YfO6 cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout
L0 PL Out BA Low SP Nib FP FB Gs.
exact(proj1(YfO7 cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs)).
Qed.
End QcIH.

Module QbTv.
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
Import QN Qap Qcj Qpb QbQ Qcf.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QaG Qazm QgW QY QA6 QlT QbA QbW Qad QaA Qar Qaaf.
Import QnJ.
Lemma YcxP {F}(s:state 64 F)child rec bs pl rows n bo arr tx log builder msg fence first:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Ybx s msg ->YI3 s bs tx msg ->
YG child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->
Ya0 s child rec ->Ybf s child msg ->
Ys1 bs pl rows n bo arr tx log builder msg fence first s.
Proof.
intros Tables Order(Cache & Idx & Aa & Ak)Fr Low Gap St Links.
pose proof Tables as(hp & old & fresh & warm & H & _ & Limit & Bt & Tf & Fm & _ & _ & _ & _ & _ & _ & W & Group & _).
pose proof Order as(OL & OR).
split;[split;[exact(conj Tables(conj Cache Idx))|unfold ordered_message_handles;split;lia]|].

unfold message_access_rows in W;inversion W as[|rw a tail siblings Bind Rest];subst.
inversion Rest as[|rq b nil items BindB Last];subst;inversion Last;subst.
destruct Bind as((_ & WordA) & Wa & _);change(Yj s msg 152=Word(Yv a))in WordA.
destruct BindB as((_ & WordB) & Wb & _);change(Yj s msg 160=Word(Yv b))in WordB.
assert(InA:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;now left).
assert(InB:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;right;now left).
pose proof(proj1(proj1 Group a InA))as RA;pose proof(proj1(proj1 Group b InB))as RB.
destruct(Aa hp H)as(a' & Sa & Ta);destruct(Ak hp H)as(b' & Sb & Tb).
assert(a'=a)by(apply(Ya6 s hp hp a' a(proj1 Ta)RA);congruence).
assert(b'=b)by(apply(Ya6 s hp hp b' b(proj1 Tb)RB);congruence).
subst a' b'.
assert(A:Y8(memory s)msg 152=Yv a)by(change(theWord(Yj s msg 152)=Yv a);now rewrite WordA).
assert(B:Y8(memory s)msg 160=Yv b)by(change(theWord(Yj s msg 160)=Yv b);now rewrite WordB).
rewrite A,B in OR.
assert(Floor:w2n hp<=w2n child)by(change(w2n hp<=scratchStart)in Limit;destruct Fr as(L & _);lia).
exists child,rec,a,b;split;[exact Fr|split;[exact Low|split;[exact Gap|split;[exact St|split;[exact Tables|split;[|exact Links]]]]]].
exists hp;split;[rewrite(proj1 Links);symmetry;exact A|split;[rewrite(proj2 Links);symmetry;exact B|]].
exact(conj Wa(conj Wb(conj Ta(conj Tb(conj(proj2 Group a b InA InB ltac:(intro E;rewrite E in OR;lia))
(conj(Y55 s hp a child RA Floor)(Y55 s hp b child RB Floor))))))).
Qed.
End QbTv.

Module Qc1W.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QjY QcIH QauF QaDT Q1H QaAn Qtj Qafz QnJ QbrD Q4v QbTv Qvg Qas Qcj QY QT Qan QaK QZ QaE QuH QaD Qpb QQ QaQ Qab Qai Qcf QJ QbA Qaa QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YfPj cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YH<=w2n bo ->
w2n bo+88<=w2n arr ->w2n log+YH<=floor ->w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
(exists ev rec,Ya0 t ev rec) ->
Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.

intros L0 PL Out BA Low SP Nib FP FB Gs(ev2 & rec2 & Stack).
destruct(YfO7 cell dir floor packet stop input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout L0 PL Out BA Low SP Nib FP FB Gs)as(Gt & Replay).
destruct(Replay(YPm s bs pl rows n bo arr tx log builder msg fence first Joint))as(Post & Pins).
destruct Read as(Loc & Marks & _).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(B:QjY.Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))). }

destruct(YcxE input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P(path_mapped _ _ _ _ M Root)Site Fetch B(Loc ev E)Order Floor Time Layout Orders Marks(proj1(proj1 Good)ev E)Call)
as(_ & Et & Rt & Saved).
pose proof Stack as(Et' & Rt' & _).
unfold YD in Et,Et';rewrite Et in Et';injection Et' as <-.
rewrite Rt in Rt';injection Rt' as <-.
refine(YcxP t ev rec bs pl rows n bo arr tx log builder msg fence first
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)
(proj1(proj1(proj2 Gt)))Post Fr Lo Sep Stack _).
assert(Cells:forall i,i=168 \/i=176 ->Yj t ev i=Yj s ev i).
{ intros i I;unfold Yj;apply Saved;split.
- right;destruct I as[->| ->];auto.
- pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
unfold Ybf,Y8;unfold Yj in Pins,Cells.
rewrite(Cells 168(or_introl eq_refl)),(Cells 176(or_intror eq_refl)),
(Pins 152(or_introl eq_refl)),(Pins 160(or_intror eq_refl));exact(proj2(proj2 L)).
Qed.
End Qc1W.

Module Qc1X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd6 Q4u QeL QY QT QU Qm7 QZ Qap QaE QaV Qbr QQ Qbp Qer QJ Qac QN.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import asm.
Import SourceSemantics.
Theorem Yg3T {F} root(start s t:state 64 F)ev msg target r
(P:state 64 F->Prop):
reached root start(Yh guestFn_op_selfbalance)s ->mapped s ->YG ev ->
(w2n msg+40<=scratchStart \/w2n ev+280<=w2n(msg+n2w 32)%w) ->Yj s ev 112=Word msg ->Yj s msg 32=Word target ->
(forall x,P x ->YD x ev) ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall stmt x y o fuel,Yd9(effect_function YcE fuel)stmt=true ->
mapped x ->P x ->evaluate(stmt,x)=(o,y) ->YaU o ->P y) ->
(forall mid en z v,evaluate(Ytv,s)=(None,mid) ->Yl en=Yl mid ->reached root start(Yh guestFn_get_account)en ->
Ya en(strlit "addr")target ->P en ->
evaluate(Yh guestFn_get_account,en)=(Some(Return v),z) ->P z) ->
P s ->evaluate(Yh guestFn_op_selfbalance,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Site Ms Fr Lim Ptr Target Active Frame Phrase Getter Live Run Good.
rewrite balance_shape in Run,Site.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ytv,s))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;apply(Phrase Ytv s mid _ 2%nat eq_refl Ms Live Fee);destruct o;exact Good || contradiction. }
pose proof(Phrase Ytv s mid _ 2%nat eq_refl Ms Live Fee Logic.I)as Lmid.
assert(Mm:=YP _ _ _ _ Fee Ms).
pose proof(Active s Live)as Ev;pose proof(Active mid Lmid)as Em.
assert(PtrM:Yj mid ev 112=Word msg).
{ unfold Yj;rewrite(Y7h s mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yj mid msg 32=Word target).
{ unfold Yj;rewrite(Y7h s mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite(Yq ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n msg+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YHw]balance_tail)in *.
assert(At:reached root start q mid)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YHw])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(YazK mid ev msg target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YHw](Yh guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached root start(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(Getter mid en z v Fee eq_refl GetAt eq_refl(Frame mid en eq_refl Lmid)Body)as Lz.
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tail in Run;injection Run as <- <-.
apply(Frame fin);[reflexivity|].
apply(Phrase balance_tail last fin o 3%nat eq_refl(YP _ _ _ _ Body Mm) (Frame z last eq_refl Lz)Tail).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yhw(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End Qc1X.

Module Qb3T.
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
Import Q4u QaAl Qkh Qaa3 QhC QJ3 QbYd QbrB Qc1X QY QT Qke Qan QZ Qaj Qm4 Qnl Qhk QaV Qp1 QdN Qeg QQ QtA Qa6 QbS Qbp Qgf Qab Qai QJ QaW Qaa QN QkW QG QBl Qeu.
Import Qag QoH QTN QbQ Qet Qi7.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.


Theorem YgUc input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
YbT h tx ->
(YcL bs target \/Yb4 h bs tx msg fence first target) ->
let P:=fun s=>Yab s ev /\rj_inv h ev rec tail l bs tx msg fence first s /\
Yee s bs pl rows n bo arr tx log builder msg fence first /\
exists a b,YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target Fields TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
refine(Yg3T body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Buf & J & Ix & a & b & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yej x y ev(f_equal(@Yx _)F)Buf)|].
refine(conj(Yi0 x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(Yjw x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
_)).
exists a,b;exact(proj2(Yix x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))).
- intros stmt x y o fuel Check Mx(Buf & J & Ix & a & b & L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(proj2(Yr8 stmt x y ev rec fuel o Check Mx Fr(conj St Buf)Call Flow))|].
refine(conj(YsC x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(Yqa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
_)).
exists a,b;exact(proj2(YrN stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)).
- intros mid en z v Fee Eq Site Key(Buf & J & Ix & a & b & L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaN _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeK en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Keep:(forall q,scratchStart<=w2n q ->w2n sp<=w2n q ->memory z q=memory en q) ->Yab z ev).
{ intro High;apply(Yio en z ev).
- exact(Ysn en z _(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit)))Get _(or_intror(or_intror(or_intror eq_refl)))).
- intros i I;unfold Yj;unfold Ymm in I.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact Buf. }
destruct TK as[Sep|TK].
{ assert(Mode:YdQ en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split.
{ apply Keep;intros q Hi Top.
exact(Y1a input ctxt s0 k en z v q sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Sys Visit) (proj1 L)_ Kp Key Sp Top Hi U V Get(N.le_trans _ _ _ Time T)). }
split.
+ exact(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+ destruct(Yaiy input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(Iz & Lz).
split;[exact Iz|exists a,b;exact Lz]. }

destruct Live as(_ & J0 & Ix0 & _).
assert(FieldsE:YbT en tx).
{ apply(Yhg h en tx Fields).
intros spec I;pose proof(YBv spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp & _ & _ & _ & _ & _ & Max & _ & Tf & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max.
unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Ysx Ytv h mid ev rec 2%nat None eq_refl
Ms Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Rec:YeG h en bs tx msg fence first).
{ apply(Yt6 h mid en _ _ _ _ _ Eq).
apply(YaDB Ytv h h mid ev rec 2 None _ _ _ _ _ eq_refl Ms Fr(proj1(proj1(proj1 J0)))Fee Logic.I).
intros owns O;exists owns;auto. }
pose proof(YQl h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YkJ en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(YaDJ input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)
as(Iz & LinkedZ & _ & Protected & Pass & Marks & Words).
pose proof(YbMA en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
exact(conj(Keep(proj1(Protected sp Sp))) (conj Jz(conj Iz LinkedZ))).
Qed.
End Qb3T.

Module Qb3U.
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
Import QaDT QnJ Q4v Qb3T QaVi Qas QY QT Qke Qau Qan QaK QaE Qaj Qp1 QQ QaQ Qa6 QbS Qbp Qab Qai QJ Qaa QN QG Qeu.
Import QbQ Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.


Import Ast HostMemory.


Theorem Yg3Q input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
YbT s tx ->Yek bs tx msg fence first s ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->
Ys1 bs pl rows n bo arr tx log builder msg fence first s ->
eval s Yan=Some(ValWord(n2w 71)) ->
evaluate(Yz,s)=(None,t) ->
Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main builder Sys Path Hit U V Time Floor Order Fields Read Fund(Ix & e & r0 & a & b & _ & Lo & _ & ((E & R & _) & L))Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Path Hit)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M(Qau.Yad guestAst _ s0 D)U V Sys Path Hit Time Fund)
as(_ & _ & root & stack & ev & rec & tail & l & N & X & C & Buf).
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
pose proof St as(Ev & Cur & _).
unfold YD in E,Ev;rewrite Ev in E;injection E as <-.
rewrite Cur in R;injection R as <-.
refine(YcBA main sys s t 71 ev rec bs pl rows n bo arr tx log builder msg fence first a b
(or_introl eq_refl)At Fetch Ms Fr Lo Gap(conj(conj St Ix)(conj St L))_ Call).
intros h y r Site Eq((_ & Ih) & _ & Lh)Run Good.
destruct(Yi0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(Xh & Rh & _).
destruct(proj1(YmY bs tx msg fence first s h Eq Read)ev(proj1(proj1(proj1 Xh))))
as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
pose proof(proj1 Lh)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & _).
change(w2n hp<=scratchStart)in Hi;lia. }
assert(Fh:YbT h tx).
{ apply(Yhg s h tx Fields);intros spec I;unfold Yj;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s). }
assert(Bh:Yab h ev)by(change(Yab(Yl h)ev);rewrite Eq;exact Buf).
destruct(YgUc input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target
D Sys Site U V Time Floor Order N Lim Ptr Tgt Fh TK
(conj Bh(conj(conj Xh(conj Rh(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh)))))Run Good)as(_ & Jy & Iy & aa & ak & Ly).
pose proof(proj1(proj1(proj1 Jy)))as Sy;split;[exact(conj Sy Iy)|exists aa,ak;exact(conj Sy Ly)].
Qed.
End Qb3U.

Module Qb3V.
Import Qma QaUz Qax2 Qp7 QatP QZ Qkv QnQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbOz Qpx QbjJ QnJ QdA Qas Qke Qgw Qia Qb8 QeJ QaK Qdi Qa1 Qbj Qca Qak Qcc QaE QbQ Qaj Qc6 Qp1 QbE Qa5 QQ QaQ QbS Qcy Qbp Qab Qai QaH Qsl Qor QJ Qac Qag QTj QeX Qaa QN QG Qay Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.



Lemma YeWD {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Ys1 bs pl rows n bo arr tx log builder msg fence first s ->
Yakv s bs tx msg fence first.
Proof.
intros(((Tables & _) & _) & _).
exists(YR bs pl rows n bo arr tx log builder fence first).
split;[exact Tables|];split;left;left.
- right;right;right;right;right;split;reflexivity.
- right;right;right;left;left;left;split;reflexivity.
Qed.

Lemma Ye7U input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=Yfk start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbL start x ->source_work YI YU(dec_clock x)=Some j ->
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
let en:=Ybj(Ya2(dec_clock x))pc in
(forall root stack ev rec tail l u,
YaK(dec_clock x)ev rec tail ->
reached QG.entry_call start Yz en ->
nested_frames root stack((ev,rec)::tail) ->
rj_inv en ev rec tail l bs tx msg fence first en ->Yab en ev ->
evaluate(Yz,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u /\Yab u ev) /\
Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u /\
(tail=[] \/ forall items,
Ybs en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->
exists kept,Ybs u bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo kept /\
forall q,List.In q kept ->List.In q items)) ->
Head y /\YbL start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
pose proof Live as(Rd & _ & _).
pose proof Rd as((B & X) & CR).
pose proof B as(ev & rec & tail & root & stack & L & Nest & Spill & Launch & _).
pose proof(proj1 L)as(Ev & Cur & _).
assert(Cs:YaK(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l & Xs) & _).
destruct(Yi0(dec_clock x)en(dec_clock x)root stack ev rec tail l bs tx msg fence first Nest eq_refl
(conj Xs(conj(CR ev rec tail Cs)(fun addr _=>eq_refl))))as(Xen & Cen & _).
assert(Buf:Yab en ev).
{ destruct Bx as(e & r & tl & rt & st & L' & _ & _ & _ & _ & Buf & _).
pose proof(proj1(proj1 L'))as E;unfold YD in E,Ev;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev.
rewrite Ev in E;injection E as <-;exact Buf. }
pose proof(fun u Site=>Body root stack ev rec tail l u Cs Site Nest(conj Xen(conj Cen(fun a _=>eq_refl)))Buf)as Effects.
split.
2:{ apply(YbhZ input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf' Fe Gap.
pose proof(proj1(proj1 Xen))as(E & R & _).
change(Yaw en child prev)in S.
pose proof(proj1 S)as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
destruct(Effects u Site Call)as((((St & _) & _ & Obs) & Buffer) & _).
exact(conj(conj St Obs)Buffer). }
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Iter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(YlC _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct(Ynt(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(Effects u Site Call)as(((Xu & Cu & Ob) & _) & Owned & Rows).
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycn y bs tx msg fence first((ev,rec)::tail))
by exact(Yk0 u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(Yhz u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:YdV(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yl y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YbjO start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].

destruct(YTB start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp & _).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End(YeWD u _ _ _ _ _ _ _ _ _ _ _ _ Owned)). }
intros e r tail'(E & R & Ch).
pose proof(proj1(proj1 Xy))as(Et & Crt & _).
unfold YD in Et;rewrite Et in E;injection E as <-;rewrite Crt in R;injection R as <-.
pose proof(Ylb y ev rec _ Sp _ Ch)as Agree;injection Agree as <-.
apply(YalB u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
intros parent prev I.
destruct(Ylf _ _ _ _ _ Nest parent prev I)as(Above & Fp).
assert(Hi:YoX en u ev).
{ pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
intros a Xhi;apply Ob;split;[right;exact Xhi|].
intro Ex;subst a;rewrite Yq in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }

pose proof(YZX en u ev parent prev Hi Fp Above(proj1(proj2(proj1(proj2 Xen)))parent prev I))as Back.
destruct Rows as[->|Keep];[contradiction|].
pose proof(YalB(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo
eq_refl(proj2(proj2 Live)ev rec tail Cs))as Init.
destruct(YJ1 en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo
(Init parent prev I))as(items & R0 & Clear).
destruct(Keep items R0)as(kept & R1 & Sub).
apply(Y1F u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo kept R1).
intros r Ir b len c k' Alloc;exact(Clear r(Sub r Ir)b len c k'(Back b len Alloc)).
Qed.

Lemma Yd7e input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=Yfk start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbL start x ->source_work YI YU(dec_clock x)=Some j ->
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
let en:=Ybj(Ya2(dec_clock x))pc in
(forall root stack ev rec tail l u,
YaK(dec_clock x)ev rec tail ->
reached QG.entry_call start Yz en ->
nested_frames root stack((ev,rec)::tail) ->
rj_inv en ev rec tail l bs tx msg fence first en ->Yab en ev ->
evaluate(Yz,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u /\Yab u ev) /\
Ys1 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u /\
(tail=[] \/ forall items,
Ybs en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->
Ybs u bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items)) ->
Head y /\YbL start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
refine(Ye7U input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Run.
destruct(Body root stack ev rec tail l u Cs Site N J Buf Run)as(Packet & Read & Rest).
split;[exact Packet|split;[exact Read|]].
destruct Rest as[Nil|Keep];[now left|right].
intros items R;exists items;split;[exact(Keep items R)|auto].
Qed.
End Qb3V.

Module Qc1Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QjY QaAl QnJ QbJW QaVi QoH QY QT Qke Qan QaK QZ QTN QbQ Qaj Qm4 Qhk QaV Qp1 QdN Qeg QyH QQ Qa6 QbS Qgf Qab Qai QJ QaW Qac Qag Qaa QN QkW Qank QG Qet Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Theorem Yk54 input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n Yy<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(Yh guestFn_get_account)en ->YdQ en bs tx target) ->
let P:=fun s=>Yab s ev /\rj_inv h ev rec tail l bs tx msg fence first s /\
Yee s bs pl rows n bo arr tx log builder msg fence first /\
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
refine(YbPA body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Buf & J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Yej x y ev(f_equal(@Yx _)F)Buf)|].
exact(conj(Yi0 x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(Yjw x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(Yix x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Buf & J & Ix & L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(proj2(Yr8 stmt x y ev rec fuel o Check Mx Fr(conj St Buf)Call Flow))|].
exact(conj(YsC x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(Yqa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(proj2(YrN stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Buf & J & Ix & L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaN _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeK en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:YdQ en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(YaIo en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split.
{ apply(Yio en z ev).
- exact(Ysn en z _(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit)))Get _(or_intror(or_intror(or_intror eq_refl)))).
- intros i I;unfold Yj;unfold Ymm in I.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
refine(Y1a input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Sys Visit) (proj1 L)_ Kp Key Sp _ _ U V Get(N.le_trans _ _ _ Time T)).
all:try rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
all:lia.
- exact Buf. }
split.
+ exact(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+ exact(Yaiy input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.

Theorem Yg3U input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
(forall h,reached main sys body h ->Yl h=Yl s ->w2n target+20<=w2n bs \/(w2n Yy<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(Yh guestFn_get_account)en ->YdQ en bs tx target) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Yab s ev ->eval s Yan=Some(ValWord(n2w 71)) ->
evaluate(Yz,s)=(None,t) ->
(rj_inv s ev rec tail l bs tx msg fence first t /\Yab t ev) /\
Ys1 bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Buf Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
split.
2:{ exact(Yg3W input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b
D Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call). }
refine(Yc9F main sys s t root stack ev rec tail l 71 bs tx msg fence first(or_introl eq_refl)At Fetch Ms N _ Call).
intros h y r Site Eq Run Good.
destruct(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & (_ & Lh) & Ih).
assert(Bh:Yab h ev)by(change(Yab(Yl h)ev);rewrite Eq;exact Buf).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
destruct(Yk54 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b
D Sys Site U V Time Floor Order N Lim Ch Th(TK h Site Eq)
(conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih Lh)))Run Good)as(By & Jy & _).
exact(conj Jy By).
Qed.
End Qc1Y.

Module Qvp.
Import QciD.
Import Qaz.
Import Qctr.
Import QcGO QaD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbpB Qpx QnJ Qb3V QdA Qas QT Qan QaK Qdi Qa1 Qbj Qca Qak Qcc QaE Qaj Qc6 QuH Qpb QbE Qa5 QQ QaQ Qcy Qab Qai QaH Qor QJ Qaa QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.

Import Qc1Y Qj2 Q2Q QhR.
Definition YcSj(s t:state 64 HostMemory.HostMemory)j bs tx:Prop:=
~YbM s t j /\exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
eval(Ybj(Ya2 s)pc)Yan=Some(ValWord(w2w b)) /\
((w2n b=49 \/w2n b=63 \/w2n b=59) \/
w2n b=60 \/ (w2n b=71 /\selfbalance_ready(Ybj(Ya2 s)pc)bs tx)).

Lemma Yf5o input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->w2n(YE bs)+64<=w2n log ->
QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=Yfk start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbL start x ->source_work YI YU(dec_clock x)=Some j ->
Yez bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->
Yln x ->YcSj(dec_clock x)y j bs tx ->Head y /\YbL start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After KeyGap Past On Step Time Head Live Bx W(Ix0 & W0 & _)Meter(NC & pc & b & Pc & Fetch & Kind).
pose proof(Yn _ _ _ _ _ _ Sys Path)as At.
refine(Yd7e input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo
D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybj(Ya2(dec_clock x))pc)in *.
destruct(Y1Q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))
as(Ix & child & r & aa & ak & Fr & Lo & Gap & (E' & R' & _) & L).
pose proof(proj1(proj1(proj1 J)))as(E & R & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YeF x On)as(w & G & Pos & Tick).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Past))as Visit.
assert(Iter:reached main sys YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(YlC _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
destruct Kind as[Kind|[Copy|(Code & Ready)]].
{ destruct(YbBD input ctxt s0 k sys en u(w2n b)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Kind Sys Here U P TimeSys Floor Order N Lo J Ix L Buf Fetch Call)as(A & B).
refine(conj A(conj B _)).
right;intros items Rows.
exact(Yd7h input ctxt s0 k sys en u(w2n b)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak first(n2w 0)address lo items
D Kind Sys Here U P TimeSys Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call). }
{ unfold w2w in Fetch;rewrite Copy in Fetch.
destruct(YbGv input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D(proj1(YpZ x en Meter eq_refl))Buf Sys Here U P TimeSys Floor Order N Lo J Ix L Fetch Call)as(A & B).
refine(conj A(conj B(or_intror _))).
intros items Rows.
exact(Yesg input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak first(n2w 0)address lo items
D(proj1(YpZ x en Meter eq_refl))Buf Sys Here U P TimeSys Floor Order N Lo J Ix L Fetch Call Before KeyGap After Rows). }
unfold w2w in Fetch;rewrite Code in Fetch.
destruct(Ready ev E)as(cm & target & Lim & Msg & Tgt & TK).
pose proof(Yg3U input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak
D Sys Here U P TimeSys Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo J Ix L Buf Fetch Call)as Out.
refine(conj(proj1 Out)(conj(proj2 Out)(or_intror _))).
intros items Rows.
refine(Ye54 input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak first(n2w 0)address lo items
D Sys Here U P TimeSys Floor Order Before After N Lim Msg Tgt _ Lo J Ix L Rows Fetch Call).
intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption].
Qed.
End Qvp.

Module Qdxj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qakg Qavd QaKF QuW QaUz QbXS Qas QeJ QcK QaK QaE QbQ QaD Qp1 QQ QbS QsS Qbp QJ QeX QN QG Qad Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.

Import ListNotations.

Lemma YgkC {F}(start en u:state 64 F)root stack ev rec tail l op bs tx msg fence first hp:
mapped start ->reached QG.entry_call start Yz en ->
160<=op<=164 ->eval en Yan=Some(ValWord(n2w op)) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
Ycn en bs tx msg fence first((ev,rec)::tail) ->
Yab en ev ->Y7 en ->YdU en ->YaZU en ->
Yo en hp ->w2n hp<=scratchStart ->
evaluate(Yz,en)=(None,u) ->
(rj_inv en ev rec tail l bs tx msg fence first u /\Yab u ev) /\
YaPe en u ev rec hp(Yb2Z hp).
Proof.
intros M Site Range Fetch Men N X C Buf Arena Ready Scratch Ptr Hi Call.
pose proof(Yg2K en ev rec tail l hp X Ptr Hi Scratch)as Storage.
destruct(Yub en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32 & H64 & Gas & Align & _).
split.
- exact(Yjxv start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Storage
M Site Range Fetch Men N X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
- exact(Y3N start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena(Ybo _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
Qed.

Lemma YjxO(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo en op:
mapped start ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Y7 en ->(forall ev,YD en ev ->Yab en ev) ->
160<=op<=164 ->YdU en ->YaZU en ->
YcCc start bs pl rows n bo arr tx log buf address msg fence first lo op en.
Proof.
intros M Before After Arena Buf Range Ready Scratch u root stack ev rec tail l Site Bn Men Nest Xen Cen Witness Call.
pose proof(YQp en u _ Men Bn(YbJu op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Be & _).
pose proof Witness as(Pw & Rpe & Pfx & Pk).
pose proof Rpe as(hp & _ & _ & _ & H & A & Max & _).
destruct(YgkC start en u root stack ev rec tail l op bs tx msg fence first hp M Site Range Bn Men Nest Xen Cen
(Buf ev(proj1(proj1(proj1 Xen))))Arena Ready Scratch H Max Call)
as(((Xu & Cu & Ob) & _) & _ & Bs & Ts & Keep & _ & stop & Top & Al & Span).
refine(conj Cu(conj(ex_intro _ l Xu)(conj Ob(conj _ _)))).
- exists Pw;split;[|exact(conj Pfx Pk)].
exact(YEO en u bs tx msg fence first hp stop Pw Rpe H Top Al Span Bs Ts Dom Be Keep).
- intros parent prev I Back Live.
apply(packet_interval en u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp stop
Live H Top Al Span Before After Dom Be).
+ intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[exact Bs|exact Ts|apply J;cbn;tauto].
+ intros a _;exact(Keep a).
+ intros b len Alloc;left;exact(Back b len Alloc).
Qed.
End Qdxj.

Module Qvt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbOz QuW Qdxj QhR Qpx QbXS QdA Qke Qau Qb8 QaK Qdi Qa1 Qbj Qca Qak Qcc QaE Qaj Qc6 QaD QbE Qa5 QQ QaQ Qbp Qai QcL QaH QJ Qaa QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Lemma Yglc input ctxt s0 k lower head x y j pc(b:word 8)bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start driver head ->QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->lower<=clock y ->
let Head:=Yfk start bs pl rows n bo arr tx log buf address msg fence first lo in
Head(dec_clock x) ->YbL start x ->source_work YI YU(dec_clock x)=Some j ->
~YbM(dec_clock x)y j ->eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
let en:=Ybj(Ya2(dec_clock x))pc in
eval en Yan=Some(ValWord(w2w b)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->160<=w2n b<=164 ->
Yln x ->YaZU en ->Head y /\YbL start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Fetch Before After Range Meter Scratch.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ At(Ycf head x Past))as Visit.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(YlZ start x Ycc lower M(Yad guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
pose proof(proj1(YpZ x en Meter eq_refl))as Ready.
split.
- apply(YcbC start bs pl rows n bo arr tx log buf address msg fence first lo head x y j pc b M At Past On Step Live W NC Pc Fetch).
refine(YjxO start bs pl rows n bo arr tx log buf address msg fence first lo en _ M Before After Arena _ Range Ready Scratch).
destruct Bx as(e & r & tl & rt & st & L & _ & _ & _ & _ & Buf & _).
intros ev Act;change(YD x ev)in Act.
pose proof(proj1(proj1 L))as E;unfold YD in E,Act;rewrite E in Act;injection Act as <-;exact Buf.
- apply(YbhZ input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf Fe Gap.
destruct Live as((Full & C) & _).
destruct(proj1 Full)as(ev & rec & tail & root & stack & X & N & Spill & _).
pose proof(proj1 X)as(Ev & Cur & _).
assert(Cs:YaK(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(Yi0(dec_clock x)en(dec_clock x)root stack ev rec tail l bs tx msg fence first N eq_refl
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
pose proof(proj1(proj1 Xa))as(E & R & _).
change(Yaw en child prev)in S.
pose proof(proj1 S)as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof Ca as(owns & (hp & _ & _ & _ & Ptr & _ & Hi & _) & _).
destruct(YgkC start en u root stack ev rec tail l(w2n b)bs tx msg fence first hp
M Site Range Fetch Men N Xa Ca Buf Ba Ready Scratch Ptr Hi Call)as((((St & _) & _ & Obs) & Buffer) & _).
exact(conj(conj St Obs)Buffer).
Qed.
End Qvt.

Module Qdxk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD QQB QaYQ Qig QcH Qto Qas Qah QR6 QaK QQ Qab QJ Qac Q6C QN Qaq QG Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.


Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YMI start(Yl x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).


Lemma YhMf(a b:state 64 F):
mapped start ->reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 64)) ->
YlD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a ->
evaluate(Yz,a)=(None,b) ->C a ->C b.
Proof.
intros Ms Site Fetch(ev & rec & ca & cb & Fr & Low & Gap & St & _)Body Cache kb Key.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
assert(K:FLOOKUP(globals a)Yd2=Some(ValWord kb)).
{ pose proof(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,a) (proj1 M)eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & (h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & _).
assert(h=hp)by(change(Yo a h)in H;change(Yo a hp)in P;unfold Yo in H,P;rewrite H in P;injection P;auto).
subst h.

pose proof Layout as(_ & _ & _ & BT & TF & FM & MF & FH & Bs & _).
change(w2n Yy)with scratchStart in Max.
destruct(Yauy start a b ev rec(n2w 64)bs Ms Site ancestor_byte_checked Fetch Fr Low Gap St Bs ltac:(lia)Body)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:Yo b hp)by(unfold Yo;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(Yh4(Yl a)(Yl b)hp hp ws item R(N.le_refl _)_ D B _).
+ exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 M)eq_refl _ _ Body).

+ intros c len q Seg Fit;apply W.
* specialize(Record c len Seg);unfold YNi,YS,YA in *;lia.
* pose proof(Ykw(Yl a)hp ws item L R c len Seg)as(_ & _ & End).
unfold YA in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(Ycfz(Yl a)(Yl b)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros q Outside Bound;apply W;[exact Outside|lia].
Qed.
End Cache.
End Qdxk.

Module Qdxl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qf8 QiD Qciz Qto Qas Qah QaK Qaj Qba Qawa QuH QGB Qnq QQ Qbp Qab QJ Qac QN Qaq QG Qaz Qby QeY Qahp Qae.
Import QdO Qni.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydm Yz=true.
Proof. vm_compute;reflexivity. Qed.

Import ListNotations.

Theorem YlyP input ctxt s0 k a out bs pl rows n bo arr tx log buf msg fence first:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz a ->
eval a Yan=Some(ValWord(n2w 92)) ->
YlD bs pl rows n bo arr tx log builder msg fence first a ->
evaluate(Yz,a)=(None,out) ->
YMI start(Yl a)bs pl rows n bo arr tx log builder msg fence first ->
YMI start(Yl out)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder D start Site Fetch(ev & rec & ca & cb & Fe & Low & Gap & St & Rp & _)Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Rp as(hp0 & _ & _ & _ & Hp0 & Al & Hi0 & BT & TF & FM & MF & FH & Bs & Ts & _).
change(w2n Yy)with scratchStart in Hi0.
pose proof(Yfb input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1 & Ok2).
destruct(YJf input ctxt s0 k a D Site)as(block & kb & Al0 & B & Kb & Space).
rewrite Bs in B;injection B as <-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k a q u D Site R)as(b' & B' & K').
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as <-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YE bs)+52<=scratchStart)by lia.
destruct(Y4B input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Low Gap St Kb Sk KF SF Call)as(_ & Keys & Wint).



refine(Yefj start bs pl rows n bo arr tx log buf msg fence first a out M Call(fun key I=>Keys key(in_or_app _ _ _(or_introl I)))_).
intros key ws item hp old fresh warm Bind Work(_ & SK & KB & _)Ready Layout x End Cell.
rewrite Kb in Bind;injection Bind as <-.
pose proof Layout as(_ & _ & Max & _);change(w2n Yy)with scratchStart in Max.
apply Wint;[|lia].
destruct Cell as[(c & len & Seg & C)|Cell].
{ specialize(SK c len Seg);specialize(KB c len Seg).
unfold YS in KB,SK;unfold YA in C;unfold YRg;lia. }
pose proof(YHe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout x Cell)as Below.
split;[right;lia|].
destruct Cell as[C|[C|[C|(r & b & len & I & Seg & C)]]];unfold YA in C;try lia.
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _).
destruct(proj1 Group r I)as(_ & Away).
assert(Key:YR bs pl rows n bo arr tx log builder fence first(YE bs)64)
by(left;apply Qf8.active_key_region).
specialize(Away _ _ b len Key Seg);unfold YS in Away;lia.
Qed.
End Qdxl.

Module Qdxm.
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
Import QG QN QQ QaQ QJ Qbj Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa1.
Import Parameters.
Import SourceSemantics.
Import Qbp.
Import QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbj.
Import Qap Qae QoI QbQ Qaw QcL Qai Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru BBCopy Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.

Import Qciz QcH Qj2 Qto QlC Qaq QdL.
Theorem YhSQ input ctxt s0 k(s t:state 64 HostMemory.HostMemory)v ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz s ->Yl4 s v ->
w2n YF<=w2n bs ->QTW.Y1h s ->
mapped s ->Y7 s ->Yaw s ev rec ->Yab s ev ->
eval s Yan=Some(ValWord(n2w v)) ->
YlD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
evaluate(Yz,s)=(None,t) ->
YMI start(Yl s)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YMI start(Yl t)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros Decl start Site Kind Sponge Kready M A X Buf Fetch(child & r & a & b & Fr & Lo & Gap & St & L)Call.
pose proof(proj1 X)as(E & R & _ & Bank);pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Ptr & Align & Lim & _).

destruct(Yadz input ctxt s0 k s t v ev rec hp Decl Site Kind Kready M A X Buf Fetch Fr Lo Gap Ptr Lim Call)
as(_ & Keys & Interval).
refine(Yefj start bs pl rows n bo arr tx log buf msg fence first s t M Call Keys _).
intros kb world item top olds new hot _(Room & _)_ Cache Layout q End Cell.
pose proof(proj1 Layout)as P;change(Yo s top)in P.
unfold Yo in Ptr,P;rewrite Ptr in P;injection P as <-.
apply Interval;[|exact End].
destruct Cell as[(c & len & Seg & Cell)|Cell].
- unfold YA in Cell;destruct Seg as[(-> & _)|Seg];[lia|].
destruct Cache as(_ & _ & _ & Before & Ready).
pose proof(Ytb _ _ _ Ready _ _ Seg);lia.
- pose proof(YHe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell);lia.
Qed.
End Qdxm.

Module Qdxn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qd6 QjY QaAl QavQ QaCJ Qbie QciC QJf Q3j QjB QaIq Qasz Qas QeL QT QU Qke Qm7 Qau Qan QZ Qcw Qaj Qm4 Qhk QaV Qbr Qp1 Qeg QQ QbZ Qa6 QbS Qer Qab Qai Qcf QJ Qcn QeR Qac Qag Qaa QN QkW QG Qaw Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.



Theorem Yd7X input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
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
Yba start ws ->YbB h ws item kb bs pl rows n bo arr tx log builder msg fence first ->
(forall en z v,ext=true ->reached main sys(Yz7 ext)en ->
evaluate(Yz7 ext,en)=(Some(panSem.Return v),z) ->lower<=clock z ->
Y7 en ->Ya en(strlit "addr")(ev+n2w 240)%w ->
(exists aa ak,Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en) ->YbB en ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbB z ws item kb bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(fb,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ya0 t ev rec /\YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Work C0 Ext Run Good Low.
assert(Move:forall x y:state 64 HostMemory.HostMemory,Yl y=Yl x ->
Ya0 x ev rec /\YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ya0 y ev rec /\YbB y ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ intros x y Eq(St & C);exact(conj(YhF x y ev rec(f_equal(@Yx _)Eq)St)
(YcD x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq C)). }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(YaJ _ _ _ N)as((Fr & _ & _) & _).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaU r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(YcKm ws item kb bs pl rows n bo arr tx log builder msg fence first _ h h t h root stack ev rec tail l a b _ _ _ r C0 Ms S0 Bh Run Good)
as[(Done & Saved & _)|(u1 & l1 & _ & S1 & M1 & B1 & C1 & _ & _ & _ & R1 & F1)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l1 t F1)].
destruct(YfyL ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u1 l1 h root stack ev rec tail l a b _ _ _ _ r C1 Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & C2 & _ & _ & A2 & _ & R2 & F2);apply(Move l2 l1 F2).
destruct(Yfyv ws item kb bs pl rows n bo arr tx log builder msg fence first _ h u2 l2 h root stack ev rec tail l a b _ _ _ _ r C2 Ms S2 B2 R2 Good)
as[(Done & Saved & _)|(u3 & l3 & c & S3 & M3 & B3 & C3cache & _ & _ & Loc3 & R3 & F3)];[exact(conj(proj1(proj1(proj2(proj2 Done))))Saved)|apply(Move l3 l2 F3)].
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(Ykt _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ split;[exact(proj1(Yqa chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Lf))|].
exact(YaMI ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf C3cache). }
pose proof(YaMI ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I C3cache)as C4cache.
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
pose proof(Ygky u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")ws item kb
M4(conj N(conj I4(conj LF4(proj2 IS4))))C4cache A4 C4 E5)as C5.
destruct(YNL u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & _ & _ & aa & ak & B5).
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
apply(Move last l3 Ft).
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
pose proof(YcD u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Cz:YbB z ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ destruct ext.
- exact(Ext en z v eq_refl Site Body ltac:(lia)Arena5 Kaddr(ex_intro _ aa(ex_intro _ ak Ben))Cen).
- assert(Key:YdQ en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
exact(YaOf input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Site U P Body ltac:(lia)Work Sponge _ Kp Kb Kaddr Cen). }
assert(Post:exists a1 b1,Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 z).
{ destruct ext.
- exact(YbEk input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body).
- assert(Key:YdQ en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(YfL en bs tx _(YdD u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
destruct Ben as(_ & _ & (_ & Len) & Hen).
destruct(Yaiy input ctxt s0 k sys en z(ev+n2w 240)%w v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Site U P Time Sponge Order Hen Kaddr Key Fr Len Spen ltac:(pose proof(YaJ _ _ _ N)as((_ & Gap & _) & _);lia)Body)as(Hz & Lz).
pose proof(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Qaa.Yn _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1 Len)Sponge
_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exists aa,ak;exact(conj N(conj Iz(conj(conj(proj1(proj1(proj1 Iz)))Lz)Hz))). }
destruct Post as(a1 & b1 & Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(YfT h z u6 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl Bz)as B6.
pose proof(proj1(proj1(proj2(proj2 B6))))as St6.
split.
- exact(proj1(proj1(proj2(proj2(YOQ h u6 last root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 T 3 r Ct M6 B6 Tail Lf))))).
- exact(YaMI ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf
(YcD z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)).
Qed.
End Qdxn.

Module Qdxo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qdxn QJf Qcai QaVi Qto QT Qah Qke QR6 Qan QaK Qaj Qm4 Qp1 QdN Qeg QQ Qa6 QbS Qbp Qgf Qab Qai QJ QaW Qac Qaa Q6C QN QEZ QG QblC QVG Qap Qae QZ.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Theorem YhFU input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
(op=49 \/op=63 \/op=59) ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->
YMI start(Yl s)bs pl rows n bo arr tx log builder msg fence first ->
YMI start(Yl t)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op Yz4)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
assert(K:FLOOKUP(globals s)Yd2=Some(ValWord kb)).
{ pose proof(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,s) (proj1 Ms)eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(YcD t(Yl t)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(YdXq main sys s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
Byte At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(Yjw s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_ & Ih).
pose proof(Yix s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(YcD(Yl s)h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
destruct(Yi0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
assert(Ty:lower<=clock y).
{ pose proof(YaN _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct Kind as[->|[->| ->]].
- exact(Yd7X input ctxt s0 k _ YCA YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_balance_shape(proj1 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 ltac:(intros en z v E;discriminate E)Run Good Ty).
- exact(Yd7X input ctxt s0 k _ hash_tail YjM false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_extcodehash_shape(proj2 account_tails_checked)YxT Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 ltac:(intros en z v E;discriminate E)Run Good Ty).
- refine(Yd7X input ctxt s0 k _ size_tail YBq true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Work Ch0 _ Run Good Ty).
intros en z v _ AtCode Body Low _ Addr(aa & ak & _ & _ & _ & (RM & CacheCode & Idx) & _)CacheEn.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(YfVY input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
(ev+n2w 240)%w D Sys AtCode U V Low Floor Work CacheEn RM CacheCode Idx Order Addr Hi Fit Body).
Qed.
End Qdxo.

Module Qdxp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QjY QcZu QcZv QJf Qcai QjB Qa4j Qa5u Q7K Qto QT Qah Qke QR6 Qan QaK QaE QbQ Qaj Qm4 QaV Qp1 QdN Qeg QQ Qa6 QbS Qbp Qgf Qab Qai Qcf Qao QJ QaW Qcn Qac Qag Qaa Q6C QN QG Qet.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Local Opaque dispatcher.


Theorem YhSJ input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YdU h ->Yab h ev ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
Yba start ws ->YbB h ws item kb bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yaf r ->
Ya0 y ev rec /\YbB y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Work Cache Run Good.
pose proof Live as(N & J & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Ty:lower<=clock y).
{ pose proof(YaN _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YhSH input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Sys Site Time Order Bh Live Floor U V Work Cache Run Good Ty)
as[(Done & Saved & K)|(Warm & Code & u & last & aa & ak & Su & Mu & Bu & Au & Iu & Cu & G & Tail & Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YJ site(strlit "buffer_read")args ->
Yb6 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->
Yab v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y49 h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl
(Y6A h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YhSI u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r ws item kb Cu Mu Iu Bu Span Tail Good)as(St & Cl).
exact(conj(YhF last y ev rec(f_equal(@Yx _)Frame)St)(YcD last y ws item kb bs pl rows n bo arr tx log builder msg fence first Frame Cl)).
Qed.

Theorem YiG4 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
YdU s ->Yab s ev ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
eval s Yan=Some(ValWord(n2w 60)) ->
evaluate(Yz,s)=(None,t) ->
YMI start(Yl s)bs pl rows n bo arr tx log builder msg fence first ->
YMI start(Yl t)bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Cache kb Key.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(K:FLOOKUP(globals s)Yd2=Some(ValWord kb)).
{ pose proof(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,s) (proj1 Ms)eq_refl _ _ Call)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & Input).
exists ws,item;split;[exact Work|split;[exact Record|]].
refine(YcD t(Yl t)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl _).
refine(YdXq main sys s t 60 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first
ltac:(cbn;auto 8)At Fetch Ms Fr Lo Gap _ Call).
intros h y r Site Eq Run Good.
pose proof(Yjw s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_ & Ih).
pose proof(Yix s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(YcD(Yl s)h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Input)as Ch0.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(Yi0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X & R & _).
pose proof(Yej s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:YdU h).
{ intros child A;change(YxD(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YD(Yl s)child);rewrite <-Eq;exact A. }
exact(YhSJ input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb
D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Work Ch0 Run Good).
Qed.
End Qdxp.

Module Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiD Qig QcH QbOB Qqx QnJ Qto Quy Qas QT Qoq Qep Qah QIh QU QR6 QaK Qa1 Qbj Qap Qca Qox QbE QdL Qa5 QQ Qup QaQ Qcy Qab QaC QcO Qcf Qaf QJ Qcn Qac Quf Qblq Qaa Q6C QN Qaq QG Qad QcX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.


Import SourceSemantics.

Section Cache.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YMI start(Yl x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).

Lemma Ykf4(a b:state 64 F)ev rec(op:word 8):
mapped a ->YG ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 a ev rec ->
Yer a op ->eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,b) ->C a ->C b.
Proof.
intros M Fr Low Gap St Price Fetch Body Cache kb Key.
assert(K:FLOOKUP(globals a)Yd2=Some(ValWord kb)).
{ pose proof(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (Yz,a) (proj1 M)eq_refl _ _ Body)as Eq;cbn[snd]in Eq;rewrite <-Eq;exact Key. }
destruct(Cache kb K)as(ws & item & Work & Record & (h & H & A & Cap & L & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
pose proof Layout as(P & Al & Max & _).
assert(h=hp)by(change(Yo a h)in H;change(Yo a hp)in P;unfold Yo in H,P;rewrite H in P;injection P;auto).
subst h.
destruct(YEK a b ev rec hp op Price Fetch M Fr Low Gap St H Max Body)as(_ & Keys & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
assert(Hb:Yo b hp)by(unfold Yo;rewrite Keys;[exact H|cbn;tauto]).
exists ws,item;split;[exact Work|split;[exact Record|split]].
- exists hp;split;[exact Hb|split;[exact A|split;[exact Cap|split;[exact L|]]]].
refine(Yh4(Yl a)(Yl b)hp hp ws item R(N.le_refl _)_ D B _).
+ exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 M)eq_refl _ _ Body).
+ intros c len q Seg Fit;apply W.
pose proof(Ykw(Yl a)hp ws item L R c len Seg)as(_ & _ & End).
unfold YA in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
refine(Yqk(Yl a)(Yl b)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Layout Hb Al(conj(N.le_refl _)Max)_ _ D B _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros q Cell;apply W;exact(Ysq(Yl a)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm Layout q Cell).
Qed.

Definition Yefv(head:state 64 F)cut(pending:state 64 F ->word 8 ->Prop):Prop:=
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->cut<clock b ->YWt head a b ->~YaEe a ->
~Ya b(strlit "go")(n2w 0) ->C a ->C b) /\
(forall a b(op:word 8),reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,b) ->cut<clock b ->YWt head a b ->~Yer a op ->pending a op ->C a ->C b).

Theorem YhST head cut:
mapped head ->(cut<clock head ->Yal Yap(YcY head)=true ->C head) ->Yefv head cut(fun _ _=>True) ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->
YlD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)) ->
forall x,QbE.driver_prefix head x ->cut<clock x ->reached driver head Ycc x /\(Yal Yap x=true ->C x).
Proof.
intros Mh Seed(Finish & Other)Warm x Past.
induction Past as[|u v Past IH On Iter];intro Bound.
- split;[apply YasN|exact(Seed Bound)].
- destruct(YeF u On)as(w & Guard & NZ & Cl).
pose proof(evaluate_clock _ _ _ _ Iter)as Clock;change(clock v<=clock u-1)in Clock.
assert(Strict:clock v<clock u)by lia.
destruct(IH ltac:(lia))as(At & Live).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
intro Again.
assert(Origin:forall a b,Yl a=Yl(dec_clock u) ->Yl b=Yl v ->
clock b=clock v ->YWt head a b).
{ intros a b A B E;assert(Lt:clock b<clock u)by lia;exists u,v;exact(conj Past(conj On(conj Iter(conj Again(conj A(conj B(conj E Lt))))))). }
specialize(Live On).
destruct(Ya5x driver head _ v(YN _ _(proj1 Mh)_ _ Inside)Inside Iter)
as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
+ assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;destruct(YeF _ Again)as(ww & Test & Pos & _).
pose proof(YcI(dec_clock u)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Test;rewrite Go in Test;injection Test as <-;contradiction Pos;reflexivity. }
change(C fin).
apply(Finish mid fin Site Done End Bound(Origin mid fin Frame eq_refl eq_refl));[|exact Go|unfold YMI;rewrite Frame;exact Live].
intros(Kind & Clean);apply Go.
assert(Epi:forall ep,evaluate(Qep.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid).
{ destruct Clean as[Ok|(z & Snap & Count)];intro ep;[exact(YbcC mid ep(YN _ _(proj1 Mh)_ _ Site)Ok)|exact(Ya6g mid ep z(YN _ _(proj1 Mh)_ _ Site)Snap Count)]. }
destruct(Ycnv mid fin Done Epi Kind End)as(ep & Same & Exit).
exact(Yatr ep fin Exit).
+ set(a:=Ybj(Ya2(dec_clock u))pc)in *.

destruct(YQv a out Body)as(op & Fetch).
change(C out).
destruct(classic(Yer a op))as[Price|No].
* destruct(Yqp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock u)a eq_refl
(Warm u Past On ltac:(exact(N.lt_trans _ _ _ Bound Strict))))as(ev & rec & ca & cb & Fr & Lo & Gap & Stack & _).
exact(Ykf4 a out ev rec op(path_mapped _ _ _ _ Mh Site)Fr Lo Gap Stack Price Fetch Body Live).
* exact(Other a out op Site Fetch Body Bound(Origin a out eq_refl eq_refl eq_refl)No Logic.I Live).
Qed.
End Cache.

Theorem YldW start head cut bs pl rows n bo arr tx log buf address msg fence first lo:
mapped head ->(cut<clock head ->Yal Yap(YcY head)=true ->
YMI start(Yl head)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
Yefv start bs pl rows n bo arr tx log buf msg fence first head cut(fun _ _=>True) ->
Yc9W start head cut bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Seed Past Steps x y en u P On Run Next Time _ _ _ _.
pose proof(evaluate_clock _ _ _ _ Run)as Lt;change(clock y<=clock x-1)in Lt.
refine(proj2(YhST start bs pl rows n bo arr tx log buf msg fence first head cut M Seed Steps _ x P ltac:(lia))On).
intros z Q G T;destruct(Past z Q G T)as(_ & _ & _ & Warm & _);exact Warm.
Qed.


Import QjJ Qdxk Qciz Qdxl.

Import Qdxm Qj2 QiF QhR Qho QdA QbQ Qaw Qb8 Qai QcL Qc6 Qan Qqd.
Import HostMemory.
Import Qdxo Qcai Qcc QNK QuH Qp1 QZ Qke QaE.
Import Qdxp Qcte BBCopy.

Definition YhSs(a:state 64 HostMemory.HostMemory)bs tx(v:N) :=
(v=49 \/v=63 \/v=59) \/ v=60 /\YdU a \/ v=71 /\selfbalance_ready a bs tx.

Definition YfyF a bs tx msg fence first v:=
YhSs a bs tx v \/ 160<=v<=164 /\Ydln a bs tx msg fence first.

Definition YfyU(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first head cut :=
Yefv start bs pl rows n bo arr tx log buf msg fence first head cut(fun a op=>List.In(w2n op)Yfi /\ w2n op<>60 /\ ~YfyF a bs tx msg fence first(w2n op)).

Theorem YlsD input ctxt s0 k sys head cut bs pl rows n bo arr tx log buf address msg fence first lo ws item lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=cut ->Yq7 head(cut+1) ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YbR head bs ws item ->Yba start ws ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
YfyU start bs pl rows n bo arr tx log buf msg fence first head cut ->
Yc9W start head cut bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start M Base Sponge U P Le Meter Sys Path TimeSys Cache Work Past Steps.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Path))as Mh.
refine(YldW start head cut bs pl rows n bo arr tx log buf address msg fence first lo Mh _ Past _).
2:{
destruct Steps as(Finish & Other);split;[exact Finish|].
intros a b op At Fetch Run Time Origin No _.
pose proof Origin as(pre & next & Prefix & On & _ & _ & Frame & _ & _ & Strict).
destruct(Past pre Prefix On ltac:(lia))as(((Full & Own) & _) & (ev & rec & tail & root & stack & X & N & Spill & _ & _ & Buf & _) & Index & Warm & _).
pose proof(Yqp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(dec_clock pre)a Frame Warm)as Live.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Path At))as Site.
destruct(classic(YjQ op))as[Ar|Ar].
- exact(YhDL bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k a b op D M Site Ar Fetch Live Run).
- destruct(classic(w2n op=64))as[B|B].
+ unfold w2w in Fetch;rewrite B in Fetch.
exact(YhMf start bs pl rows n bo arr tx log buf msg fence first a b M Site Fetch Live Run).
+ destruct(classic(w2n op=92))as[T|T].
* unfold w2w in Fetch;rewrite T in Fetch.
exact(YlyP input ctxt s0 k a b bs pl rows n bo arr tx log buf msg fence first D Site Fetch Live Run).
* destruct(classic(Yl4 a(w2n op)))as[Mem|Miss].
2:{ destruct(classic(YfyF a bs tx msg fence first(w2n op)))as[Account|Rest].
2:{ apply(Other a b op At Fetch Run Time Origin No);split.
2:{ split;[|exact Rest]. intro Copy;apply Rest;left;right;left.
exact(conj Copy(proj1(YpZ pre a(Meter pre Prefix On ltac:(lia))Frame))). }
destruct(YaCs a _ Miss(Yabd a op Ar B T No))as[Writer|(_ & Bad)];[exact Writer|].
exfalso;exact(proj2(proj2(YpZ pre a(Meter pre Prefix On ltac:(lia))Frame))_ Bad). }
pose proof(proj1 X)as(Ev & Cur & _).
assert(Cs:YaK pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(Yi0 pre a pre root stack ev rec tail l bs tx msg fence first N Frame
(conj Xs(conj(Own ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
pose proof(proj1(proj1 Xa))as(E & R & _).
destruct Account as[Account|(Range & Logs)].
2:{ pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Path)(Ycf head pre Prefix))as Visit.
pose proof(YlZ start pre Ycc lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(A:Y7 a)by(change(Y7(Yl a));rewrite Frame;exact Arena).
assert(F:Yab a ev)by(change(Yab(Yl a)ev);rewrite Frame;exact Buf).
pose proof(proj1(YpZ pre a(Meter pre Prefix On ltac:(lia))Frame))as Span.
exact(Yjw9 start a b root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
M Site Range Fetch N Xa F A Span Logs Run). }
destruct Live as(child & r & aa & ak & Fr & Lo & Gap & (E' & R' & _) & L).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
pose proof(YJR(dec_clock pre)a _ _ _ _ _ _ _ _ _ _ _ _ Frame Index)as Ix.
unfold w2w in Fetch;destruct Account as[Kind|[(Code & Span)|(Code & Ready)]].
{ exact(YhFU input ctxt s0 k sys a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Kind Sys(Yn _ _ _ _ _ _ Path At)U P TimeSys Sponge Order N
Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run). }
{ rewrite Code in Fetch.
assert(Buffer:Yab a ev)by(change(Yab(Yl a)ev);rewrite Frame;exact Buf).
exact(YiG4 input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak
D Span Buffer Sys(Yn _ _ _ _ _ _ Path At)U P TimeSys Sponge Order N
Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run). }
rewrite Code in Fetch;destruct(Ready ev E)as(cm & target & Lim & Msg & Tgt & TK).
exact(Yk56 input ctxt s0 k sys a b lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak
D Sys(Yn _ _ _ _ _ _ Path At)U P TimeSys Sponge Order N Lim Msg Tgt
ltac:(intros h _ F;destruct TK as[Low|[High|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])
Lo(conj Xa(conj Ca(fun addr _=>eq_refl)))Ix L Fetch Run). }
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Sys Path)(Ycf head pre Prefix))as Visit.
pose proof(YlZ start pre Ycc lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Fr:Yl a=Yl pre)by exact Frame.
assert(A:Y7 a)by(change(Y7(Yl a));now rewrite Fr).
assert(E:Yaw a ev rec)by(change(Yaw(Yl a)ev rec);now rewrite Fr).
assert(F:Yab a ev)by(change(Yab(Yl a)ev);now rewrite Fr).
unfold w2w in Fetch.
exact(YhSQ input ctxt s0 k a b(w2n op)ev rec bs pl rows n bo arr tx log buf msg fence first
D Site Mem Sponge(YQB start a M Base Site) (path_mapped _ _ _ _ M Site)A E F Fetch Live Run).
}
intros Bound On.
destruct(Past(YcY head) (prefix_entry head)On Bound)as(_ & _ & _ & Warm & _).
destruct(Yqp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
(dec_clock(YcY head))head eq_refl Warm)as(ev & rec & ca & cb & _ & _ & _ & _ & L).
exact(YluE input ctxt s0 k sys driver head bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item
D Sys Path Cache Work(proj1 L)).
Qed.
End Qpz.

Module QaSD.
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
Import QG QN QQ QaQ QJ Qbj Qa1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa1.
Import Parameters.
Import SourceSemantics.
Import Qbp.
Import QQ.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qbj.
Import QoI QbQ Qaw QcL Qai Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru BBCopy Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QhR QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QdA QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qga Qlg.
Import ListNotations.
Import QiF Qpz QcX Qcn.
Definition YcRF:list N:=YbTt.
Lemma Yf2v v:List.In v Yfi ->v<>49 ->v<>59 ->v<>60 ->v<>63 ->List.In v YcRF.
Proof.
intros W A B C D.
assert(T:forallb(fun x=>existsb(N.eqb x)(49::59::60::63::YcRF))Yfi=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)T v W)as In;apply existsb_exists in In as(u & U & E).
apply N.eqb_eq in E;subst u;destruct U as[<-|[<-|[<-|[<-|U]]]];congruence || assumption.
Qed.

Section Residual.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation W := (@YlD HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Ix := (fun x:state 64 HostMemory.HostMemory=>Yee x bs pl rows n bo arr tx log builder msg fence first).

Local Abbreviation RH := (Ys1(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first).
Definition YbZK(head:state 64 HostMemory.HostMemory)lower:Prop:=
(forall a b,reached driver head Ybv a ->Ya a(strlit "done")(n2w 1) ->
evaluate(Ybv,a)=(None,b) ->clock b=lower ->YWt head a b ->~YaEe a ->
~Ya b(strlit "go")(n2w 0) ->RH a ->RH b) /\
(forall a b(op:word 8),reached driver head Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
evaluate(Yz,a)=(None,b) ->clock b=lower ->YWt head a b ->RH a ->~Yl4 a(w2n op) ->w2n op<>49 ->w2n op<>63 ->w2n op<>59 ->w2n op<>60 ->(w2n op=71 ->~selfbalance_ready a bs tx) ->
(160<=w2n op<=164 ->~log_ready a bs tx msg fence first) ->
(~YjQ op ->w2n op<>64 ->w2n op<>92 ->~Yav8 a op ->~Yer a op ->List.In(w2n op)YcRF ->
(forall ev,YD a ev ->Ybh a ev 16=0 ->w2n op=71 \/w2n op=74) ->Ix b) /\
(Ix b ->~YjQ op ->w2n op<>64 ->w2n op<>92 ->~YaSB a op ->~Yer a op ->List.In(w2n op)YcRF ->W b)).



End Residual.
Section JointSteps.
Variables start head:state 64 HostMemory.HostMemory.
Variables bs pl rows n bo arr tx log buf address msg fence first:word 64.
Variable lo:N.
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Earlier:=(YAb start head bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Ydyf {F}(s t:state 64 F)j bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
~YbM s t j /\exists pc(b:word 8),
eval s(Ya7(strlit "ev")0)=Some pc /\
let en:=Ybj(Ya2 s)pc in
eval en Yan=Some(ValWord(w2w b)) /\160<=w2n b<=164 /\(YaZU en \/YdM9 en bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Ybr1(start head:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf address msg fence first lo:Prop:=
let Head:=Yfk start bs pl rows n bo arr tx log buf address msg fence first lo in
(forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->
Yal Yap y=true ->clock y=lower ->Yln x ->Head(dec_clock x) ->YbL start x ->
source_work YI YU(dec_clock x)=Some j ->YbHo(dec_clock x)y j ->~Ydyf(dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo ->
~YcSj(dec_clock x)y j bs tx ->Head y /\YbL start y).


 
Lemma YfSl cut a b:
Earlier cut ->YWt head a b ->cut<clock b ->
Ys1 bs pl rows n bo arr tx log builder msg fence first b.
Proof.
intros Past(pre & next & Prefix & On & Run & Active & _ & Frame & Eq & _)Strict.
destruct(Past next(QbE.prefix_next head pre next Prefix On Run)Active ltac:(lia))
as(_ & _ & Ix & Warm & _).
exact(Y1Q bs pl rows n bo arr tx log builder msg fence first(dec_clock next)b Frame(conj Ix Warm)).
Qed.

Definition Yfwz(start head:state 64 HostMemory.HostMemory)cut bs tx:Prop:=
forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
clock y=cut+1 ->YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
Yca9(dec_clock x)y j bs tx ->YAz y base /\YDJ x y credit.

 
Definition YhOe(start head:state 64 HostMemory.HostMemory)cut bs pl rows n bo arr tx log buf msg fence first:=
forall x y en u,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
clock y=cut+1 ->reached YU(dec_clock x)Yz en ->
eval en Yan=Some(ValWord(n2w 84)) ->
evaluate(Yz,en)=(None,u) ->clock y<=clock u ->
YMI start(Yl x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.

Definition YcnL lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->
(Yq7 head(cut+1) ->
(YhOe start head cut bs pl rows n bo arr tx log buf msg fence first \/
YfyU start bs pl rows n bo arr tx log buf msg fence first head cut) /\
Yfwz start head cut bs tx) /\
(Yq7 head cut ->Ybr1 start head cut bs pl rows n bo arr tx log buf address msg fence first lo /\
YbZK bs pl rows n bo arr tx log builder msg fence first head cut).

Definition YhIB lower:Prop:=
YeIZ start head bs pl rows n bo arr tx log buf address msg fence first lo lower \/YcnL lower.

Theorem YevP lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped start ->base_addr start=n2w sourceBase ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(exists n,Yys 1 head=Some n /\n<=30000002) ->
(forall ev,YD head ev ->Ydp head ev) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YH<=w2n tx ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n YF<=w2n bs ->
(exists ws item,YbR head bs ws item /\Yba start ws) ->
YcnL lower ->forall cut,lower<=cut ->Earlier cut ->Yq7 head cut.
Proof.
intros Decl Equal M B0 main Sys Path TimeSys U P Meter Aligned Journal After Before KeyGap Sponge(ws & item & Init & Workspaces)Steps.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose(CacheAt:=fun c=>Yc9W start head c bs pl rows n bo arr tx log buf msg fence first).
assert(MeterAt:forall cut,lower<=cut ->Earlier cut ->meter_steps head(cut+1) ->CacheAt(cut+1) ->
meter_steps head cut /\CacheAt cut).
{ intros cut Le EarlierAt Advances Older.
assert(Prev:Yq7 head(cut+1))by exact(Ybhm head(cut+1) (Yb3M head Meter Aligned)Advances).
destruct(proj1(Steps cut Le EarlierAt)Prev)as(Cases & Pending).
assert(Next:Yg76 start head cut bs tx).
{ intros x y Prefix On Run Active Time Bank Arena base credit Live Cap j Work Kind.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
- exact(Pending x y Prefix On Run Active Eq Bank Arena base credit Live Cap j Work Kind).
- destruct(Advances x y Prefix On Run Active ltac:(lia)base credit Live Cap)as(remaining & (Gas & Align) & Bound).
split;[exact Align|intros e _ _ _ _;exists remaining;auto]. }
assert(Cache:Yc9W start head cut bs pl rows n bo arr tx log buf msg fence first).
{ destruct Cases as[Done|Rest].
- intros x y en u Prefix On Run Active Time.
destruct(N.eq_dec(clock y)(cut+1))as[Eq|Gt].
+ exact(Done x y en u Prefix On Run Active Eq).
+ exact(Older x y en u Prefix On Run Active ltac:(lia)).
- rewrite Equal in B0,M,Root,Sys,Rest,U,P,EarlierAt,Workspaces |- *.
exact(YlsD input ctxt s0 k sys head cut bs pl rows n bo arr tx log buf address msg fence first lo ws item lower
Decl M B0 Sponge U P Le Prev Sys Path TimeSys Init Workspaces EarlierAt Rest). }
split;[|exact Cache].
assert(StepAt:YaIc start head cut).
{ assert(Block:forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->Yagv x).
{ intros x Pr On Time;destruct(EarlierAt x Pr On Time)as((_ & Owned & _) & _).
exact(YhLh x bs tx msg fence first Owned). }
rewrite Equal in B0,M,Root,Sys,Cache,Next,U,P,EarlierAt,Workspaces |- *.
exact(YdfF input ctxt s0 k head cut Decl M Root Block
(Yk5Y input ctxt s0 k head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M Root Sponge U P Le EarlierAt
(YhuR input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M Sys Path TimeSys Sponge U P Le EarlierAt
(Yjxr(set_clock k s0)head cut bs pl rows n bo arr tx log buf address msg fence first lo M Root EarlierAt
(YlDI input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M B0 Sys Path TimeSys U P Journal After EarlierAt
(Yleb input ctxt s0 k sys head lower cut bs pl rows n bo arr tx log buf address msg fence first lo
Decl M B0 Sys Path TimeSys U P EarlierAt Cache Next)))))). }
pose proof(Ygku start head lower cut M B0 Root U P Le
(fun x Pr On Time=>proj1(proj2(EarlierAt x Pr On Time)))StepAt)as Transition.
exact Transition. }
intros cut Le EarlierAt.
assert(Go:forall d c,clock head<=c+d ->cut<=c ->meter_steps head c /\CacheAt c).
{ induction d as[|d IH]using N.peano_ind;intros c Span High.
- split.
+ intros x y Prefix On Run Active Time.
pose proof(YaH _ _ _ _(Ycf head y
(QbE.prefix_next head x y Prefix On Run)));lia.
+ intros x y en u Prefix On Run Active Time.
pose proof(YaH _ _ _ _(Ycf head y
(QbE.prefix_next head x y Prefix On Run)));lia.
- destruct(IH(c+1)ltac:(lia)ltac:(lia))as(Adv & Cache).
refine(MeterAt c ltac:(lia)_ Adv Cache).
intros x Prefix On Time;exact(EarlierAt x Prefix On ltac:(lia)). }
exact(Ybhm head cut(Yb3M head Meter Aligned)
(proj1(Go(clock head)cut ltac:(lia) (N.le_refl _)))).
Qed.

Theorem Yfum lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
mapped start ->base_addr start=n2w sourceBase ->
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(exists n,Yys 1 head=Some n /\n<=30000002) ->
(forall ev,YD head ev ->Ydp head ev) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YH<=w2n tx ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n YF<=w2n bs ->
(exists ws item,YbR head bs ws item /\Yba start ws) ->
YhIB lower ->YeIZ start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros Decl Equal M B0 main Sys Path TimeSys U P Meter Aligned Journal After Before KeyGap Sponge Seed[Direct|Steps];[exact Direct|].
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
intros cut Le EarlierAt.
pose proof(YevP lower input ctxt s0 k sys Decl Equal M B0 Sys Path TimeSys U P
Meter Aligned Journal After Before KeyGap Sponge Seed Steps cut Le EarlierAt)as Past.
destruct(proj2(Steps cut Le EarlierAt)Past)as(Packet & Finish & Dispatch).
split;[|split].
2:{ intros a b At Done Run Time Origin Other Go Live.
destruct(N.eq_dec(clock b)cut)as[Eq|Gt].
- exact(Finish a b At Done Run Eq Origin Other Go Live).
- exact(YfSl cut a b EarlierAt Origin ltac:(lia)). }
- intros x y j Prefix On Eval Active Time Head Bank Work Pending.
destruct(N.eq_dec(clock y)cut)as[Eq|Gt].
2:{ destruct(EarlierAt y(QbE.prefix_next head x y Prefix On Eval)Active ltac:(lia))
as(Sep & Buf & _);exact(conj Sep Buf). }
destruct(YeF x On)as(w & G & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock y<=clock x-1)in T.
pose proof(Past x Prefix On ltac:(lia))as Bound.
destruct(classical_dec(Ydyf(dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo))as[(NC & pc & b & Pc & Fetch & Range & Scratch)|Other].
{ rewrite Equal in U,P,Root,Head,Bank |- *.
destruct Scratch as[Scratch|Prepared].
2:{ exact(Ygld input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Range After Bound Prepared). }
exact(Yglc input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Before After Range Bound Scratch). }
destruct(classical_dec(YcSj(dec_clock x)y j bs tx))as[Account|Rest].
{ pose proof(proj2(proj2(EarlierAt x Prefix On ltac:(lia))))as Joint.
rewrite Equal in U,P,Sys,Head,Bank |- *.
exact(Yf5o input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo
Decl U P Sys Path TimeSys Sponge Before After KeyGap Prefix On Eval ltac:(lia)Head Bank Work Joint Bound Account). }
refine(Packet x y j Prefix On Eval Active Eq Bound Head Bank Work _ Other Rest).
destruct Pending as[Cleanup|(No & pc & b & Pc & Fetch & NE & NS & Kind)];[now left|].
right;split;[exact No|];exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact NE|split;[exact NS|]]]].
destruct Kind as[Hit|(_ & Bad)];[exact Hit|].
exfalso;exact(proj2(proj2(YpZ x(dec_clock x)Bound eq_refl))_ Bad).
- intros a b op At Fetch Run Time Origin Live No A D B C Self.
destruct(N.eq_dec(clock b)cut)as[Eq|Gt].
2:{ destruct(YfSl cut a b EarlierAt Origin ltac:(lia))as(Ix & Warm).
split;intros;assumption. }
pose proof Origin as(pre & next & Prefix & On & _ & _ & Frame & _ & _ & Strict).
destruct(YpZ pre a(Past pre Prefix On ltac:(lia))Frame)as(Copy & _ & Safe).
assert(Not60:w2n op<>60)by(intro H;exact(C H Copy)).
assert(Classify:YcxA a(w2n op) ->List.In(w2n op)YcRF).
{ intros[W|(_ & Bad)];[exact(Yf2v _ W A B Not60 D)|exfalso;exact(Safe _ Bad)]. }
destruct(classical_dec(160<=w2n op<=164 /\log_ready a bs tx msg fence first))as[(Range & Ready)|Other].
{ destruct(YjxB start head lower cut bs pl rows n bo arr tx log buf address msg fence first lo a b op
M B0 U P Root Le EarlierAt Past At Fetch Run Time Origin Live Range Ready)as(I & W).
split;intros;assumption. }
destruct(Dispatch a b op At Fetch Run Eq Origin Live No A D B Not60 Self
(fun Range Ready=>Other(conj Range Ready)))as(I & W).
split;[intros Ar H J K L R;exact(I Ar H J K L(Classify R))|
intros Ix Ar H J K L R;exact(W Ix Ar H J K L(Classify R))].
Qed.
End JointSteps.
End QaSD.

Module Qc1Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QaSD Qvg QJf Qto Qh0 QcH QjB Q8u Qas QR6 QbE Qbj Qa5 Qc6 QaQ QJ QU QY.
Open Scope N_scope.
Import SourceSemantics Parameters.
Import QN QQ Qac Qcy.
Local Opaque evaluate Yi guestAst.

Lemma layout_head_cache(start x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb:
FLOOKUP(globals x)Yd2=Some(ValWord kb) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YMI start(Yl x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros Key(ws & item & L & Work & _ & Placed & _ & Prefix & Gap & _)k K.
change(FLOOKUP(globals x)Yd2=Some(ValWord k))in K;rewrite Key in K;injection K as <-.
exists ws,item;split;[exact Work|split].
2:{ exact(YcD x(Yl x)ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl Prefix). }
intros b len[(-> & ->)|Seg].
- destruct Placed as(beg & last & Min & tab & bound & kinds & live & child & Slot & End & _).
pose proof(proj1 Prefix)as(hp & _ & _ & _ & _ & _ & (_ & Ptr) & _ & Below & _).
unfold Yj in Ptr;rewrite Slot in Ptr;injection Ptr as ->;left;lia.
- destruct(Gap bs 80 b len(or_introl(conj eq_refl eq_refl))Seg);[now right|now left].
Qed.
End Qc1Z.

Module QaIv.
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
Import QY QT Qah QU QRN QeO QHd Qce QaK QbF Qap QaE QaV QQ Qbp QaH Qbq Qcf QJ Qac QiU QN QEZ Qatl Qay Qbh QgS QcZ QhH.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

 
Lemma Ycmk {F}(x z:state 64 F)ev rec err rv:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->YD x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Ybd x ->
Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->
spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap Ev Cur(empty & Empty)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Yca _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yj x ev 64)as[reg]eqn:R;destruct(Yj x ev 192)as[spill]eqn:S;destruct(Yj x ev 184)as[spent]eqn:P.
pose proof(YeC x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(YeC x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybh;rewrite R,S.
exact(Ycoq x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P
(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.

Lemma Yg7m {F} (op:N) (Kind:List.In op Yapf)main(start a out:state 64 F)ev rec:
Ya0 a ev rec ->reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->

let Q:=fun y:state 64 F=>spendable y ev<=spendable a ev /\YD y ev /\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybd y in
(forall h y r,reached main start(Yh(Yt8 op))h ->
Yl h=Yl a ->evaluate(Yh(Yt8 op),h)=(r,y) ->Yaf r ->
spendable y ev<=spendable a ev) ->
evaluate(Yz,a)=(None,out) ->YD out ev /\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec) /\spendable out ev<=spendable a ev.
Proof.
intros Live Site Fetch M Fe Gap Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W & St).
split;[unfold spendable,Ybh,Yj;now rewrite(f_equal(@memory 64 _)SF:memory y=memory x)|].
unfold YD,Ybd in *;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yt8 op))h ->
Yl h=Yl a ->evaluate(Yh(Yt8 op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev & Cur & (w & W) & _).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YD in *.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->
keeps_key key allow(Yh(Yt8 op))=true -> FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Yt8 op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en z op _ _ ret(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en z op _ _ exn(YSC op Kind) (YSB op Kind)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Act z _ Run Logic.I)as(Wz & Ez & Cz & _);exact(conj Ez(conj Cz Wz)).
- destruct(Act z _ Run eq_refl)as(Qz & Ez & Cz & Bz).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Ynl entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
split;[unfold YD;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ez|].
split;[rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Cz|].
change(spendable(Yl out)ev<=spendable a ev);rewrite End.
exact(N.le_trans _ _ _(Ycmk entry u ev rec err v Mz Fe Gap Ez Cz Bz Arg Exec)Qz).
Qed.
End QaIv.

Module Qa5H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import QaE5 QoW QhR QY Qgw Qia Qga QcW QZ Qap Qcc QaE QbS Qq7 QN QjL Qbh QgS Qjp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.

 
Theorem YdC0 {F}(s t:state 64 F)ev rec tail origin stack base n child fresh kind msg:
nested_frames origin stack((ev,rec)::tail) ->YaK s ev rec tail ->
YD t child ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) ->
YG child ->w2n fresh+104<=w2n child ->w2n child+280<=w2n rec ->
kind<>n2w 0 ->Yiq t fresh ev rec kind msg ->
Ydp t ev ->Ydp t child ->
YdV s t ev rec ->YgO s ev rec=1 ->
spendable t ev+spendable t child+2<=spendable s ev ->
YBO s base n ->YAz t base /\exists next,Yfv t next /\next<=n.
Proof.
intros Nest(Es & Rs & Spill)Et Rt Frame Room Below NZ Link Parent Child Obs On Drop
(Input & e & r & A & C & Al & Ch & Kind).
unfold YD in A;change(FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))in Es.
rewrite Es in A;injection A as <-;rewrite Rs in C;injection C as <-.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
split.
- destruct(Yb4F s t base ev rec Gap Ch Kind Obs)as(Old & Root).
exists child,fresh;refine(conj Et(conj Rt(conj Child(conj _ Root)))).
refine(al_link t base fresh child ev rec Room Frame Below Gap Fr _(proj1(proj2 Link))Parent Old).
unfold Yj;rewrite(proj1 WORD_ADD_0);exact(proj1 Link).
- assert(High:YUg tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _ =>
destruct(YaJ _ _ _ Old)as(G & _);exact(YadK parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Ygp t tail=Ygp s tail).
{ apply(Y4E s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Yo4 s t ev rec _ _ Spill(proj1(Ypi _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Ygp s((ev,rec)::tail)).
{ apply(YJn s);[exact Input|exists ev,rec,((ev,rec)::tail);auto 8]. }
assert(New:spill_chain t child fresh((child,fresh)::(ev,rec)::tail)).
{ exact(spill_child t child fresh ev rec kind msg _ NZ Link End). }
exists(Ygp t((child,fresh)::(ev,rec)::tail));split.
+ exists child,fresh,((child,fresh)::(ev,rec)::tail);auto 8.
+ rewrite N.
change(spendable t child+1+YgO t child fresh+
(spendable t ev+1+YgO t ev rec+Ygp t tail)<=
spendable s ev+1+YgO s ev rec+Ygp s tail).
assert(Bit:forall f q,YgO t f q<=1)by(intros;unfold YgO;destruct(_ && _)%bool;lia).
pose proof(Bit ev rec)as B;specialize(Bit child fresh);lia.
Qed.
End Qa5H.

Module QasW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE5 QoW Qa5H QhR QaHx QdA Qgw Qb8 Qga QcW QaK Qdi Qa1 Qbj Qap Qca Qak Qcc QaE QbQ Qa5 QQ QbZ QbS Qcy Qbp Qab QaH Qor QJ Qac QSU QN QG Qay QgS Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.

Definition YlF {F}(s t:state 64 F)ev rec:Prop:=
YdV s t ev rec /\Ydp t ev /\
((YD t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev) \/
exists child fresh kind msg,
YD t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord fresh) /\
YG child /\w2n fresh+104<=w2n child /\w2n child+280<=w2n rec /\
kind<>n2w 0 /\Yiq t fresh ev rec kind msg /\Ydp t child /\
spendable t ev+spendable t child+2<=spendable s ev).

Lemma YjpK {F}(start s t:state 64 F)base credit j pc(b:word 8):
mapped start ->reached QG.entry_call start Ycc s ->
Yal Yap s=true ->evaluate(YU,dec_clock s)=(None,t) ->
YbL start s ->Y7 s ->YBO s base credit ->credit<=30000002 ->
source_work YI YU(dec_clock s)=Some j ->~YbM(dec_clock s)t j ->
eval(dec_clock s)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock s))pc)Yan=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached QG.entry_call start Yz en ->reached YU(dec_clock s)Yz en ->Yab s ev ->Yl en=Yl s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaK s ev rec tail ->
Yaw s ev rec ->Ydp s ev ->
eval en Yan=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->
YlF en u ev rec) ->YAz t base /\YDJ s t credit.
Proof.
intros M At On Run(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(YeF s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YU(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YlC _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(Ynt(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:Ydp s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold YD in E,A;rewrite E in A;injection A as <-;exact L. }
set(en:=Ybj(Ya2(dec_clock s))pc)in *.
pose proof(YlC _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya4 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
assert(Result:YlF s t ev rec).
{ change(YlF en(Yl t)ev rec);rewrite End.
exact(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call). }
destruct(YHh(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
destruct Result as(Obs & Len & [(Et & Rt & Pay)|(child & fresh & kind & msg & Et & Rt & FrC & Room & Below & NZ & Link & LenC & Pay)]).
- split.
+ exact(Ya0w s t base credit ev rec Meter E R Gap Obs Et Rt(or_intror Len)).
+ intros _ _ _ _ _;exact(YbuW s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)Pay(proj1 Meter)).
- destruct(YdC0 s t ev rec tail root stack base credit child fresh kind msg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Meter)as(Align & Next).
split;[exact Align|intros _ _ _ _ _;exact Next].
Qed.
End QasW.

Module QavU.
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
Import QTS QaIv QasW QT QU Qeq QeO Qgw QpG Qga QaK QZ QbF Qap QaE Qgx QQ Qbp QaH QJ Qac Q7B QiU QN QEZ Qay QgS QhH.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.

Lemma Y68 op:List.In op[240;241;242;244;245;250] ->
exists n,YfR(n2w op)dispatcher=Some(n,Some(handler_leaf(YW5 op))).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];eexists;reflexivity. Qed.

Definition YqH {F}(a z:state 64 F)ev rec:Prop:=
YD z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
Ybd z /\YdV a z ev rec /\Ydp z ev /\spendable z ev<=spendable a ev.

Theorem YbBM {F} op main(start a out:state 64 F)ev rec:
List.In op[240;241;242;244;245;250] ->
reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(panSem.Return r),y) ->
YlF a y ev rec) ->
(forall h y exn,reached main start(Yh(Yaz op))h ->
Yl h=Yl a ->evaluate(Yh(Yaz op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->
YqH a y ev rec) ->
evaluate(Yz,a)=(None,out) ->YlF a out ev rec.
Proof.
intros Kind Site Fetch M Fe Gap Success Failed Call.
set(en:=YaY a(n2w op)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:Y9D op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YaIM op Valid))as Fn.
destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(YyM main start en z op _ _ rv(Y68 op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x & y & val & Visit & Eq & Eval & Fin).
change(YlF a(Yl z)ev rec);rewrite Fin;exact(Success x y val Visit Eq Eval).
- destruct(YyL main start en z op _ _ exn(Y68 op Kind)Fn(proj1 M)Hop Dispatch Run)
as(x & y & Visit & Eq & Eval & Fin).
assert(Bad:YqH a z ev rec)by(change(YqH a(Yl z)ev rec);rewrite Fin;exact(Failed x y exn Visit Eq Eval)).
destruct Bad as(Ez & Cz & Bz & Obs & Len & Pay).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Exec & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(Ynl entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys & Words).
change(YlF a(Yl out)ev rec);rewrite End.
pose proof(proj1(proj2 Fe))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split.
+ intros p Hit;rewrite <- (Obs p Hit);apply Words;split;[|exact(proj2 Hit)].
intros i I;apply YSA;[exact(Y8i ev rec p Gap(proj1 Hit))|lia|cbn[List.In]in I;lia].
+ split.
* refine(Yrs z u ev Len _);apply Words.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
* left;change(YD u ev /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\spendable u ev<=spendable a ev).
unfold YD;rewrite !Keys by(cbn;auto).
exact(conj Ez(conj Cz(N.le_trans _ _ _(Ycmk entry u ev rec err v Mz Fe Gap Ez Cz Bz Arg Exec)Pay))).
Qed.
End QavU.

Module Qa67.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QoW QavU QasW QhR QdA QT Qb8 Qga QaK Qdi Qa1 Qbj Qca Qak Qcc Qgx QbQ Qa5 QQ QbZ QbS Qbp Qab QaH QJ Qac QN QG Qay Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.

Theorem Ydgr {F}(start s t:state 64 F)base credit j pc(b:word 8):
mapped start ->reached QG.entry_call start Ycc s ->
Yal Yap s=true ->evaluate(YU,dec_clock s)=(None,t) ->
YbL start s ->Y7 s ->YBO s base credit ->credit<=30000002 ->
source_work YI YU(dec_clock s)=Some j ->~YbM(dec_clock s)t j ->
eval(dec_clock s)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock s))pc)Yan=Some(ValWord(w2w b)) ->
List.In(w2n b)[240;241;242;244;245;250] ->
(forall en u root stack ev rec tail,
reached QG.entry_call start Yz en ->reached YU(dec_clock s)Yz en ->Yab s ev ->Yl en=Yl s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaK s ev rec tail ->
Yaw s ev rec ->Ydp s ev ->
eval en Yan=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->
forall h y r,reached Yz en(Yh(Yaz(w2n b)))h ->
Yl h=Yl en ->evaluate(Yh(Yaz(w2n b)),h)=(r,y) ->
clock t<=clock y ->
match r with
| Some(panSem.Return _) =>YlF en y ev rec
| Some(Exception tag _) =>tag=strlit "EvmErr" ->YqH en y ev rec
| _ =>True
end) ->YAz t base /\YDJ s t credit.
Proof.
intros M At On Run Bank Arena Meter Limit Work NC Pc Fetch Kind Rule.
refine(YjpK start s t base credit j pc b M At On Run Bank Arena Meter Limit Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Site Buf Frame Time Nest Current Live Len Fe Call.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
specialize(Rule en u root stack ev rec tail Caller Site Buf Frame Time Nest Current Live Len Fe Call).
refine(YbBM(w2n b)Yz en en u ev rec Kind(reached_root _ _)
Fe(path_mapped _ _ _ _ M Caller)Fr Gap _ _ Call).
- intros h y r Reach Eq Eval.
exact(Rule h y _ Reach Eq Eval(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Reach Call Eval))).
- intros h y exn Reach Eq Eval.
exact(Rule h y _ Reach Eq Eval(N.le_trans _ _ _ Time(Ya4 _ _ _ _ _ _ _ _ Reach Call Eval))eq_refl).
Qed.
End Qa67.

Module QcII.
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
Import Qxu QLx QEj Qas QU Qm7 Qga QyH QbZ Qbp.
Import Qi7 Q4u QaAl Qkh Qaa3 QhC QJ3 QbYd Qnl QbrB QajX QY QT Qke Qan Qp7 QZ Qaj Qm4 QaD Qhk QaV Qp1 QdN Qeg QQ QtA Qa6 QbS Qgf Qab Qai QJ QaW Qcn Qaa QN QkW QG QBl Qeu Qae.
Import Qac.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.

Theorem Ykwg input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first cm target aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_selfbalance)h ->
lower<=clock(snd(evaluate(main,sys))) ->Yah bs tx ->
YbT h tx ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
rj_inv h ev rec tail l bs tx msg fence first h ->
Yd0 h ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(YcL bs target \/Yb4 h bs tx msg fence first target) ->
evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yaf r ->lower<=clock t ->
Ydp h ev ->rj_inv h ev rec tail l bs tx msg fence first t /\Yhd h t ev rec.
Proof.
intros D start main Sys AtH Time Order Fields Linked N Lim Ptr Target Live IS Sponge U P TK Run Good Low Al.
pose proof(Yn _ _ _ _ _ _ Sys AtH)as Root.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Live0:YhM h ev rec)by exact(conj(proj1(proj1 Live))Al).
pose proof Run as Run0.
rewrite balance_shape in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ytv,h))as[[o|]mid]eqn:Fee in Run.
{ injection Run as <- <-;split;[apply(YsC h mid h root stack ev rec tail l bs tx msg fence first Ytv 2 _ eq_refl Ms N Live Fee)|apply(YCg Ytv h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee)];destruct o;exact Good || contradiction. }
pose proof(YsC h mid h root stack ev rec tail l bs tx msg fence first Ytv 2 _ eq_refl Ms N Live Fee Logic.I)as Lmid.
pose proof(YCg Ytv h mid ev rec 2 _ selfbalance_fee_checked Ms Fr Gap Live0 Fee Logic.I)as Credit.
pose proof(Yqa Ytv h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first eq_refl Ms Fr IS Fee Logic.I)as ISm.
assert(Mm:=YP _ _ _ _ Fee Ms).
pose proof(proj1(proj1(proj1(proj1 Live))))as Ev.
pose proof(proj1(proj1(proj1(proj1 Lmid))))as Em.
assert(PtrM:Yj mid ev 112=Word cm).
{ unfold Yj;rewrite(Y7h h mid ev None _ Ms Ev);[exact Ptr| |exact Fee].
intros j J Bad;assert(j<=184 /\j<>112)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(TM:Yj mid cm 32=Word target).
{ unfold Yj;rewrite(Y7h h mid ev None _ Ms Ev);[exact Target| |exact Fee].
intros j J Bad;assert(j<=184)by(destruct J as[<-|[<-|[<-|[<-|[]]]]];lia).
apply(f_equal w2n)in Bad;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top;destruct Lim as[Lim|Lim];[|rewrite(Yq ev j)in Bad by(change(dimword 64)with 18446744073709551616;lia);lia].
change(w2n cm+40<=2952790016)in Lim;pose proof(proj1 Fr)as BaseFr;change(2952790016<=w2n ev)in BaseFr;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(q:=DecCall(strlit "a")One(strlit "get_account")[YHw]balance_tail)in *.
assert(At:reached(Yh guestFn_op_selfbalance)h q mid)by(rewrite balance_shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Fee)]).
unfold q in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP(eval mid)[YHw])as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
pose proof(YazK mid ev cm target vs Mm Fr Em PtrM TM Args)as ->.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
assert(Look:lookup_code(panSem.code mid)(strlit "get_account")[ValWord target]=Some(Yh guestFn_get_account,((FEMPTY |+ (strlit "addr",ValWord target)),One)))by(rewrite(proj1 Mm);unfold lookup_code;rewrite Fn;match goal with |-context[bool_decide ?Q]=>assert(B:bool_decide Q=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity).
rewrite Look in Run;destruct(clock mid=?0)eqn:Tick;[injection Run as <- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals(FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)).
assert(Enter:QJ.entry_call mid(strlit "get_account")[YHw](Yh guestFn_get_account)(FEMPTY |+ (strlit "addr",ValWord target))One)by(exists[ValWord target];auto).
assert(GetAt:reached(Yh guestFn_op_selfbalance)h(Yh guestFn_get_account)en)by(eapply reached_child;[exact At|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]).
change(evaluate(Yh guestFn_get_account,set_locals(FEMPTY |+ (strlit "addr",ValWord target))(dec_clock mid)))with(evaluate(Yh guestFn_get_account,en))in Run.
destruct(evaluate(Yh guestFn_get_account,en))as[[res|]z]eqn:Body in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool in Run;[|injection Run as <- <-;contradiction].
pose proof(Yjw mid en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl ISm)as ISe.
pose proof(Yi0 mid en h root stack ev rec tail l bs tx msg fence first N eq_refl Lmid)as Ien.
destruct(YeK en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Ka:Ya en(strlit "addr")target)by(unfold Ya,en;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Ya4 _ _ _ _ _ _ _ _ GetAt Run0 Body)as Tz.
assert(LL:YcZ en bs pl rows n bo arr tx log builder msg fence first ev aa ak).
{ exact(proj2(Yix mid en ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl
(YrN Ytv h mid ev rec 2 None bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Ms Fr
(conj(proj1 IS)Linked)Fee Logic.I))). }
assert(Get:rj_inv h ev rec tail l bs tx msg fence first z /\
forall q,scratchStart<=w2n q ->w2n sp<=w2n q ->memory z q=memory en q).
{ destruct TK as[Sep|TK].
{ assert(Mode:YdQ en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1(proj2 ISe))Lo)|now left]. }
destruct(YfL en bs tx target(proj2(proj2(proj1(proj2 ISe))))Mode)as(Kp & Kb).
split.
- exact(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Root GetAt)U P Body ltac:(lia)N Ien(proj1 LL)Sponge target Kp Kb Ka Spen SpLo SpRec).
- intros addr0 QLo QHi;exact(Y1a input ctxt s0 k en z v addr0 sp lower bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Root GetAt)(proj1 LL)target Kp Ka Spen QHi QLo U P Body ltac:(lia)). }
pose proof(proj2 IS)as Ix0.
assert(Eq:Yl en=Yl mid)by reflexivity.
assert(FieldsE:YbT en tx).
{ apply(Yhg h en tx Fields).
intros spec I;pose proof(YBv spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp & _ & _ & _ & _ & _ & Max & _ & Tf & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max.
unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Ysx Ytv h mid ev rec 2%nat None eq_refl
Ms Fr(proj1(proj1(proj1 Live)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Rec:YeG h en bs tx msg fence first).
{ apply(Yt6 h mid en _ _ _ _ _ Eq).
apply(YaDB Ytv h h mid ev rec 2 None _ _ _ _ _ eq_refl Ms Fr(proj1 IS)Fee Logic.I).
intros owns O;exists owns;auto. }
pose proof(proj2 ISe)as Ix.
pose proof(YQl h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YkJ en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(YaDJ input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys(Yn _ _ _ _ _ _ AtH GetAt)U P Time Sponge Order Ix Ka Kp Kb FieldsE Fr LL Spen ltac:(lia)Body)
as(Iz & LinkedZ & _ & Protected & Pass & Marks & Words).
pose proof(YbMA en z h root stack ev rec tail l bs tx msg fence first sp N Ien Spen SpLo SpRec Protected Pass Words)as Jz.
exact(conj Jz(proj1(Protected sp Spen))). }
destruct Get as(Lz & High).
assert(Z:Yhd h z ev rec).
{ apply(Yph h en z ev rec(Ymo h mid en ev rec eq_refl Credit) (proj1(proj1 Lz))).
intros i I;unfold Yj.
assert(O:w2n(ev+n2w i)%w=w2n ev+i).
{ apply Yq;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
change(dimword 64)with 18446744073709551616;destruct I as[->|[->| ->]];lia. }
apply High;rewrite O;lia. }
lazymatch type of Run with context[evaluate(balance_tail,?st)]=>set(last:=st)in Run end.
destruct(evaluate(balance_tail,last))as[o fin]eqn:Tl in Run;injection Run as <- <-.
split.
{ eapply(Yi0 fin _ h root stack ev rec tail l bs tx msg fence first N);[reflexivity|].
apply(YsC last fin h root stack ev rec tail l bs tx msg fence first balance_tail 3 _ eq_refl
(YP _ _ _ _ Body Mm)N(Yi0 z last h root stack ev rec tail l bs tx msg fence first N eq_refl Lz)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction. }
refine(Ymo h fin _ ev rec eq_refl _).
pose proof(Ymo h z last ev rec eq_refl Z)as Last.
apply(YFp h last fin ev rec Last).
apply(YCg balance_tail last fin ev rec 3 o selfbalance_tail_checked(YP _ _ _ _ Body Mm)Fr Gap(proj1 Last)Tl).
destruct o as[[| | | |val|tag ex|evt]|];exact Good || contradiction.
- injection Run as <- <-;change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
rewrite(proj1 Mm)in Look;exact(Yhw(strlit "get_account")eq_refl _ _ _ _ Look en z ex(proj1 Mm)Body).
Qed.
End QcII.

Module Qa68.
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
Import QuN Qj2 QLx QVS Qa8p Qas QI4 QT Qke QgZ Qjf Qan Qga QaK Qm4 QaV8 Qhk QaV Qsg Qp1 QQ QbZ QbS Qbp Qab Qai QaH QCW QJ QiU Qaa QN QkW QG Qay QgS Que Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.


Import QFj QcII QhC Qnl Qaa3 Qkh Qeu Qa6 QdN Qeg QaE QY Qac.
Theorem Yg3N input ctxt s0 k sys s t lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first cm target aa ak:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->Yah bs tx ->
YbT s tx ->YcZ s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
(YcL bs target \/Yb4 s bs tx msg fence first target) ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
eval s Yan=Some(ValWord(n2w 71)) ->
evaluate(Yz,s)=(None,t) ->lower<=clock t ->Ydp s ev ->
Ydo s t ev rec /\Ydp t ev /\spendable t ev<=spendable s ev.
Proof.
intros D start main M Sys SiteS TimeSys Order Fields Links N Lim Ptr Tgt Key Live IS Sponge U P Fetch Run Low Al.
pose proof(Yn _ _ _ _ _ _ Sys SiteS)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
assert(Fn:FLOOKUP Yi YbkL=Some([],(Yh guestFn_op_selfbalance,One)))by(vm_compute;reflexivity).
pose proof(YTs _ _ s t _ _ _ QaV8.YbnL Fn(reached_root _ _)Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(YaY s(n2w 71))))in *.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Site.
assert(Action:forall z r,evaluate(dispatcher,YaY s(n2w 71))=(r,z) ->Yaf r ->
Ydo s z ev rec /\Yhd s z ev rec).
{ intros z r Step Good.
refine(Yx6(YaY s(n2w 71))z _ _ _
(fun x=>Ydo s x ev rec /\Yhd s x ev rec)r QaV8.YbnL
QaV8.balance_lookup eq_refl Ms _ _ Step Good).
- intros x y Eq(B & C);exact(conj(YqN s x y ev rec Eq B)(Ymo s x y ev rec Eq C)).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya4 _ _ _ _ _ _ _ _ Hit Run Body)).
destruct(Yi0 s h s root stack ev rec tail l bs tx msg fence first N eq_refl Live)as(Xh & Ch & _).
assert(J:rj_inv h ev rec tail l bs tx msg fence first h)by exact(conj Xh(conj Ch(fun _ _=>eq_refl))).
assert(Ix:Yd0 h ev rec bs pl rows n bo arr tx log builder msg fence first)by exact(Yjw s h ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl IS).
assert(K:YcL bs target \/Yb4 h bs tx msg fence first target).
{ destruct Key as[A|A];[now left|right].
refine(YQl s h bs tx msg fence first target _ A).
apply(Yt6 s s h _ _ _ _ _ eq_refl);intros owns H;exists owns;auto. }
assert(F:YbT h tx).
{ apply(Yhg s h tx Fields);intros;reflexivity. }
pose proof(proj2(Yix s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl(conj(proj1 IS)Links)))as L.
destruct(Ykwg input ctxt s0 k sys h y o lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak
D Sys(Yn _ _ _ _ _ _ SiteS Hit)TimeSys Order F L N Lim Ptr Tgt J Ix Sponge U P K Body Flow Time Al)
as((X & _ & Obs) & Meter).
exact(conj(conj(proj1 X)Obs)Meter). }
split;[exact(Y3o s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj1(Action z r E G))Run)|].
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap(fun z r E G=>proj2(Action z r E G))Run)as((_ & L) & B).
exact(conj L B).
Qed.
End Qa68.

Module QcIJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE5 QoW Qqx Qj2 QhR QaHx QFj QpE QdA Qas QY Qke Qgw Qjf Qb8 Qan Qga QaK Qdi Qa1 Qbj Qca Qak Qcc QaE Qm4 Qc6 QbE Qa5 QQ QbZ QaQ QbS Qcy Qbp Qab Qai QaH Qor QJ Qac Qag Qaa QSU QN QG Qay QgS Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.


Import QT QbQ.

Import QqP Qa68 Quy QaSD QhC Qkh Qaa3 Qnl QuH Qpb Qeu.

Section Boundary.
Context(start head:state 64 HostMemory.HostMemory) (cut:N)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.

Definition Ye53(x:state 64 HostMemory.HostMemory):Prop:=
YbT x tx /\
forall ev,YD x ev ->exists cm target,
Yj x ev 112=panSem.Word cm /\Yj x cm 32=panSem.Word target /\
(YcL bs target \/Yb4 x bs tx msg fence first target) /\
(cm=msg \/w2n ev+280<=w2n(cm+n2w 32)%w).

Definition Yd9D:Prop:=
forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
clock y=cut+1 ->YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
Yca9(dec_clock x)y j bs tx ->
(forall pc,eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan<>Some(ValWord(n2w 71))) \/
YbM(dec_clock x)y j ->
YAz y base /\YDJ x y credit.

Theorem Yk5W input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut+1<clock x ->Ye53 x) ->
Yd9D ->Yfwz start head cut bs tx.
Proof.
intros D Equal main M Sys Path TimeSys Sponge U P Le Earlier Targets Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending)as Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & W & Bad)];[apply Other;now right|].
destruct(classical_dec(eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(n2w 71))))as[F71|No].
2:{ apply Other;left;intros p E;rewrite Pc in E;injection E as <-;exact No. }
rewrite Fetch in F71;rename F71 into Code.
pose proof(Ycf head x Prefix)as Loop.
pose proof(Yn _ _ _ _ _ _ Path Loop)as Visit.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(((Full & C) & _) & _ & Joint).
destruct(Targets x Prefix On ltac:(lia))as(Fields & TargetsX).
refine(YaeW start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l & Xs) & _).
destruct(Yi0 x en x root stack ev rec tail l bs tx msg fence first Nest Frame
(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa & Ca & _).
destruct(YoT bs pl rows n bo arr tx log builder msg fence first(dec_clock x)en Frame Joint)
as(Ix & (child & r & aa & ak & Fr & Small & Gap & St & L) & _).
pose proof(proj1(proj1 Xa))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(TargetsX ev(proj1(proj1 Live)))as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Key:YcL bs target \/Yb4 en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(YQl x en bs tx msg fence first target _ A).
apply(Yt6 x x en _ _ _ _ _ Frame);intros owns H;exists owns;auto. }
assert(F:YbT en tx).
{ apply(Yhg x en tx Fields);intros;unfold Yj;now rewrite Mem. }
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Hit.
rewrite Equal in Caller,M,Sys,U,P.
pose proof(Yfb input ctxt s0 k en bs tx D Caller Bs Ts BT ltac:(lia))as Order.
pose proof(eq_trans Fe Code)as Fee.
exact(Yg3N input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak
D M Sys Hit TimeSys Order F L Nest Lim ltac:(unfold Yj;rewrite Mem;exact Ptr)
ltac:(unfold Yj;rewrite Mem;exact Tgt)Key(conj Xa(conj Ca(fun _ _=>eq_refl)))
(conj St Ix)Sponge U P Fee Call ltac:(lia)ltac:(change(Ydp(Yl en)ev);rewrite Frame;exact Aligned)).
Qed.
End Boundary.
End QcIJ.

Module QbG2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE5 QoW Qqx Qj2 QhR QaHx QFj QpE QdA Qas QY Qke Qgw Qjf Qb8 Qan Qga QaK Qdi Qa1 Qbj Qca Qak Qcc QaE Qm4 Qc6 QbE Qa5 QQ QbZ QaQ QbS Qcy Qbp Qab Qai QaH Qor QJ Qac Qag Qaa QSU QN QG Qay QgS Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.


Import QT QbQ.

Import QqP Qa68 Quy QaSD QhC Qkh Qaa3 Qnl QuH Qpb Qeu.

Import QcIJ QiF Qto.
Section Funding.
Context(start head:state 64 HostMemory.HostMemory)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Earlier:=YAb start head bs pl rows n bo arr tx log buf address msg fence first lo.

Definition YaUz(Extra:state 64 HostMemory.HostMemory->Prop)cut:Prop:=
forall z,QbE.driver_prefix head z ->Yal Yap z=true ->cut<clock z ->
Extra z /\Ye53 bs tx msg fence first z /\
YMI start(Yl z)bs pl rows n bo arr tx log builder msg fence first.

Definition YjqG(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->Yq7 head cut ->
YaUz Extra cut /\
(YaUz Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->Yd9D start head prev bs tx) /\
Ybr1 start head cut bs pl rows n bo arr tx log buf address msg fence first lo /\
YbZK bs pl rows n bo arr tx log builder msg fence first head cut).

Theorem YjqH Extra lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YjqG Extra lower ->
YcnL start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros D Equal main M Sys Path TimeSys Sponge U P Steps cut Le Before.
split.
- intro Meter.
assert(Older:Earlier(cut+1)).
{ intros z Pr On High;exact(Before z Pr On ltac:(lia)). }
destruct(Steps(cut+1)ltac:(lia)Older Meter)as(Heads & Next).
split.
+ left;intros x y en u Pr On Run Active Time Site Fetch Call Later.
destruct(YeF x On)as(w & G & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
exact(proj2(proj2(Heads x Pr On ltac:(lia)))).
+ exact(Yk5W start head cut bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower D Equal M Sys Path TimeSys Sponge U P Le Before
(fun z Pr On High=>proj1(proj2(Heads z Pr On High))) (proj1(Next Heads)cut eq_refl Le)).
- intro Meter;destruct(Steps cut Le Before Meter)as(Heads & Next).
exact(proj2(Next Heads)).
Qed.
End Funding.
End QbG2.

Module Qar7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QoW QhR Qga QaE Qap QkV QyU QAB QpG Qia Qgw QY QZ.
Open Scope N_scope.

Import QaE5 QcW.




Theorem Ykbc {F}(s t:state 64 F)base credit ev rec parent prev kind msg:
YBO s base credit ->YD s ev ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Yiq s rec parent prev kind msg ->kind<>n2w 0 ->
YD t parent ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev) ->
YdV s t parent prev ->Yj t parent 32=Yj s parent 32 ->
YAz t base.
Proof.
intros(_ & e & r & A & C & Al & Ch & Kind)E R(Parent & Prev & Tag & _)Nonzero At Rt Keep Same.
unfold YD in A,E;rewrite E in A;injection A as <-;rewrite R in C;injection C as <-.
assert(P0:Yj s rec 0=panSem.Word parent)by(unfold Yj;rewrite(proj1 WORD_ADD_0);exact Parent).
destruct Ch as[|rec ev p v _ _ _ Gap _ P V L Tail].
- rewrite Kind in Tag;injection Tag as Eq;exfalso;apply Nonzero;symmetry;exact Eq.
- rewrite P0 in P;injection P as <-;rewrite Prev in V;injection V as <-.
exists parent,prev;split;[exact At|split;[exact Rt|split]].
+ exact(Yrs s t parent L Same).
+ exact(Yb4F s t base parent prev Gap Tail Kind Keep).
Qed.
End Qar7.

Module Qasi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgw Qia QZ Qcc QaE QbS Qq7 QN QjL Qbh QgS Qjp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.

Import Qar7 QoW QhR QY QcW QzZ.

 
Theorem Ykbt {F}(s t:state 64 F)child top ev rec tail origin stack base n:
nested_frames origin stack((ev,rec)::tail) ->
YaK s child top((ev,rec)::tail) ->YBO s base n ->
YD t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
YdV s t ev rec ->Yj t ev 32=Yj s ev 32 ->
spendable t ev<=spendable s ev+spendable s child ->
YAz t base /\YDJ s t n.
Proof.
intros Nest(Es & Rs & Stack)Meter Et Rt Obs Len Drop.
assert(Links:exists kind msg,Yiq s top ev rec kind msg /\kind<>n2w 0 /\
spill_chain s ev rec((ev,rec)::tail)).
{ inversion Stack;subst.
match goal with H:spill_chain s ?p ?r((ev,rec)::tail) |- _ =>
destruct(QzZ.spill_head s p r _ H)as(rest & E);injection E as A B C;subst
end.
do 2 eexists;split;[eassumption|split;assumption]. }
destruct Links as(kind & msg & Link & Nonzero & Spill).
split;[exact(Ykbc s t base n child top ev rec kind msg Meter Es Rs Link Nonzero Et Rt Obs Len)|].
intros _ _ _ _ _.
destruct(YaJ _ _ _ Nest)as((_ & Gap & _) & _).
assert(High:YUg tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[intros f I;contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _ =>
destruct(YaJ _ _ _ Old)as(G & _);exact(YadK parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(Same:Ygp t tail=Ygp s tail).
{ apply(Y4E s t tail _ High);intros a H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Yo4 s t ev rec _ _ Spill(proj1(Ypi _ _ _ _ _ Nest))Obs)as End.
assert(N:n=Ygp s((child,top)::(ev,rec)::tail)).
{ apply(YJn s);[exact(proj1 Meter)|exists child,top,((child,top)::(ev,rec)::tail);auto 8]. }
assert(P:Yfv t(Ygp t((ev,rec)::tail)))by(exists ev,rec,((ev,rec)::tail);auto 8).
exists(Ygp t((ev,rec)::tail));split;[exact P|].
rewrite N.
change(spendable t ev+1+YgO t ev rec+Ygp t tail<=
spendable s child+1+YgO s child top+(spendable s ev+1+YgO s ev rec+Ygp s tail)).
assert(Bit:YgO t ev rec<=1)by(unfold YgO;destruct(_ && _)%bool;lia).
lia.
Qed.
End Qasi.

Module QarR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgw Qia QZ Qcc QaE QbS Qq7 QN QjL Qbh QgS Qjp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import ListNotations.

Import Qar7 QoW QhR QY QcW QzZ.

Import Qasi Qpa QdA Qap Qae Qb8 QpG Qcf.

Lemma Yerf {F}(start s en t:state 64 F)child top ev rec tail base n:
YbL start s ->YaK s child top((ev,rec)::tail) ->
YBO s base n ->YjD s en ->
YD t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->
YdV en t ev rec ->Yj t ev 32=Yj en ev 32 ->
spendable t ev<=spendable en ev+spendable en child ->
YAz t base /\YDJ s t n.
Proof.
intros(c & r & frames & root & stack & Live & Nest & Ch & _)Current Meter(High & _)Et Rt Watch Len Paid.
pose proof Current as(E & R & Chain).
pose proof(proj1 Live)as(V & C & _);unfold YD in V,E.
rewrite V in E;injection E as <-;rewrite C in R;injection R as <-.
pose proof(Ylb s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
pose proof(proj1(proj1(YaJ _ _ _ Nest)))as Child.
pose proof(proj1 Child)as Start.
inversion Nest;subst.
match goal with Old:nested_frames _ _((ev,rec)::tail) |- _ =>
pose proof Old as Parents end.
destruct(YaJ _ _ _ Parents)as((Parent & Gap & _) & _).
pose proof(proj1 Parent)as Lo;pose proof(proj1(proj2 Parent))as Hi.
change scratchEnd with 2965299200 in Hi.
change(w2n Yy)with scratchStart in High.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Cells:forall p,YG p ->forall i,i<=192 ->Yj en p i=Yj s p i).
{ intros p(A & B & _)i I;change scratchEnd with 2965299200 in B.
unfold Yj;apply High;rewrite Yq by lia;lia. }
assert(Spend:forall p,YG p ->spendable en p=spendable s p).
{ intros p Fp;unfold spendable,Ybh;rewrite(Cells p Fp 64 ltac:(lia)),(Cells p Fp 192 ltac:(lia));reflexivity. }
refine(Ykbt s t _ _ _ _ _ _ _ base n Parents Current Meter Et Rt _ _ _).
- intros a(Obs & Diff);rewrite(Watch a(conj Obs Diff));apply High.
destruct Obs as[(i & I & ->)|Above];[rewrite Yq by lia|];lia.
- rewrite Len;apply Cells;[exact Parent|lia].
- rewrite(Spend ev Parent),(Spend _ Child)in Paid;exact Paid.
Qed.
End QarR.

Module Qb3W.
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

Import Qb9 Qa27 QanK QbM QY Qh8 Qah Qeq QeO QfF Qgw QpG QZ QbF QaE QQ QcO Qcf Qac Qag Qni QmP QN QhH Qav.
Import Qap Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import QabQ Qbh QgS Qbq QHd QcZ QgZ Qaw QU QT.
Lemma YiED {F}(x z:state 64 F)ev rec err rv:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->YD x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Ybd x ->
Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->
spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap Ev Cur(empty & Empty)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Yca _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yj x ev 64)as[reg]eqn:R;destruct(Yj x ev 192)as[spill]eqn:S;destruct(Yj x ev 184)as[spent]eqn:P.
pose proof(YeC x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(YeC x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybh;rewrite R,S.
exact(Ycoq x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P
(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.


Lemma YfA4(s t:S)p r:
mapped s ->Ya0 t p r ->YG p ->w2n r+104<=w2n p ->
evaluate(Ywz,s)=(None,t) ->
Yj t p 32=Yj s p 32 /\spendable t p<=spendable s p.
Proof.
intros Ms(Ev & Cur & (ew & Empty) & _)Fr Gap Run.
destruct(YbI _ _ s t None Run Logic.I)as(vs & b & ls & sh & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ymd,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YahN _ _ Shape)as(err & ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yae true] ->
FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(Ymd,en)(proj1 Ms)_ _ _ Body);
destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YD en p)by(unfold YD;rewrite <-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord r))by(rewrite <-K by(right;now left);exact Cur).
assert(E:Ybd en)by(exists ew;rewrite <-K by(do 2 right;now left);exact Empty).
split.
- destruct(Ynl en u p r err rv[]eq_refl Ms E A C Fr Gap eq_refl Body)as(_ & High).
unfold Yj;apply High;split.
+ intros i I Eq;apply Ydg in Eq;cbn in I;change(dimword 64)with 18446744073709551616 in *;lia.
+ intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_ & Roof & _).
change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(YiED en u p r err rv Ms Fr Gap A C E eq_refl Body).
Qed.

Import QarR Qpa QdA QhR QoW Qcc.

Theorem Yg0S(start s en z t:S)child top p r tail base n bs tx msg fence first:
YbL start s ->YaK s child top((p,r)::tail) ->
YBO s base n ->YjD s en ->
w2n msg+176<=scratchStart ->mapped z ->Yce t ->
(Yl t=Yl z \/exists h u,Yl h=Yl z /\
evaluate(Ywz,h)=(None,u) /\Yl t=Yl u) ->
YHj en z p r bs tx msg fence first ->
Yj z p 32=Yj en p 32 ->spendable z p<=spendable en p+spendable en child ->
YAz t base /\YDJ s t n.
Proof.
intros Bank Current Meter Protection Low M St End Exit Len Paid.
destruct(Ybyv en z t p r bs tx msg fence first Low M St End Exit)as((Live & Obs & _) & _).
pose proof Live as(A & C & _).
assert(Tail:Yj t p 32=Yj z p 32 /\spendable t p<=spendable z p).
{ change(Yj(Yl t)p 32=Yj(Yl z)p 32 /\
spendable(Yl t)p<=spendable(Yl z)p).
destruct End as[Eq|(h & u & H & Run & U)];[rewrite Eq;split;reflexivity|].
destruct St as(v & b & Fr & _ & Gap & V & B & _);unfold YD in V,A.
rewrite A in V;injection V as <-;rewrite C in B;injection B as <-.
assert(Mh:mapped h)by(change(mapped(Yl h));now rewrite H).
assert(L:Ya0 u p r)by(change(Ya0(Yl u)p r);now rewrite <-U).
rewrite U,<-H;exact(YfA4 h u p r Mh L Fr Gap Run). }
exact(Yerf start s en t child top p r tail base n Bank Current Meter Protection A C Obs
(eq_trans(proj1 Tail)Len)(N.le_trans _ _ _(proj2 Tail)Paid)).
Qed.
End Qb3W.

Module Qdxq.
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

Import QoW Qb3W QbaZ Qr2 QhR Qtj Qpa QabQ QTz QdA QY Qh8 Qfq Qcz Qoc Qdi Qa1 Qbj QaD Qa5 QQ QbS QcO QJ Qac QN QgS.
Import QiR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).

Theorem Yh2Y(x y:S)base credit j:
mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
YbL start x ->YbL start y ->YBO x base credit ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
YbM(dec_clock x)y j ->
(forall mid ep en z result child rec p r kind m tail,
reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
reached Ybv mid YfB ep ->Yl en=Yl ep ->
reached YfB ep Qcz.finish_body en ->mapped en ->G en ->YjD x en ->
Yq9 x en child rec p r kind m tail ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
YHj en z p r bs tx msg fence first /\Yj z p 32=Yj en p 32 /\
spendable z p<=spendable en p+spendable en child) ->
YAz y base /\YDJ x y credit.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Next Meter Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid & fin & ep & en & z &
Hit & Eq & Done & Body & Go & Out & Epi & Test & A & Arm & Same & At & Result).
change(Yl mid=Yl x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yl mid));now rewrite Eq).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(Yxi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Y7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge & _) & Prot & _).
pose proof(Yn3 x mid en(Ymc x mid Eq)
(Yn3 mid ep en Prot(Ymc ep en Same)))as Protection.
destruct(YWR start x ep en Bank Test Same Protection)as(child & rec & p & r & kind & m & tail & Parent).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YP _ _ _ _ Epi Mid)).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(St:Yce y).
{ destruct Next as(c & d & rest & rt & st & V & Nest & _).
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
exists c,d;exact(conj Fr(conj(Ycz y c d V)(conj Gap(proj1 V)))). }
assert(End:Yl y=Yl fin)by(rewrite Out;reflexivity).
destruct Result as[(rv & Call & Back)|(exn & Call & h & u & H & Catch & U)].
- destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_introl(ex_intro _ rv eq_refl)))as(Exit & Len & Pay).
exact(Yg0S start x en z y child rec p r tail base credit bs tx msg fence first Bank(proj1 Parent)
Meter Protection Small(YP _ _ _ _ Call Me)St(or_introl(eq_trans End Back))Exit Len Pay).
- destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call
(or_intror(ex_intro _ exn eq_refl)))as(Exit & Len & Pay).
refine(Yg0S start x en z y child rec p r tail base credit bs tx msg fence first Bank(proj1 Parent)
Meter Protection Small(YP _ _ _ _ Call Me)St _ Exit Len Pay).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qdxq.

Module Qbdz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE5 QoW Qqx Qj2 QhR QaHx QFj QpE QdA Qas QY Qke Qgw Qjf Qb8 Qan Qga QaK Qdi Qa1 Qbj Qca Qak Qcc QaE Qm4 Qc6 QbE Qa5 QQ QbZ QaQ QbS Qcy Qbp Qab Qai QaH Qor QJ Qac Qag Qaa QSU QN QG Qay QgS Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.


Import QbQ.
Import QaH3 Qel QZ Qia QpG Qp2 Qap.
Lemma Ye9K {F}(start s t:state 64 F)base credit j pc(b:word 8):
mapped start ->reached QG.entry_call start Ycc s ->
Yal Yap s=true ->evaluate(YU,dec_clock s)=(None,t) ->
YbL start s ->Y7 s ->YBO s base credit ->credit<=30000002 ->
source_work YI YU(dec_clock s)=Some j ->~YbM(dec_clock s)t j ->
eval(dec_clock s)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock s))pc)Yan=Some(ValWord(w2w b)) ->
(forall en u root stack ev rec tail,
reached QG.entry_call start Yz en ->reached YU(dec_clock s)Yz en ->Yab s ev ->Yl en=Yl s ->
clock t<=clock u ->nested_frames root stack((ev,rec)::tail) ->YaK s ev rec tail ->
Yaw s ev rec ->Ydp s ev ->
eval en Yan=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->
en=Ybj(Ya2(dec_clock s))pc ->
(YD u ev /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec) /\
spendable u ev<=spendable en ev) /\
(forall watch,YJz ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->
Yen ev rec watch ->memory u watch=memory en watch)) ->YAz t base /\YDJ s t credit.
Proof.
intros M At On Run(ev & rec & tail & root & stack & Live & Nest & Spill & _ & _ & Buf & _)Arena Meter Limit Work NC Pc Fetch Rule.
destruct(YeF s On)as(w & G & Pos & Tick).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Iter:reached QG.entry_call start YU(dec_clock s)).
{ exact(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G Pos Tick)). }
pose proof(YlC _ start(dec_clock s)t j pc(proj1 Ms)Iter Run Work NC Pc)as Caller.
destruct(Ynt(dec_clock s)t j(proj1 Ms)Run Work)as[Clean|(p & u & byte & j' & P0 & B0 & Call & W' & End & Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as <-.
destruct(YaJ _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 Live)as(E & R & _).
assert(Aligned:Ydp s ev).
{ destruct Meter as(_ & e & r & A & _ & L & _);unfold YD in E,A;rewrite E in A;injection A as <-;exact L. }
set(en:=Ybj(Ya2(dec_clock s))pc)in *.
pose proof(YlC _ _(dec_clock s)t j pc(proj1 Ms)(reached_root _ _)Run Work NC Pc)as LocalSite.
pose proof(Ya4 _ _ _ _ _ _ _ _ LocalSite Run Call)as Time.
destruct(Rule en u root stack ev rec tail Caller LocalSite Buf eq_refl Time Nest(conj E(conj R Spill))Live Aligned Fetch Call eq_refl)as((Eu & Ru & Pay) & Watch).
assert(Et:YD t ev)by(unfold YD;now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Rt:FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec))
by(now rewrite(f_equal(@globals 64 _)End:globals t=globals u)).
assert(Low:scratchStart<=w2n rec).
{ destruct(proj2(proj2 Live))as(e & r & V & K & _ & Low & _).
rewrite R in K;injection K as <-;exact Low. }
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Obs:YdV s t ev rec).
{ intros a(A & D);rewrite(f_equal(@memory 64 _)End:memory t=memory u).
assert(Band:w2n rec<=w2n a /\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct A as[(i & I & ->)|Hi];[rewrite Yq by lia|];lia. }
apply Watch;[|lia|lia|split;[|exact D]];intros i I Eq;subst a;cbn[List.In]in I;
rewrite Yq in Band by lia;lia. }
split.
- refine(Ya0w s t base credit ev rec Meter E R Gap Obs Et Rt _).
right;apply(Yrs s t ev Aligned);rewrite(f_equal(@memory 64 _)End:memory t=memory u).
assert(O:w2n(ev+n2w 32)%w=w2n ev+32)by(apply Yq;lia).
apply Watch;[|lia|lia|split;[|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]];
intros i I Eq;apply(f_equal w2n)in Eq;cbn[List.In]in I;rewrite !Yq in Eq by lia;lia.
- intros _ _ _ _ _.
destruct(YHh(dec_clock s)t j Run Work)as[Done|Ready];[contradiction|].
refine(YbuW s t ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)_(proj1 Meter)).
change(spendable(Yl t)ev<=spendable s ev);rewrite End;exact Pay.
Qed.
End Qbdz.

Module QbdA.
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
Import QTS QaGY QCE QT QU Qp7 QaK Qap QaD QaV QQ Qbp QaH Qcf QJ Qac Qag QiU QN QEZ Qay.
Import Qar.
Import QeO Qel QhE QhH.
Import QaE QY QHd Qbq Qbh QgS QcZ Qaw QgZ.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Lemma sstore_route:exists n,YfR(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YiEE {F}(x z:state 64 F)ev rec err rv:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Ya0 x ev rec ->
Ya x(strlit "err")err ->evaluate(Yh guestFn_frame_exception,x)=(Some(panSem.Return rv),z) ->
spendable z ev<=spendable x ev.
Proof.
intros M Fr Gap(Ev & Cur & (empty & Empty) & _)Arg Body.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs x(ev+n2w i)%w).
{ intros i In;apply(Yca _ _ _ M Fr);destruct In as[<-|[<-|[<-|[]]]];vm_compute;congruence. }
destruct(Yj x ev 64)as[reg]eqn:R;destruct(Yj x ev 192)as[spill]eqn:S;destruct(Yj x ev 184)as[spent]eqn:P.
pose proof(YeC x ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(YeC x ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(w2n ev+280<=18446744073709551616);lia).
unfold spendable,Ybh;rewrite R,S.
exact(Ycoq x z ev rec empty err reg spill spent rv(proj1 M)Ev Cur Empty Gap Room Arg Left Debt P
(Dom 64 ltac:(cbn;auto))(Dom 184 ltac:(cbn;auto))Body).
Qed.

Lemma Ye9J {F} main(start a out:state 64 F)ev rec:
reached main start Yz a ->
eval a Yan=Some(ValWord(n2w 85)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->
(forall h y r,reached main start(Yh guestFn_op_sstore)h ->
Yl h=Yl a ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yaf r ->
Ya0 y ev rec /\spendable y ev<=spendable h ev) ->
evaluate(Yz,a)=(None,out) ->
YD out ev /\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec) /\
spendable out ev<=spendable a ev.
Proof.
intros Site Fetch M Fe Gap Body Call.
set(en_d:=YaY a(n2w 85)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yl y=Yl x ->
Ya0 x ev rec /\spendable x ev<=spendable a ev ->
Ya0 y ev rec /\spendable y ev<=spendable a ev).
{ intros x y SF(St & Mem);split;[exact(YhF x y ev rec(f_equal(@Yx _)SF)St)|].
unfold spendable,Ybh,Yj;now rewrite(f_equal(@memory 64 _)SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yaf r ->
Ya0 z ev rec /\spendable z ev<=spendable a ev).
2:{ destruct(YaQ YI Yz a)as(k & W).
destruct(YgY a out _ k(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & h0 & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as((V & R & _) & B);exact(conj V(conj R B)).
- destruct(Transfer z _ Run eq_refl)as(Stack & Az).
pose proof(YP _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught out exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Act & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Stack as(Ev & Cur & Empty & _).
destruct(Ynl entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)
Mz Empty Ev Cur Fe Gap Arg Act)as(Keys & _).
split;[unfold YD;rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Ev|].
split;[rewrite(f_equal(@globals 64 _)End:globals out=globals u),Keys by(cbn;auto);exact Cur|].
change(spendable(Yl out)ev<=spendable a ev);rewrite End.
exact(N.le_trans _ _ _(YiEE entry u ev rec err v Mz Fe Gap Stack Arg Act)Az). }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
apply(Pcl y z Fin);change(Ya0 y ev rec /\spendable y ev<=spendable(Yl en_d)ev);rewrite <-Eq;exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
apply(Pcl y z Fin);change(Ya0 y ev rec /\spendable y ev<=spendable(Yl en_d)ev);rewrite <-Eq;exact(Body h y _ Visit Eq Eval eq_refl).
Qed.
End QbdA.

Module Qa69.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QPb QT Qa2 Qy3 Qap QbV Qij QaV QTs QQ QgR Q3J QJ QN QBl.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Import QaPe QaH3 QLx QEj QU Qbh QZ Qga Q1C QGL QbRC QgS QY QaE QbD Qagd Qd7 QeV Qp1 QbZ QEi Qag Qac Qbv.
Import SourceSemantics.
Import list.

Lemma YiBT {F}(s:state 64 F)f xs p ls rt:
code s=Yi ->(f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas") ->
QJ.entry_call s f xs p ls rt ->
exists amount,Ya(set_locals ls(dec_clock s))(strlit "amount")amount.
Proof.
intros C Names(vs & Args & L & Tick).
assert(Fn:exists b,FLOOKUP Yi f=Some([(strlit "amount",One)],(b,One))).
{ destruct Names as[->| ->];[exists(Yh guestFn_credit_state_gas_refund)|exists(Yh guestFn_charge_state_gas)];vm_compute;reflexivity. }
destruct Fn as[b Fn];unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:K in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in K as(_ & K);apply bool_decide_spec in K.
inversion K;subst;match goal with H:list.LIST_REL _[]_ |- _=>inversion H;subst end.
match goal with H: _=shape_of ?arg |- _=>destruct(Ye4 arg(eq_sym H))as[w ->];exists w;reflexivity end.
Qed.

Lemma YcbG {F}(x z:state 64 F)ev f args p ls rt r:
mapped x ->YG ev ->YD x ev ->
(f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas") ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Ev Kind En Run Flow.
pose proof(proj1 M)as C.
destruct(YiBT x f args p ls rt C Kind En)as(w & A).
set(en:=set_locals ls(dec_clock x))in *.
destruct(Yj en ev 64)as[reg]eqn:R;destruct(Yj en ev 72)as[bank]eqn:B;destruct(Yj en ev 192)as[spill]eqn:S.
pose proof(YcQ1 en ev M Fr)as Dom.
destruct Kind as[->| ->].
+ assert(Q:Yeu(strlit "credit_state_gas_refund")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Q En Run Flow)as(v & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YamB)as ->.
exact(YgQb en z ev reg bank spill w v C Ev A Dom(conj R(conj B S))Run).
+ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En QTs.charge_lookup)as ->.
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
* exact(YdUn en z ev reg bank spill w ret C Ev A Dom(conj R(conj B S))Run).
* change(tag=strlit "EvmErr")in Flow;subst tag.
pose proof(YdaD en z _ C Run)as Eq.
unfold spendable,Ybh,Yj;rewrite(f_equal fst Eq:memory z=memory en);reflexivity.
Qed.

Import Qcf QaHY Qab Qao Qaa Qa3.
Lemma YdYB {F}(x z:state 64 F)ev rec site f args p ls rt r:
mapped x ->YG ev ->Ya0 x ev rec ->
Ydv(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true ->
YJ site f args ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Stack Name Here En Run Flow.
assert(Cases:(Yyp f=true \/f=strlit "charge_gas") \/
(f=strlit "credit_state_gas_refund" \/f=strlit "charge_state_gas")).
{ apply Ymf in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]];[left;left|left;right|left;left|right;left|right;right];reflexivity. }
destruct Cases as[[T| ->]|T].
- pose proof(proj2(YbKw site x ev rec(spendable x ev)M Fr site f args T Here
x p ls rt r z(reached_root _ _) (conj Stack eq_refl)En Run Flow))as Eq;now rewrite Eq.
- exact(Ydmt x z ev args p ls rt r M Fr(proj1 Stack)En Run Flow).
- exact(YcbG x z ev f args p ls rt r M Fr(proj1 Stack)T En Run Flow).
Qed.
End Qa69.

Module QbeL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.

Import Qbe QaYP QaFS QbS5 QaH3 Qcag Qiw QT Qap QaF QbV QaV Qbr Qqw QQ QbZ Qab Qd7 Qcf Qao QJ Qac Qag Qis QN Qa3.
Import QaPe QcG4 QNg.
Import QZ Qa69 QaHY Qbh QgS QY.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).

Lemma Ydan {F}(h x z:state 64 F)ev q r watch:
code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YG ev ->
YRd q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaU r ->watch<>(ev+n2w 96)%w ->memory z watch=memory x watch.
Proof.
intros C Ev(Lo & Hi & _)Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylk(fun _=>false)q=true).
{ destruct q;cbn[Ysa]in Check;try discriminate Check;
cbn[Qag.Ylk Qac.Ylk];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf6 _ NoCalls q Read x z r(YcV _ _ _ _ C At)Run)as Eq.
unfold spendable,Ybh,Yj;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with YuS _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run))).
destruct In as[<-|[]];exact Away.
Qed.

Theorem YlhY {F}(h t:state 64 F)ev rec r lower sp:
Yll sp(globals h) ->
mapped h ->YG ev ->
(forall watch,scratchStart<=w2n watch ->w2n ev<=w2n watch ->forall site f args x body ls rt v z,List.In f YTW ->
lreach opcode h site x ->YJ site f args ->Ya0 x ev rec ->Yll sp(globals x) ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya0 z ev rec /\memory z watch=memory x watch) ->
Ya0 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Ya0 t ev rec /\spendable t ev<=spendable h ev.
Proof.
intros Ptr M Fr Write Init Run Good Time.
set(P:=fun x:state 64 F=>Yll sp(globals x) /\Ya0 x ev rec /\spendable x ev<=spendable h ev).
enough(P t)by exact(proj2 H).
refine(YEG opcode h P YRd Yaet M _ _ _ YbQC r t(conj Ptr(conj Init(N.le_refl _)))Run _).
- intros x y Mx Eq D B(Sx & St & Old);split;[rewrite(f_equal snd Eq:globals y=globals x);exact Sx|split];[exact(YhF x y ev rec Eq St)|unfold spendable,Ybh,Yj;now rewrite(f_equal fst Eq:memory y=memory x)].
- intros q Check x o z L(Sx & Px & Old)Body Flow.
split;[rewrite(proj1(Ycbw h x z ev q o(proj1 M)(proj1 Px)Fr Check L Body Flow));exact Sx|].
split;[exact(YdYC h x z ev rec q o(proj1 M)(proj1 Px)Fr Check L Body Flow Px)|].
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj x ev i).
{ intros i I;apply(Ydan h x z ev q o _(proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !Yq in E by lia;lia. }
rewrite(YLH x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old.
- intros site f args Check Here x body ls rt o z L(Sx & Px & Old)En Body Flow.
unfold P.
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold Yaet in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(YbP 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[rewrite(f_equal snd Eq:globals z=globals x);exact Sx|].
split;[exact(YhF x z ev rec Eq Px)|unfold spendable,Ybh,Yj;now rewrite(f_equal fst Eq:memory z=memory x)].
+ split;[rewrite(proj1(Y6K x z ev f args body ls rt o Mx Fr(proj1 Px)Gas En Body Flow));exact Sx|].
split;[|exact(N.le_trans _ _ _(YdYB x z ev rec site f args body ls rt o Mx Fr Px Gas Here En Body Flow)Old)].
exact(Ydam x z ev rec f args body ls rt o Mx Fr Px Gas En Body Flow).
+ apply Ymf in W.
pose proof((proj1(List.forallb_forall _ _))YbQD f W)as Quiet.
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[exact(YfkB x z sp f args body ls rt v Mx W Sx En Body)|].
assert(Keep:forall i,i=64 \/i=192 ->Ya0 z ev rec /\Yj z ev i=Yj x ev i).
{ intros i I;destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
assert(Off:w2n(ev+n2w i)%w=w2n ev+i)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
exact(Write(ev+n2w i)%w ltac:(lia)ltac:(lia)site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)). }
destruct(Keep 64 ltac:(auto))as(Stack & Reg);split;[exact Stack|].
rewrite(YLH x z ev Reg(proj2(Keep 192 ltac:(auto))));exact Old.
- destruct r;exact Good || contradiction.
Qed.
End QbeL.

Module Qc10.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbS5 QaH3 QaKG QbeL Qbh QgS Qaqw QY QT Qt5 QZ Qap Qij QaV QQ Qbc Qcf Qao QJ QN Qa3 Qaz Qby.
Import QNg.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).


Theorem Yg9y {F}(h t:state 64 F)ev rec r lower kb bs sp:
Yll sp(globals h) ->
mapped h ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->
w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart ->
(forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) ->
(forall watch,scratchStart<=w2n watch ->w2n ev<=w2n watch ->forall site f args x body ls rt v z,List.In f Yah2 ->
lreach opcode h site x ->YJ site f args ->Ya0 x ev rec ->Yll sp(globals x) ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya0 z ev rec /\memory z watch=memory x watch) ->
Ya0 h ev rec ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Ya0 t ev rec /\spendable t ev<=spendable h ev.
Proof.
intros Ptr M Fr Key Fit Room Sk Write Init Run Good Time.
refine(YlhY h t ev rec r lower sp Ptr M Fr _ Init Run Good Time).
intros watch High Level site f args x body ls rt v z W L Here Px Sx En Body Bound.
assert(NoWrap:w2n(YE bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x /\ (YdA x z(w2n kb)32 \/YdA x z(w2n(YE bs))52) \/ Ya0 z ev rec /\memory z watch=memory x watch).
{ destruct W as[<-|[<-|I]].
- destruct(Ywn guestFn_op_sstore h x z site args body ls rt _ kb
(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G & Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(YcV _ _ _ _(proj1 M)L)as C.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
destruct(YKH(set_locals ls(dec_clock x))z v(YE bs)C(Sk site x L)NoWrap Body)as(G & _ & _ & _ & Frame & _).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write watch High Level site f args x body ls rt v z I L Here Px Sx En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
split.
2:{ destruct Effect as[KB|SK];[apply KB|apply SK];right;lia. }
refine(Ybzm x z ev rec G _ Px);intros j J.
destruct Fr as(Lo & Hi & _);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply Yq;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold Yj;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End Qc10.

Module Qdxr.
Import QaQ5 Qlj.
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
Import list.
Import Qbid Qamw QJf QjB QGw QaLP QcaN QhC QcaO QbDi Qh0 QbGI Qan5 QEj QaAn QvN QaSB Qtj Q84 QbzJ QaW1 Qbgn QbeH Qb9 Qpa Q8L Qatz QaBW QaH3 QaGe QaBG QaYO QaRR QbTb QCE Q8u QaWS QaGd QaDt QbeA QahW Qa4i Quw QaQ8 QaC7 Qiw Qas QY QT Qah QzQ QU Qbd QR6 Qel Qdl FirstDirectRows QQH Qt5 QaDp QaBA Qan Qp7 QaK Qap QaE QuH Qij QaD QacC QsK QdN QQ Qa6 Qab Qai Qcf Qaf Qc1 Qao QJ QaW Qcn QeR Qac Qag QNg Qaa Q6C QN Qa3 QG Qaz Qby QDy QdZ Qav Qaeo Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QaE QbdA Qc10 QgS QbTh.

Theorem YieU input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YfO s tx ->YbS s bs tx ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
YqB ev cm kb ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
Yb4 s bs tx msg fence first target ->Yba start ws ->w2n pl+64<=w2n ws ->Yb7 s ws bs ->YjX pl bs msg cache ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
YD t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(Ye9J main sys s t ev rec Path Fetch Ms Fr Gap _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:Ybq h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(YjS input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yb2 s h bs tx msg fence first target(Ya1 s h bs tx msg fence first Eq)Position)as Created.
destruct(proj2(YkJ h bs tx msg fence first target Created(YdD s h bs tx Eq Reads)))
as(hq & item & Pq & Sq & Rq & Wq & Q).
assert(BlockKey:Ygi h bs target)by(exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q)))))).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)
by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
refine(Yg9y h y ev rec r lower kb bs sp Sp Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros watch High Level;assert(BelowSp:w2n sp<=w2n watch)by lia.
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YaQL h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(Ya0p x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YalL(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yac _ _ _ _ At))Order Call watch High).
- destruct(YasT h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(YTV h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 Mh)At)T Here En)as(-> & Addr).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(YdPE input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Fr(YpM x c ev rec eq_refl Px)
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(Yci h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(Yhx x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+ exact(YdPF input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Sx High BelowSp
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(Yci h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(Yhx x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
-
assert(Ix:YbS x bs tx).
{ destruct(YLI h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YaiO h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Yof u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Ch Gh Rh(YdD s h bs tx Eq Reads)Visit Called)as(_ & _ & Iu).
apply(YdD end0 x bs tx Close).
exact(proj2(YakU input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target Yof read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(Ydpe input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(YnS s h ws bs Eq Placed)
Loc Created Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(Ya3m input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep
Created PW(YnS s h ws bs Eq Placed)Loc(proj2(Ygl s h tx msg Eq)Marks)Gh Rh
(YdD s h bs tx Eq Reads)Eval End At Here)as((Gx & Rx & Ix & _) & Pre).
destruct(YTt h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yci h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcK x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
pose proof(Yb2 h c bs tx msg fence first target
(YeA h x c bs tx msg fence first(Pre(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx))
(Ya1 x c bs tx msg fence first eq_refl))Created)as Kc.
exact(Ydpl input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v ev rec sp watch
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YCn c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Kc(YdD x c bs tx eq_refl Ix)Addr KeyArg Call Bound
(YaLf x args ls rt(YcV _ _ _ _(proj1 Mh)At)En)Fr(YpM x c ev rec eq_refl Px)Sx BelowSp High).
Qed.
End Qdxr.

Module Qdxs.
Import QaQ5 Qlj.
Import Qcs Qdj.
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
Import QTS Qbid QJf QjB QGw Qh0 QctE Qan5 QciJ QEj QaAn QvN QaSB Qcal Qtj Qpa Qcam QbOK Q8L Qatz QaBW QaH3 QaGe Qa4k QaBG QaOG QaYO QaRR QbTb Qcan QCE Q8u QaDt Quw QaC7 Qiw Qas QY QT Qah QU QR6 QeO Qel FirstDirectRows QQH Qt5 QaDp QaBA Qan Qp7 QaK Qap QaE QuH Qij QaD QacC QaV QdN QQ Qbp Qsk Qn5 Q0P Qab Qai QaH Qcf Qaf Qc1 QJ QaW Qcn QeR Qac Qag QiU Qaa Q6C QN QEZ Qa3 QG Qay Qaz Qby QhH QdZ Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaE QbdA Qc10 QgS QbGI.

Theorem YjwJ input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->w2n kb+128<=w2n pl ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YfO s tx ->YbS s bs tx ->
YG ev ->w2n rec+104<=w2n ev ->YhM s ev rec ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
YqB ev cm kb ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
(w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target /\w2n target+20<=dimword 64)) ->Yba start ws ->w2n pl+64<=w2n ws ->Yb7 s ws bs ->YjX pl bs msg cache ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
Ybs s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->
eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
YD t ev /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
spendable t ev<=spendable s ev.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp & _ & _ & _ & Hp & _ & Top & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yfb input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YF9 input ctxt s0 k sys D Sys)as(bs0 & Bs0 & All).
destruct(All _ _ Path)as(Bs' & _);rewrite Bs in Bs';injection Bs' as <-.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YEk;constructor]. }
destruct(YFL start sys Qc1.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)
as(kb0 & Low & _ & Init & Ksys & _).
destruct evm_startup_checks as(_ & _ & Stable & _).
destruct fresh_checks as(_ & _ & Keep).
assert(Key:FLOOKUP(globals s)Yd2=Some(ValWord kb0)).
{ rewrite(proj2(Yam _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as <-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(Ye9J main sys s t ev rec Path Fetch Ms Fr Gap _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Yoe s h bs pl rows n bo arr tx log builder msg fence first ev a b Data
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YvK s h ev rec Data Live)as Stack.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:Ybq h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(YjS input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(YcK s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcD s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yd2=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite <-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(ArgsKeys:forall x,Yl x=Yl s ->Ybq h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->
YbS x bs tx ->account_key_phase true x tx target /\YeJ x bs target).
{ intros x Ex Gx Ix;destruct Position as[Early|Hi].
- exact(YaCh x bs pl rows n bo arr tx log builder msg fence first target
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx)
(proj2(proj1(proj2 Gx)))Ix Early).
- split;left;[exact(conj(proj1 Ix)Hi)|exact(conj(proj2 Ix)Hi)]. }
pose proof(proj2(ArgsKeys h Eq Gh(YdD s h bs tx Eq Reads)))as BlockKey.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)
by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base & cap & sp & _ & _ & Sp & LeSp & _).
refine(Yg9y h y ev rec r lower kb bs sp Sp Mh Fr Kh Fit RoomSk
(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros watch High Level;assert(BelowSp:w2n sp<=w2n watch)by lia.
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YabD h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)
as(_ & _ & c & d & Tables).
split;[exact(Ya0p x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v
(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv5)as ->.
destruct Tables as(Rx & _ & Links).
pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YalL(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yac _ _ _ _ At))Order Call watch High).
- destruct(Yalu h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl
(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_ & Gx & _ & Cx & Keys & Shape).
subst site.
pose proof(YTV h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YKU x target args p ls rt(YcV _ _ _ _(proj1 Mh)At)T Here En)as(-> & Addr).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.

set(c:=set_locals ls(dec_clock x))in *.
split.
+ exact(Yb48 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Fr(YpM x c ev rec eq_refl Px)
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(Yci h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhW x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+ exact(YcZ9 input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)
Sx High BelowSp
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c
(Yci h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhW x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
-
assert(Ix:YbS x bs tx).
{ destruct(YLI h x site args At Here)as(_ & u & op & ol & ort & value & end0 & Visit & Called & Enter & Read & Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YaiO h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Yof u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Ch Gh Rh(YdD s h bs tx Eq Reads)Visit Called)as(_ & _ & Iu).
apply(YdD end0 x bs tx Close).
exact(proj2(Ybub input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target Yof read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YzO pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YdEO input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(YnS s h ws bs Eq Placed)
Loc Position Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(YcCa input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready
(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep
Position PW(YnS s h ws bs Eq Placed)Loc(proj2(Ygl s h tx msg Eq)Marks)Gh Rh
(YdD s h bs tx Eq Reads)Eval End At Here)as(Gx & Rx & Ix & _).
destruct(YTt h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)
as(-> & Addr & KeyArg).
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(Yci h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcK x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
assert(Pair:account_key_phase true c tx target /\YeJ c bs target).
{ pose proof(YdD x c bs tx eq_refl Ix)as Ic.
destruct Position as[Early|Hi].
- exact(YaCh c bs pl rows n bo arr tx log builder msg fence first target
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c Gc)
(proj2(proj1(proj2 Gc)))Ic Early).
- split;left;[exact(conj(proj1 Ic)Hi)|exact(conj(proj2 Ic)Hi)]. }
destruct Pair as(Phase & Block).
destruct(Ydao input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YCn c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Phase Block Addr KeyArg Call Bound)
as(mid & lastWrite & WidthQuery & KeepQuery & KeepWord & Mm & Gm & Rm & Target & KeyM & Outer & Tail & Exit).
destruct(YahU h mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v
Mm Gm Rm Before After Target KeyM Outer Tail)
as(en & fin & hp0 & outer & registry & count & WidthLookup & Frame & Me & Ge & Re & A & K & T & Selected & Update & Finish).
destruct(YcAU en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After
ltac:(destruct Position;[left;lia|now right])A K T
(WidthLookup(WidthQuery(YaLf x args ls rt(YcV _ _ _ _(proj1 Mh)At)En)))Fr
(YpM mid en ev rec Frame(KeepQuery ev rec Fr(YpM x c ev rec eq_refl Px)))Update)as(St & Words).
split;[exact(YpM fin z ev rec(eq_trans Exit Finish)St)|].
rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin), (Words watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High).
Qed.
End Qdxs.

Module Qc11.
Import Qlj.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE5 QoW Qqx Qj2 QhR QaHx QFj QpE QdA Qas QY Qke Qgw Qjf Qb8 Qan Qga QaK Qdi Qa1 Qbj Qca Qak Qcc QaE Qm4 Qc6 QbE Qa5 QQ QbZ QaQ QbS Qcy Qbp Qab Qai QaH Qor QJ Qac Qag Qaa QSU QN QG Qay QgS Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.


Import QT QbQ.

Import QqP Qa68 Quy QaSD QhC Qkh Qaa3 Qnl QuH Qpb Qeu.

Import QcIJ Qbdz Qvg Q8y Qtj Qpa Quw QGw Qan5 Qdxr QbTh Qdxs QbGI QaH3 Qel QR6 QZ Qap QEj QdZ Qaz QaD QdN QeR Qau.
Section Boundary.
Context(start head:state 64 HostMemory.HostMemory) (cut:N)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.


Definition Yhdn(x:state 64 HostMemory.HostMemory):Prop:=
YfO x tx /\
(exists cell dir floor packet stop,
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
w2n log<=floor) /\
exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)Yd2=Some(ValWord kb) /\
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb.

Definition Yd9H:Prop:=
forall x y,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
clock y=cut+1 ->YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
forall j,source_work YI YU(dec_clock x)=Some j ->
Yca9(dec_clock x)y j bs tx ->
(forall pc,eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan<>Some(ValWord(n2w 71))) \/
YbM(dec_clock x)y j ->
( (forall pc,eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan<>Some(ValWord(n2w 85))) \/
YbM(dec_clock x)y j) ->
YAz y base /\YDJ x y credit.

Theorem Ylou input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n pl ->
Ya9 start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first lo(cut+1) ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut+1<clock x ->Ye53 bs tx msg fence first x /\Yhdn x) ->
Yd9H ->Yd9D start head cut bs tx.
Proof.
intros D Equal main M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Le Earlier Targets Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf.
pose proof(Steps x y Prefix On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf)as Other.
destruct Pending as[Done|(NC & pc & b & Pc & Fetch & NE & NS & W & Bad)];[apply Other;now right|].
destruct(classical_dec(eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(n2w 85))))as[F85|No].
2:{ apply Other;left;intros p E;rewrite Pc in E;injection E as <-;exact No. }
rewrite Fetch in F85;rename F85 into Code.
pose proof(Ycf head x Prefix)as Loop.
pose proof(Yn _ _ _ _ _ _ Path Loop)as Visit.
pose proof(Yn _ _ _ _ _ _ Sys Visit)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
destruct(Earlier x Prefix On ltac:(lia))as(_ & _ & Joint).
destruct(Targets x Prefix On ltac:(lia))as((_ & TargetsX) & Marks & (cell & dir & floor & packet & stop & Gx & Low) & kb & Kpl & KeyX & Layout).
refine(Ye9K start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call _.
destruct(YoT bs pl rows n bo arr tx log builder msg fence first(dec_clock x)en Frame Joint)
as(Ix & (child & r & aa & ak & Fr & Small & Gap & St & L) & _).
pose proof(proj1 Live)as(E & R & _).
unfold YD in E.
pose proof St as(E' & R' & _).
rewrite <-(f_equal(@globals 64 _)Frame:globals en=globals x)in E,R;unfold YD in E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
destruct(TargetsX ev(proj1(proj1 Live)))as(cm & target & Ptr & Tgt & TK & Place).
assert(Safe:YqB ev cm kb).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo;change(w2n hp<=scratchStart)in Hi.
destruct Place as[->|High];unfold YqB;[rewrite Yq by(pose proof(w2n_lt hp);lia)|];lia. }
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Key:YcL bs target \/Yb4 en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(YQl x en bs tx msg fence first target _ A).
apply(Yt6 x x en _ _ _ _ _ Frame);intros owns H;exists owns;auto. }
pose proof(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Hit.
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Frame Gx)as Ge.
pose proof(proj2(Ygl x en tx msg Frame)Marks)as Me.
pose proof(proj2(proj2(proj1 Ix)))as Reads.
pose proof(YiR start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Frame Layout)
as(ws & cache & items & Work0 & PW & Placed & Location & Init & Sep & Rows).
assert(Align:YhM en ev rec).
{ change(YhM(Yl en)ev rec);rewrite Frame;exact(conj Live Aligned). }
rewrite <-(f_equal(@globals 64 _)Frame:globals en=globals x)in KeyX.
unfold Yj in Ptr,Tgt;rewrite <-Mem in Ptr,Tgt.
pose proof(Qau.Yad guestAst _ s0 D)as Base.
pose proof(eq_trans Fe Code)as Fee.
rewrite Equal in M,Sys,U,P,Nib,Work0.
pose proof(YjS input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct Key as[Position|Position];split.
- exact(YjwJ input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache D M Base Sys Hit TimeSys U P Sponge Nib OriginHead Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call).
- intros watch High Top0 Level Hand;exact(proj2(Ybuc input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache watch D M Base Sys Hit TimeSys U P Sponge Nib OriginHead Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call High Top0 Level Hand)).
- exact(YieU input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache D M Base Sys Hit TimeSys U P Sponge Nib Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call).
- intros watch High Top0 Level Hand;exact(proj2(YcjQ input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache watch D M Base Sys Hit TimeSys U P Sponge Nib Kpl PL KeyGap After O BA Low
Me Reads Fr Gap Align L KeyX Safe Ptr Tgt Position Work0 PW Placed Location Init Sep Rows Ge Fee Call High Top0 Level Hand)).
Qed.
End Boundary.
End Qc11.

Module QcIK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE5 QoW Qqx Qj2 QhR QaHx QFj QpE QdA Qas QY Qke Qgw Qjf Qb8 Qan Qga QaK Qdi Qa1 Qbj Qca Qak Qcc QaE Qm4 Qc6 QbE Qa5 QQ QbZ QaQ QbS Qcy Qbp Qab Qai QaH Qor QJ Qac Qag Qaa QSU QN QG Qay QgS Qaw.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.

Local Opaque YyO.

Import SourceSemantics.
Import ListNotations.


Import QT QbQ.

Import QqP Qa68 Quy QaSD QhC Qkh Qaa3 Qnl QuH Qpb Qeu.

Import QcIJ QiF Qto.
Import Qc11 QbG2 QdZ Qaz QaD.
Section Funding.
Context(start head:state 64 HostMemory.HostMemory)
(bs pl rows n bo arr tx log buf address msg fence first:word 64) (lo:N).
Let builder:=BuilderKeyBuffer buf.
Let Earlier:=YAb start head bs pl rows n bo arr tx log buf address msg fence first lo.

Definition Yhdj(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=
forall cut,lower<=cut ->Earlier cut ->Yq7 head cut ->
YaUz start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(YaUz start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->Yd9H start head prev bs tx) /\
Ybr1 start head cut bs pl rows n bo arr tx log buf address msg fence first lo /\
YbZK bs pl rows n bo arr tx log builder msg fence first head cut).

Theorem Yhdk(Extra:state 64 HostMemory.HostMemory->Prop)lower input ctxt s0 k sys:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n pl ->
Ya9 start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall z,Extra z ->Yhdn start head bs pl rows n bo arr tx log buf address msg fence first lo z) ->
Yhdj Extra lower ->
YcnL start head bs pl rows n bo arr tx log buf address msg fence first lo lower.
Proof.
intros D Equal main M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Extract Steps.
refine(YjqH start head bs pl rows n bo arr tx log buf address msg fence first lo
Extra lower input ctxt s0 k sys D Equal M Sys Path TimeSys ltac:(lia)U P _).
intros cut Le Prev Past.
destruct(Steps cut Le Prev Past)as(Heads & Next).
split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Meter & Rest);split;[|exact Rest].
intros prev Eq Bound;subst cut.
refine(Ylou start head prev bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower D Equal M Sys Path TimeSys Sponge Nib PL Before KeyGap After O BA U P Bound Prev _
(Meter prev eq_refl Bound)).
intros x Pr On Time;destruct(Heads x Pr On Time)as(X & T & _).
exact(conj T(Extract x X)).
Qed.
End Funding.
End QcIK.

Module QbpP.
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

Import QoW Qb3W QbaZ Qr2 QhR Qtj Qpa QabQ QTz QdA QY Qh8 Qfq Qcz Qoc Qdi Qa1 Qbj QaD Qa5 QQ QbS QcO QJ Qac QN QgS.
Import QiR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qdxq Qc11 QaSD Qpx Q1H Quy QpE Qvp Qqx QbE Qcy Qay QaH Qca Qak QaK Qbp Qaw QaE QcO Qkf.
Import ListNotations.
Import QcIK QbG2 QiF Qas Qc6 Qaa.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).


Definition Ya4h(x:S):Prop:=
(forall mid ep en z result child rec p r kind m tail,
reached YU(dec_clock x)Ybv mid ->Yl mid=Yl x ->
evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yky=Some(ValWord(n2w 0)) ->
reached Ybv mid YfB ep ->Yl en=Yl ep ->
reached YfB ep Qcz.finish_body en ->mapped en ->G en ->YjD x en ->
Yq9 x en child rec p r kind m tail ->
evaluate(Qcz.finish_body,en)=(Some result,z) ->
((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->
YHj en z p r bs tx msg fence first /\Yj z p 32=Yj en p 32 /\
spendable z p<=spendable en p+spendable en child).

Definition YdCN:list N:=[240;241;242;244;245;250;255].

Definition YiKt cut:Prop:=
(forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->clock y=cut+1 ->
Yln x ->YbM(dec_clock x)y j ->Ya4h x) /\
(forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->clock y=cut+1 ->
YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
~YtJ(dec_clock x)b ->~Ytl(dec_clock x)b ->List.In(w2n b)YdCN ->
YAz y base /\YDJ x y credit).

Theorem Yh2I cut:
w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (cut+1) ->
Ybr1 start head(cut+1)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut+1<clock x ->
mapped x /\G x /\Yfj x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)) ->
(forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->clock y=cut+1 ->
Yln x ->YbM(dec_clock x)y j ->Ya4h x) ->
(forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->clock y=cut+1 ->
YbL start x ->Y7 x ->
forall base credit,YBO x base credit ->credit<=30000002 ->
source_work YI YU(dec_clock x)=Some j ->~YbM(dec_clock x)y j ->
forall pc(b:word 8),eval(dec_clock x)(Ya7(strlit "ev")0)=Some pc ->
eval(Ybj(Ya2(dec_clock x))pc)Yan=Some(ValWord(w2w b)) ->
~YtJ(dec_clock x)b ->~Ytl(dec_clock x)b ->List.In(w2n b)YdCN ->
YAz y base /\YDJ x y credit) ->
Yd9H start head cut bs tx.
Proof.
intros Fit Small Before After Low Addr Earlier Pack Heads Finish Writers x y Pr On Run Next Time Bank Arena base credit Meter Cap j Work Pending NoSelf NoStore.
destruct Pending as[Clean|(NC & pc & b & Pc & Fetch & NE & NS & Bytes & _)].
- destruct(YeF x On)as(w & Guard & Pos & Tick).
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Earlier x Pr On ltac:(lia))as(Sep & _).
assert(Paid:Yln x)by(exists base,credit;auto).
pose proof(proj2(Pack x y j Pr On Run Next Time Paid
(YTP start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x Sep)
Bank Work(or_introl Clean)(fun H=>proj1 H Clean)(fun H=>proj1 H Clean)))as By.
destruct(Heads x Pr On ltac:(lia))as(M & Gx & (_ & Active) & _).
assert(L:Live x).
{ destruct Bank as(ev & rec & tail & root & stack & ((E & _) & _) & _).
destruct(Active ev E)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
exact(Yh2Y start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
x y base credit j M Gx L Fit Small Before After Low Addr Bank By Meter Run Next Clean
(Finish x y j Pr On Run Next Time Paid Clean)).
- refine(Writers x y j Pr On Run Next Time Bank Arena base credit Meter Cap Work NC pc b Pc Fetch NE NS _).
destruct NoSelf as[Self|C];[|contradiction].
destruct NoStore as[Store|C];[|contradiction].
destruct Bytes as[A|[A|Rest]];[exfalso;apply(Self pc Pc)|exfalso;apply(Store pc Pc)|exact Rest];
rewrite Fetch;unfold w2w;now rewrite <-A.
Qed.
Definition YfDJ(Extra:state 64 HostMemory.HostMemory->Prop)lower:Prop:=
forall cut,lower<=cut ->YAb start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cut ->Yq7 head cut ->
YaUz start head bs pl rows n bo arr tx log buf msg fence first Extra cut /\
(YaUz start head bs pl rows n bo arr tx log buf msg fence first Extra cut ->
(forall prev,cut=prev+1 ->lower<=prev ->YiKt prev) /\
Ybr1 start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\
YbZK bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head cut).


Theorem YfDK(Extra:S->Prop)lower:
w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->
(forall x,QbE.driver_prefix head x ->Extra x ->
mapped x /\G x /\Yfj x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)) ->
YfDJ Extra lower ->
Yhdj start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Extra lower.
Proof.
intros Fit Small Before After Low Addr Extract Steps cut Le Earlier Past.
destruct(Steps cut Le Earlier Past)as(Heads & Next);split;[exact Heads|].
intros Seen;destruct(Next Seen)as(Meter & Pack & Read);split;[|exact(conj Pack Read)].
intros prev Eq Bound;subst cut.
destruct(Meter prev eq_refl Bound)as(Finish & Writers).
refine(Yh2I prev Fit Small Before After Low Addr Earlier Pack _ Finish Writers).
intros x Pr On Time;exact(Extract x Pr(proj1(Heads x Pr On Time))).
Qed.
End Cleanup.
End QbpP.

Module QaTg.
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

Import Qbe Qh1 QHw QaHY Qa69 Qiw QY QT Qce Qy3 QZ Qap QaF QbV QaE Qij QaV QwK Qbr QBT Qqw QQ QbZ QeV Qab QiY Qd7 Qao QJ Qac Qag Qj6 Qis QN Qa3 Qbh QgS QeN Qam.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Lemma YisZ {F}(h x z:state 64 F)ev q r watch:
code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YG ev ->
YO2 q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaU r ->watch<>(ev+n2w 104)%w ->memory z watch=memory x watch.
Proof.
intros C Ev(Lo & Hi & _)Check At Run Flow Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:Ylk(fun _=>false)q=true).
{ destruct q;cbn[Ysa]in Check;try discriminate Check;
cbn[Qag.Ylk Qac.Ylk];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf6 _ NoCalls q Read x z r(YcV _ _ _ _ C At)Run)as Eq.
unfold spendable,Ybh,Yj;now rewrite(f_equal fst Eq:memory z=memory x).
- destruct q;try discriminate Sq.
lazymatch type of Sq with YuS _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run))).
destruct In as[<-|[]];exact Away.
Qed.

Lemma frame_credit {F}(x z:state 64 F)ev f args body ls rt o:
mapped x ->YG ev ->YD x ev ->
Ydv(List.map strlit["stack_pop";"charge_gas";"pc_add";"credit_state_gas_refund";"charge_state_gas"])f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(o,z) ->
Yaf o ->spendable z ev<=spendable x ev.
Proof.
intros M Fr Ev Name En Run Flow.
pose proof(proj1 M)as C.
apply Ymf in Name;cbn[List.map List.In]in Name.
destruct Name as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Qy3.YaX9)as ->.
set(en:=set_locals ls(dec_clock x))in *;change(spendable z ev<=spendable en ev).
destruct o as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+ destruct(YBw en ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp & Sp).
destruct(YDF en z ev sp rv Ev Sp Run)as(_ & _ & Words).
unfold spendable,Ybh,Yj;rewrite !Words by(intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate);reflexivity.
+ pose proof(YNo en z tag exn C Run)as Eq.
unfold spendable,Ybh,Yj;now rewrite(f_equal fst Eq:memory z=memory en).
- exact(Ydmt x z ev args body ls rt o M Fr Ev En Run Flow).
- assert(D:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
assert(Q:Yeu(strlit "pc_add")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Q En Run Flow)as(v & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En D)as ->.
set(en:=set_locals ls(dec_clock x))in *;change(spendable z ev<=spendable en ev).
unfold spendable,Ybh,Yj;rewrite !(fun i I J=>proj1(Ycvx en z ev v i I J Ev Run))by(change(dimword 64)with 18446744073709551616;lia);reflexivity.
- exact(YcbG x z ev _ args body ls rt o M Fr Ev(or_introl eq_refl)En Run Flow).
- exact(YcbG x z ev _ args body ls rt o M Fr Ev(or_intror eq_refl)En Run Flow).
Qed.

Theorem YfPn {F}(h t:state 64 F)ev r lower:
mapped h ->YD h ev ->YG ev ->
(forall site f args x body ls rt v z,List.In f YLi ->
lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall i,i=64 \/i=192 ->Yj z ev i=Yj x ev i) ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->spendable t ev<=spendable h ev.
Proof.
intros M Ev Fr Write Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpJ _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvs L))Ev). }
refine(YEG opcode h(fun u=>spendable u ev<=spendable h ev)YO2 YDh M _ _ _ destruct_checked r t(N.le_refl _)Run _).
- intros x y _ Eq _ _;unfold spendable,Ybh,Yj;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(proj1 M)as C.
specialize(Active q x L).
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj x ev i).
{ intros i I;apply(YisZ h x z ev q o _ C Active Fr Check L Body Flow).
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->| ->];discriminate. }
rewrite(YLH x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
refine(N.le_trans _ _ _ _ Px).
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YDh in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(YbP 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
unfold spendable,Ybh,Yj;rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+ exact(frame_credit x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow).
+ apply bool_decide_spec in Mask;subst f.
destruct En as(vs & _ & Look & _);set(en:=set_locals ls(dec_clock x))in *.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs body ls rt Look en z ex(proj1 Mx)Body). }
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall i,i=64 \/i=192 ->Yj z ev i=Yj en ev i).
{ intros i I;unfold Yj;apply(proj2(Ywr en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));rewrite Yq by lia;lia. }
rewrite(YLH en z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
+ apply Ymf in W.
pose proof((proj1(List.forallb_forall _ _))YaqR f W)as Quiet.
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
pose proof(Write site f args x body ls rt v z W L Here En Body ltac:(lia))as Keep.
rewrite(YLH x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));reflexivity.
- destruct r;exact Good || contradiction.
Qed.
End QaTg.

Module QaLV.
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
Import Qi7 QjY QaEg QHw QaTg QaCM Qbgo QE0 QaZ8 QbwF QaKg QayS QbjL Qax4 QauF QJ3 Qa8v QaA9 QbwQ QaFF QeD Qbig Qb9 QGm QaJi Qvg Quw Qiw Qas QY QT QU QwI Qau Qan QaK QZ Qf7 QaE Qaj Qnl Qhk QaV QQ QbZ Qa6 QbS Qn5 Qab Qai Qao QJ Qac Qaa QN QdY Qa3 QG QgS Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).

Lemma YisW input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
reached main start Yz o ->Yl h=Yl o ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
lower<=clock(snd(evaluate(main,start))) ->
forall p,w2n ev<=w2n p ->scratchStart<=w2n p /\w2n ev<=w2n p /\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->
YQ3 q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N & ((Exec & Packet & Bank & Slot) & _) & _)Time p Above.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qaj.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(Yz,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya4 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(Yy5 boot o lower M(Yad _ _ _ D)U P
(Yn _ _ _ _ _ _ Sys Site)Cut)as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Ord & _).
destruct Exec as(_ & (base & cap & top & _ & _ & T & Le & _) & _).
rewrite Sp in T;injection T as <-.
destruct(YaJ _ _ _ N)as(((Pf & Roof & _) & Gap & _) & _).
change scratchEnd with 2965299200 in Roof.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(YbFC input ctxt initial k h p lower D U P(Yn _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.

Theorem YcOj input ctxt initial k main start(o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz o ->eval o Yan=Some(ValWord(n2w 255)) ->
Yb6 o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->
Ycx bs tx msg fence first o ev ->w2n YF<=w2n bs ->Yah bs tx ->
lower<=clock(snd(evaluate(main,start))) ->
Ybu o bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->
List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p) ->
forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->
List.In f YLi ->lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last.
destruct(YaJ _ _ _(proj1 Bo))as((Fr & Gap & _) & _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(YisW input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High & Place & Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(YfT o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeP _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
destruct(YaOa y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(YfT o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
eq_refl Call)as(_ & Frame & Keep).
exact(Keep addr High).
- destruct(YRM h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix & Addr & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(Yh2 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf & Rf & _).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:YdQ y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(Yog y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(YfL y bs tx _(proj2(proj2 Ty))Mode)as(Tx & Bl).
exact(YaVW y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(Y8K input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key & Key & Ix & Ax & ->).
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in * end.
pose proof(Yh2 x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
exact(YbwY input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)Mx Tc key
(YgF x c bs tx msg fence first key(Ya1 x c bs tx msg fence first eq_refl)Key)
eq_refl High Safe Call).
- destruct(YaJK input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_ & T & Cov & _ & Keep).
exact(Keep addr High Safe).
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.

Theorem Yisy input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
reached QG.entry_call boot main start ->
YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->
mapped start ->reached main start Yz s ->
eval s Yan=Some(ValWord(n2w 255)) ->
Yb6 s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->
Ycx bs tx msg fence first s ev ->Yah bs tx ->w2n YF<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yq4 msg tx s ->YfO s tx ->
Yjs s bs tx msg fence first ev ->
forall h t r,reached main start opcode h ->Yl h=Yl s ->
evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->
spendable t ev<=spendable h ev /\Yj t ev 32=Yj h ev 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
destruct(Y5C base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init & Journal).
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->
List.In f YLi ->lreach opcode h site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(YcOj input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycp s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaJ _ _ _(proj1 B))as((Fr & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YIK input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(YBH h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YE1 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(Ybmm input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header
(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Ybjh input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>YYt input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaNw s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_ & _ & Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaJ _ _ _(proj1 B))as((Fr & Gap & _) & _).
assert(Eh:YD h ev)by(unfold YD;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
split.
2:{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 32)%w=w2n ev+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(YbXP h t ev r lower(ev+n2w 32)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w 32)%w ltac:(lia)). }
refine(YfPn h t ev r lower(path_mapped _ _ _ _ M Hit)Eh Fr _ Run Flow Bound).
intros site f args x body ls rt v z Name At Here En Call L i I.
apply(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L).
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QaLV.
